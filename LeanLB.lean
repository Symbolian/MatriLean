/-
LeanLB: Lean 4 programs to LambdaBase (`.lbs`), for Massimult's net machine.

The counterpart of the Idris 2 backend (`docs/Idris2-to-LambdaBase.md`). It reads the
compiler's own erased, case-compiled form of each definition -- LCNF in the `mono`
phase (`Lean.Compiler.LCNF.getMonoDecl?`), where types and proofs are erased and
`Decidable` is `Bool` -- and writes every definition reachable from one constant as a
LambdaBase function.

    import LeanLB
    def check : Bool := ...
    #lbs_export check "Check.lbs"

The prototype's choices:
  * `Nat` and `Int` are machine integers (64-bit, wrapping): no big numbers yet.
  * A constructor is an injection with its LCNF index; erased fields are kept as `(tuple)`.
  * Built-in (`extern`) functions are a name map to Massimult operations, plus a few
    adapters under `__LeanRT` where Lean's meaning differs (`Nat.sub` stops at 0,
    division by 0 is 0).
  * `Array` is Massimult's pure array, a tuple (in place when unique, like Lean's).
  * A `let` used once, not under a lambda, is substituted; the rest stay shared.
  * `a && b` and `a || b` between self-calls demand both operands at once (`andPar`,
    `orPar`), but not one operation in the work of the other.
  * `Nat.sub`, `Nat.div` and `Nat.mod` are the machine operation where a test or a literal
    excludes their special case.
-/
import Lean

open Lean Compiler.LCNF

namespace LeanLB

/-! ## LambdaBase terms -/

inductive T where
  | var (n : String)
  | call (n : String)
  | lam (ps : List String) (b : T)
  | app (f : T) (as : List T)
  | tuple (ts : List T)
  | sel (i : Nat)
  | inj (c : String) (i : Nat) (fs : List T)
  | case (s : T) (alts : List (String × String × T))
  | int (n : Int)
  | str (s : String)
  | op (n : String)
  deriving Inhabited

def unit : T := .tuple []

def needsQuote (s : String) : Bool :=
  s.isEmpty || s.any fun c => c.isWhitespace || c == '(' || c == ')' || c == '"' || c == ';'

def escStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\t' => "\\t"
      | '\r' => "\\r"
      | c => if c.toNat < 32 then s!"\\x{String.ofList (Nat.toDigits 16 c.toNat)};" else c.toString
  out ++ "\""

def atom (s : String) : String := if needsQuote s then escStr s else s

partial def T.render : T → String
  | .var n => atom n
  | .call n => s!"(call {atom n})"
  | .lam [] b => b.render
  | .lam ps b => s!"(lam ({" ".intercalate (ps.map atom)}) {b.render})"
  | .app f [] => f.render
  | .app f as => s!"(app {f.render} {" ".intercalate (as.map T.render)})"
  | .tuple ts => if ts.isEmpty then "(tuple)" else s!"(tuple {" ".intercalate (ts.map T.render)})"
  | .sel i => s!"(sel {i})"
  | .inj c i fs => s!"(inj {atom c} {i} {(T.tuple fs).render})"
  | .case s alts =>
      let as := alts.map fun (tag, x, e) => s!"(alt {atom tag} {atom x} {e.render})"
      s!"(case {s.render} {" ".intercalate as})"
  | .int n => s!"(int {n})"
  | .str s => s!"(str {escStr s})"
  | .op n => s!"(op {n})"

/-- Occurrences of `x`: in all, and under a lambda. Names are unique, so no shadowing. -/
partial def T.occ (x : String) (under : Bool) : T → Nat × Nat
  | .var n => if n == x then (1, if under then 1 else 0) else (0, 0)
  | .lam _ b => b.occ x true
  | .app f as => sumOcc ((f.occ x under) :: as.map (T.occ x under))
  | .tuple ts => sumOcc (ts.map (T.occ x under))
  | .inj _ _ fs => sumOcc (fs.map (T.occ x under))
  | .case s alts => sumOcc ((s.occ x under) :: alts.map fun (_, _, e) => e.occ x under)
  | _ => (0, 0)
where sumOcc (l : List (Nat × Nat)) : Nat × Nat := l.foldl (fun (a, b) (c, d) => (a + c, b + d)) (0, 0)

partial def substT (x : String) (v : T) : T → T
  | .var n => if n == x then v else .var n
  | .lam ps b => .lam ps (substT x v b)
  | .app f as => .app (substT x v f) (as.map (substT x v))
  | .tuple ts => .tuple (ts.map (substT x v))
  | .inj c i fs => .inj c i (fs.map (substT x v))
  | .case s alts => .case (substT x v s) (alts.map fun (t, y, e) => (t, y, substT x v e))
  | t => t

def T.isAtomic : T → Bool
  | .var _ | .call _ | .int _ | .str _ | .op _ | .sel _ => true
  | .tuple [] => true
  | _ => false

/-- `let x := v; k`: dropped if unused, substituted if used once outside a lambda or if
`v` is atomic, else a shared redex. -/
def mkLet (x : String) (v k : T) : T :=
  let (n, under) := k.occ x false
  if n == 0 then k
  else if v.isAtomic || (n == 1 && under == 0) then substT x v k
  else .app (.lam [x] k) [v]

def boolCase (c f t : T) : T :=
  .case c [("Data.Bool.False", "%%f", f), ("Data.Bool.True", "%%t", t)]

def opApp (o : String) (as : List T) : T := .app (.op o) as
def rt (n : String) (as : List T) : T := .app (.call s!"__LeanRT.{n}") as

/-! ## The runtime: adapters where Lean's meaning differs from Massimult's operations -/

def runtime : List (String × String) := [
  ("natSub", "(lam (a b) (case (app (op leInt) b a) (alt Data.Bool.False f (int 0)) (alt Data.Bool.True t (app (op subInt) a b))))"),
  ("natDiv", "(lam (a b) (case (app (op eqInt) b (int 0)) (alt Data.Bool.False f (app (op quotInt) a b)) (alt Data.Bool.True t (int 0))))"),
  ("natMod", "(lam (a b) (case (app (op eqInt) b (int 0)) (alt Data.Bool.False f (app (op remInt) a b)) (alt Data.Bool.True t a)))"),
  ("natPow", "(lam (a n) (case (app (op eqInt) n (int 0)) (alt Data.Bool.False f (app (op mulInt) a (app (call __LeanRT.natPow) a (app (op subInt) n (int 1))))) (alt Data.Bool.True t (int 1))))"),
  ("natGcd", "(lam (a b) (case (app (op eqInt) b (int 0)) (alt Data.Bool.False f (app (call __LeanRT.natGcd) b (app (op remInt) a b))) (alt Data.Bool.True t a)))"),
  ("natLog2", "(lam (n) (case (app (op leInt) n (int 1)) (alt Data.Bool.False f (app (op plusInt) (int 1) (app (call __LeanRT.natLog2) (app (op shiftRInt) n (int 1))))) (alt Data.Bool.True t (int 0))))"),
  ("intDiv", "(lam (a b) (case (app (op eqInt) b (int 0)) (alt Data.Bool.False f (app (op quotInt) a b)) (alt Data.Bool.True t (int 0))))"),
  ("intMod", "(lam (a b) (case (app (op eqInt) b (int 0)) (alt Data.Bool.False f (app (op remInt) a b)) (alt Data.Bool.True t a)))"),
  ("intEDiv", "(lam (a b) (case (app (op eqInt) b (int 0)) (alt Data.Bool.False f (app (lam (q) (case (app (op ltInt) (app (op subInt) a (app (op mulInt) q b)) (int 0)) (alt Data.Bool.False f2 q) (alt Data.Bool.True t2 (case (app (op gtInt) b (int 0)) (alt Data.Bool.False f3 (app (op plusInt) q (int 1))) (alt Data.Bool.True t3 (app (op subInt) q (int 1))))))) (app (op quotInt) a b))) (alt Data.Bool.True t (int 0))))"),
  ("intEMod", "(lam (a b) (app (op subInt) a (app (op mulInt) b (app (call __LeanRT.intEDiv) a b))))"),
  ("intToNat", "(lam (a) (case (app (op ltInt) a (int 0)) (alt Data.Bool.False f a) (alt Data.Bool.True t (int 0))))"),
  ("intNatAbs", "(lam (a) (case (app (op ltInt) a (int 0)) (alt Data.Bool.False f a) (alt Data.Bool.True t (app (op subInt) (int 0) a))))"),
  ("arrPush", "(lam (a x) (app (lam (n) (app (op tupleSet) (app (op tupleSetRange) (app (op tupleNew) (app (op plusInt) n (int 1)) (tuple)) (int 0) a (int 0) n) n x)) (app (op tupleLength) a)))"),
  ("arrGetD", "(lam (a i d) (case (app (op ltInt) i (app (op tupleLength) a)) (alt Data.Bool.False f d) (alt Data.Bool.True t (app (op tupleGet) a i))))"),
  ("arrSetD", "(lam (a i x) (case (app (op ltInt) i (app (op tupleLength) a)) (alt Data.Bool.False f a) (alt Data.Bool.True t (app (op tupleSet) a i x))))"),
  ("arrToList", "(lam (a) (app (call __LeanRT.arrToListGo) a (app (op subInt) (app (op tupleLength) a) (int 1)) (inj List.Nil 0 (tuple))))"),
  ("arrToListGo", "(lam (a i acc) (case (app (op ltInt) i (int 0)) (alt Data.Bool.False f (app (call __LeanRT.arrToListGo) a (app (op subInt) i (int 1)) (inj List.Cons 1 (tuple (app (op tupleGet) a i) acc)))) (alt Data.Bool.True t acc)))"),
  ("listLength", "(lam (l n) (case l (alt List.Nil e n) (alt List.Cons c (app (call __LeanRT.listLength) (app (sel 2) c) (app (op plusInt) n (int 1))))))"),
  ("arrOfList", "(lam (l) (app (call __LeanRT.arrFill) (app (op tupleNew) (app (call __LeanRT.listLength) l (int 0)) (tuple)) (int 0) l))"),
  ("arrFill", "(lam (a i l) (case l (alt List.Nil e a) (alt List.Cons c (app (call __LeanRT.arrFill) (app (op tupleSet) a i (app (sel 1) c)) (app (op plusInt) i (int 1)) (app (sel 2) c)))))"),
  -- Both operands are the fields of one injection, which forces them together.
  ("andPar", "(lam (x y) (case (inj __LeanRT.Both 0 (tuple x y)) (alt __LeanRT.Both p (case (app (sel 1) p) (alt Bool.false f (inj Bool.false 0 (tuple))) (alt Bool.true t (app (sel 2) p))))))"),
  ("orPar", "(lam (x y) (case (inj __LeanRT.Both 0 (tuple x y)) (alt __LeanRT.Both p (case (app (sel 1) p) (alt Bool.false f (app (sel 2) p)) (alt Bool.true t (inj Bool.true 1 (tuple)))))))"),
  -- Checked Nat arithmetic (`checked := true`): an overflow of 64 bits stops the run.
  ("natAddC", "(lam (a b) (app (lam (s) (case (app (op ltInt) s a) (alt Data.Bool.False f s) (alt Data.Bool.True t (app (op error) (str \"LeanLB: Nat overflow in +\"))))) (app (op plusInt) a b)))"),
  ("natMulC", "(lam (a b) (case (app (op eqInt) a (int 0)) (alt Data.Bool.False f (app (lam (p) (case (app (op eqInt) (app (op quotInt) p a) b) (alt Data.Bool.False f2 (app (op error) (str \"LeanLB: Nat overflow in *\"))) (alt Data.Bool.True t2 p))) (app (op mulInt) a b))) (alt Data.Bool.True t (int 0))))"),
  ("natPowC", "(lam (a n) (case (app (op eqInt) n (int 0)) (alt Data.Bool.False f (app (call __LeanRT.natMulC) a (app (call __LeanRT.natPowC) a (app (op subInt) n (int 1))))) (alt Data.Bool.True t (int 1))))"),
  ("natShlC", "(lam (a n) (app (lam (r) (case (app (op eqInt) (app (op shiftRInt) r n) a) (alt Data.Bool.False f (app (op error) (str \"LeanLB: Nat overflow in <<<\"))) (alt Data.Bool.True t r))) (app (op shiftLInt) a n)))"),
  ("panic", "(lam (msg) (app (op error) msg))"),
  -- Fixed-width integers on Massimult's 64-bit integer: unsigned order, logical shifts.
  ("u64Lt", "(lam (a b) (app (op ltInt) (app (op xorInt) a (app (op shiftLInt) (int 1) (int 63))) (app (op xorInt) b (app (op shiftLInt) (int 1) (int 63)))))"),
  ("u64Le", "(lam (a b) (app (op leInt) (app (op xorInt) a (app (op shiftLInt) (int 1) (int 63))) (app (op xorInt) b (app (op shiftLInt) (int 1) (int 63)))))"),
  ("u64Shr", "(lam (a b) (app (op ushiftRInt) a (app (op andInt) b (int 63))))"),
  ("u64Shl", "(lam (a b) (app (op shiftLInt) a (app (op andInt) b (int 63))))"),
  -- A hash need only agree with itself within one run.
  ("mixHash", "(lam (a b) (app (op xorInt) (app (op mulInt) (app (op xorInt) a (app (op ushiftRInt) a (int 31))) (int 1099511628211)) (app (op plusInt) b (int 2654435769))))"),
  ("strHash", "(lam (s) (app (call __LeanRT.strHashGo) s (int 0) (app (op strLength) s) (int 7)))"),
  ("strHashGo", "(lam (s i n h) (case (app (op ltInt) i n) (alt Data.Bool.False f h) (alt Data.Bool.True t (app (call __LeanRT.strHashGo) s (app (op plusInt) i (int 1)) n (app (op plusInt) (app (op mulInt) h (int 31)) (app (op codePointAt) i s))))))"),
  ("strCompare", "(lam (a b) (case (app (op ltStr) a b) (alt Data.Bool.False f (case (app (op eqStr) a b) (alt Data.Bool.False f2 (inj Ordering.gt 2 (tuple))) (alt Data.Bool.True t2 (inj Ordering.eq 1 (tuple))))) (alt Data.Bool.True t (inj Ordering.lt 0 (tuple)))))"),
  ("strOfList", "(lam (l) (case l (alt List.Nil e (str \"\")) (alt List.Cons c (app (op strAppend) (app (op strFromCodePoint) (app (sel 1) c)) (app (call __LeanRT.strOfList) (app (sel 2) c))))))"),
  ("strUtf8Size", "(lam (s) (app (call __LeanRT.strUtf8Go) s (int 0) (app (op strLength) s) (int 0)))"),
  ("strUtf8Go", "(lam (s i n acc) (case (app (op ltInt) i n) (alt Data.Bool.False f acc) (alt Data.Bool.True t (app (lam (c) (app (call __LeanRT.strUtf8Go) s (app (op plusInt) i (int 1)) n (app (op plusInt) acc (case (app (op ltInt) c (int 128)) (alt Data.Bool.False f1 (case (app (op ltInt) c (int 2048)) (alt Data.Bool.False f2 (case (app (op ltInt) c (int 65536)) (alt Data.Bool.False f3 (int 4)) (alt Data.Bool.True t3 (int 3)))) (alt Data.Bool.True t2 (int 2)))) (alt Data.Bool.True t1 (int 1)))))) (app (op codePointAt) i s)))))"),
  ("strContains", "(lam (s c) (app (call __LeanRT.strContainsGo) s c (int 0) (app (op strLength) s)))"),
  ("strContainsGo", "(lam (s c i n) (case (app (op ltInt) i n) (alt Data.Bool.False f (inj Bool.false 0 (tuple))) (alt Data.Bool.True t (case (app (op eqInt) (app (op codePointAt) i s) c) (alt Data.Bool.False f2 (app (call __LeanRT.strContainsGo) s c (app (op plusInt) i (int 1)) n)) (alt Data.Bool.True t2 (inj Bool.true 1 (tuple)))))))"),
  ("substrBeq", "(lam (a b) (case a (alt Substring.Raw.mk pa (case b (alt Substring.Raw.mk pb (app (op eqStr) (app (op strTake) (app (op subInt) (app (sel 3) pa) (app (sel 2) pa)) (app (op strDrop) (app (sel 2) pa) (app (sel 1) pa))) (app (op strTake) (app (op subInt) (app (sel 3) pb) (app (sel 2) pb)) (app (op strDrop) (app (sel 2) pb) (app (sel 1) pb)))))))))"),
  ("arrSwap", "(lam (a i j) (app (lam (x) (app (lam (y) (app (op tupleSet) (app (op tupleSet) a i y) j x)) (app (op tupleGet) a j))) (app (op tupleGet) a i)))")
]

/-- Built-in functions: arity and the term for a saturated call. -/
def prim : Name → Option (Nat × (List T → T))
  -- Nat (a machine integer in this prototype)
  | ``Nat.add => some (2, opApp "plusInt")
  | ``Nat.sub => some (2, rt "natSub")
  | ``Nat.mul => some (2, opApp "mulInt")
  | ``Nat.div => some (2, rt "natDiv")
  | ``Nat.mod => some (2, rt "natMod")
  | ``Nat.pow => some (2, rt "natPow")
  | ``Nat.gcd => some (2, rt "natGcd")
  | ``Nat.log2 => some (1, rt "natLog2")
  | ``Nat.decEq => some (2, opApp "eqInt")
  | ``Nat.beq => some (2, opApp "eqInt")
  | ``Nat.decLt => some (2, opApp "ltInt")
  | ``Nat.blt => some (2, opApp "ltInt")
  | ``Nat.decLe => some (2, opApp "leInt")
  | ``Nat.ble => some (2, opApp "leInt")
  | ``Nat.land => some (2, opApp "andInt")
  | ``Nat.lor => some (2, opApp "orInt")
  | ``Nat.xor => some (2, opApp "xorInt")
  | ``Nat.shiftLeft => some (2, opApp "shiftLInt")
  | ``Nat.shiftRight => some (2, opApp "shiftRInt")
  | ``Nat.pred => some (1, fun as => rt "natSub" (as ++ [.int 1]))
  | ``Nat.succ => some (1, fun as => opApp "plusInt" (as ++ [.int 1]))
  -- Int
  | ``Int.ofNat => some (1, fun as => as.head!)
  | ``Int.add => some (2, opApp "plusInt")
  | ``Int.sub => some (2, opApp "subInt")
  | ``Int.mul => some (2, opApp "mulInt")
  | ``Int.neg => some (1, fun as => opApp "subInt" (.int 0 :: as))
  | ``Int.tdiv => some (2, rt "intDiv")
  | ``Int.tmod => some (2, rt "intMod")
  | ``Int.ediv => some (2, rt "intEDiv")
  | ``Int.emod => some (2, rt "intEMod")
  | ``Int.decEq => some (2, opApp "eqInt")
  | ``Int.decLt => some (2, opApp "ltInt")
  | ``Int.decLe => some (2, opApp "leInt")
  | ``Int.toNat => some (1, rt "intToNat")
  | ``Int.natAbs => some (1, rt "intNatAbs")
  -- USize, used by the array loops (indices)
  | ``USize.ofNat => some (1, fun as => as.head!)
  | ``USize.toNat => some (1, fun as => as.head!)
  | ``USize.decEq => some (2, opApp "eqInt")
  | ``USize.decLt => some (2, opApp "ltInt")
  | ``USize.decLe => some (2, opApp "leInt")
  | ``USize.add => some (2, opApp "plusInt")
  | ``USize.sub => some (2, opApp "subInt")
  -- Array (Massimult's pure array: a tuple, written in place when unique)
  | ``Array.mkEmpty => some (2, fun _ => opApp "tupleNew" [.int 0, unit])
  | ``Array.emptyWithCapacity => some (2, fun _ => opApp "tupleNew" [.int 0, unit])
  | ``Array.empty => some (1, fun _ => opApp "tupleNew" [.int 0, unit])
  | ``Array.size => some (2, fun as => opApp "tupleLength" [as[1]!])
  | ``Array.usize => some (2, fun as => opApp "tupleLength" [as[1]!])
  | ``Array.push => some (3, fun as => rt "arrPush" [as[1]!, as[2]!])
  | ``Array.uget => some (4, fun as => opApp "tupleGet" [as[1]!, as[2]!])
  | ``Array.getInternal => some (4, fun as => opApp "tupleGet" [as[1]!, as[2]!])
  | ``Array.get!Internal => some (4, fun as => rt "arrGetD" [as[2]!, as[3]!, as[1]!])
  | ``Array.getD => some (4, fun as => rt "arrGetD" [as[1]!, as[2]!, as[3]!])
  | ``Array.uset => some (5, fun as => opApp "tupleSet" [as[1]!, as[2]!, as[3]!])
  | ``Array.set => some (5, fun as => opApp "tupleSet" [as[1]!, as[2]!, as[3]!])
  | ``Array.set! => some (4, fun as => rt "arrSetD" [as[1]!, as[2]!, as[3]!])
  | ``Array.setIfInBounds => some (4, fun as => rt "arrSetD" [as[1]!, as[2]!, as[3]!])
  | ``Array.toList => some (2, fun as => rt "arrToList" [as[1]!])
  | ``Array.mk => some (2, fun as => rt "arrOfList" [as[1]!])
  | ``Array.replicate => some (3, fun as => opApp "tupleNew" [as[1]!, as[2]!])
  | ``Array.swap => some (6, fun as => rt "arrSwap" [as[1]!, as[2]!, as[3]!])
  | ``Array.propagateMark => some (4, fun as => as[3]!)
  -- fixed-width integers: the 64-bit integer, masked where narrower
  | ``mixHash => some (2, rt "mixHash")
  | ``System.Platform.getNumBits => some (1, fun _ => .int 64)
  | ``UInt8.toUInt32 | ``UInt8.toUInt64 | ``UInt8.toNat | ``UInt32.toUInt64 | ``UInt32.toNat
  | ``UInt64.toNat | ``UInt64.toUSize | ``USize.toUInt64 | ``UInt64.ofNat => some (1, fun as => as.head!)
  | ``UInt64.ofNatLT | ``USize.ofNatLT | ``UInt32.ofNatLT => some (2, fun as => as.head!)
  | ``UInt64.toUInt8 | ``UInt32.toUInt8 => some (1, fun as => opApp "andInt" [as.head!, .int 255])
  | ``UInt64.toUInt32 | ``USize.toUInt32 | ``UInt32.ofNat =>
    some (1, fun as => opApp "andInt" [as.head!, .int 4294967295])
  | ``Bool.toUInt64 | ``Bool.toNat => some (1, fun as => boolCase as.head! (.int 0) (.int 1))
  | ``UInt8.toUInt16 | ``UInt16.toUInt32 | ``UInt16.toUInt64 | ``UInt16.toNat => some (1, fun as => as.head!)
  | ``UInt16.toUInt8 => some (1, fun as => opApp "andInt" [as.head!, .int 255])
  | ``UInt16.add => some (2, fun as => opApp "andInt" [opApp "plusInt" as, .int 65535])
  | ``UInt16.decEq => some (2, opApp "eqInt")
  | ``UInt16.decLt => some (2, opApp "ltInt")
  | ``UInt16.decLe => some (2, opApp "leInt")
  | ``UInt32.add => some (2, fun as => opApp "andInt" [opApp "plusInt" as, .int 4294967295])
  | ``UInt8.land | ``UInt32.land | ``UInt64.land | ``USize.land => some (2, opApp "andInt")
  | ``UInt32.lor | ``UInt64.lor | ``USize.lor => some (2, opApp "orInt")
  | ``UInt64.xor | ``USize.xor => some (2, opApp "xorInt")
  | ``UInt64.add => some (2, opApp "plusInt")
  | ``UInt64.sub => some (2, opApp "subInt")
  | ``UInt64.mul | ``USize.mul => some (2, opApp "mulInt")
  | ``UInt64.shiftRight | ``USize.shiftRight => some (2, rt "u64Shr")
  | ``UInt64.shiftLeft | ``USize.shiftLeft => some (2, rt "u64Shl")
  | ``UInt8.decEq | ``UInt32.decEq | ``UInt64.decEq => some (2, opApp "eqInt")
  | ``UInt8.decLe | ``UInt32.decLe => some (2, opApp "leInt")
  | ``UInt8.decLt | ``UInt32.decLt => some (2, opApp "ltInt")
  | ``UInt64.decLt => some (2, rt "u64Lt")
  | ``UInt64.decLe => some (2, rt "u64Le")
  | ``USize.repr => some (1, opApp "intToStr")
  -- strings: Massimult's strings are sequences of code points, as Lean's `Char`s
  | ``String.hash => some (1, rt "strHash")
  | ``String.decEq => some (2, opApp "eqStr")
  | ``String.append | ``String.Internal.append => some (2, opApp "strAppend")
  | ``String.push => some (2, fun as => opApp "strAppend" [as[0]!, opApp "strFromCodePoint" [as[1]!]])
  | ``String.compare => some (2, rt "strCompare")
  | ``String.ofList => some (1, rt "strOfList")
  -- String positions are UTF-8 byte offsets in Lean; here they count code points, which is
  -- the same on ASCII text and consistent on any text, as all positions come from these.
  | ``String.utf8ByteSize => some (1, opApp "strLength")
  | ``String.Pos.Raw.next => some (2, fun as => opApp "plusInt" [as[1]!, .int 1])
  | ``String.Pos.next => some (3, fun as => opApp "plusInt" [as[1]!, .int 1])
  | ``String.Pos.Raw.isValid => some (2, fun as => opApp "leInt" [as[1]!, opApp "strLength" [as[0]!]])
  | ``String.getUTF8Byte | ``String.decodeChar => some (3, fun as => opApp "codePointAt" [as[1]!, as[0]!])
  | ``String.Slice.Pattern.Internal.memcmpStr => some (7, fun as =>
      opApp "eqStr" [opApp "strTake" [as[4]!, opApp "strDrop" [as[2]!, as[0]!]],
                     opApp "strTake" [as[4]!, opApp "strDrop" [as[3]!, as[1]!]]])
  | ``Substring.Raw.Internal.beq => some (2, rt "substrBeq")
  | ``String.Internal.contains => some (2, rt "strContains")
  -- errors
  | ``panicCore => some (3, fun as => rt "panic" [as[2]!])
  | ``panic => some (3, fun as => rt "panic" [as[2]!])
  | ``outOfBounds => some (2, fun _ => opApp "error" [.str "index out of bounds"])
  | ``dbgTrace => some (3, fun as => .app as[2]! [unit])
  | _ => none

/-! ## Translation of LCNF -/

structure St where
  queue : Array Name := #[]
  seen : NameSet := {}
  primFuncs : NameSet := {}
  missing : Array Name := #[]
  fresh : Nat := 0
  /-- Nat `+`, `*`, `^`, `<<<` stop with an error on a 64-bit overflow. -/
  checked : Bool := false
  /-- Functions translated from another definition (as `implemented_by`). -/
  repl : NameMap Name := {}
  /-- The types of the local variables, for `getObjTagNat`. -/
  types : Std.HashMap FVarId Expr := {}
  /-- Variables holding a `ptrAddrUnsafe`: the net has no addresses. -/
  ptrVars : FVarIdSet := {}

abbrev M := StateRefT St CoreM

def fv (id : FVarId) : String := "%" ++ id.name.toString
def nm (n : Name) : String := n.toString

/-- Names the auto-par pass reads as a list family (`X.Cons`/`X.Nil`). -/
def ctorLabel (n : Name) : String :=
  if n == ``List.cons then "List.Cons" else if n == ``List.nil then "List.Nil" else nm n

def freshVar : M String := do
  modify fun s => { s with fresh := s.fresh + 1 }
  return s!"%%v{(← get).fresh}"

def need (n : Name) : M Unit := do
  unless (← get).seen.contains n do
    modify fun s => { s with seen := s.seen.insert n, queue := s.queue.push n }

def argT : Arg .pure → T
  | .erased => unit
  | .type _ _ => unit
  | .fvar id => .var (fv id)

/-- Apply `mk` to `args`, eta-expanding with fresh variables up to `arity`. -/
def saturate (arity : Nat) (args : List T) (mk : List T → T) : M T := do
  if args.length ≥ arity then
    let t := mk (args.take arity)
    return if args.length == arity then t else .app t (args.drop arity)
  let mut vs := []
  for _ in [0:arity - args.length] do vs := vs ++ [← freshVar]
  return .lam vs (mk (args ++ vs.map T.var))

/-- The checked versions of the Nat operations that can leave 64 bits upwards. -/
def checkedPrim : Name → Option String
  | ``Nat.add => some "natAddC"
  | ``Nat.mul => some "natMulC"
  | ``Nat.pow => some "natPowC"
  | ``Nat.shiftLeft => some "natShlC"
  | ``Nat.succ => some "succ"
  | _ => none

/-- The implementation type of an inductive with computed fields (`Expr`, `Name`, `Level`):
the compiler builds and takes apart `T._impl` constructors, whose first field is the cache. -/
def implInduct (i : Name) : M Name := do
  let j := i.str "_impl"
  return if (← getEnv).contains j then j else i

/-- Computed fields read by C++: the field's position in every `_impl` constructor. -/
def fieldReader : Name → Option (Name × Nat)
  | ``Lean.Expr.data => some (``Lean.Expr, 1)
  | _ => none

def noteParams (ps : Array (Param .pure)) : M Unit :=
  modify fun s => { s with types := ps.foldl (fun m p => m.insert p.fvarId p.type) s.types }

/-- `getObjTagNat x`: the constructor index of `x`, by a `case` on its type's constructors. -/
def tagOf (ty : Expr) (x : T) : M (Option T) := do
  let some i := ty.getAppFn.constName? | return none
  let some (.inductInfo _) := (← getEnv).find? i | return none
  let iv ← getConstInfoInduct (← implInduct i)
  let mut alts := #[]
  for c in iv.ctors, k in [0:iv.ctors.length] do
    alts := alts.push (ctorLabel c, ← freshVar, T.int k)
  return some (.case x alts.toList)

def constT (n : Name) (args : List T) : M T := do
  let n := ((← get).repl.find? n).getD n
  if let some (ind, i) := fieldReader n then
    let iv ← getConstInfoInduct (← implInduct ind)
    let mut alts := #[]
    for c in iv.ctors do
      let p ← freshVar
      alts := alts.push (ctorLabel c, p, T.app (.sel i) [.var p])
    let altsL := alts.toList
    return ← saturate 1 args fun as => .case as.head! altsL
  if (← get).checked then
    if let some h := checkedPrim n then
      if h == "succ" then
        return ← saturate 1 args fun as => rt "natAddC" (as ++ [.int 1])
      return ← saturate 2 args (rt h)
  if let some (ar, mk) := prim n then
    return ← saturate ar args mk
  match (← getEnv).find? n with
  | some (.ctorInfo cv) =>
    if cv.induct == ``Nat then
      return ← saturate (if n == ``Nat.zero then 0 else 1) args fun as =>
        if n == ``Nat.zero then .int 0 else opApp "plusInt" (as ++ [.int 1])
    saturate (cv.numParams + cv.numFields) args fun as =>
      .inj (ctorLabel n) cv.cidx (as.drop cv.numParams)
  | _ =>
    need n
    return if args.isEmpty then .call (nm n) else .app (.call (nm n)) args

def letValT : LetValue .pure → M T
  | .lit (.nat v) => do
    -- `UInt64.size`, in `i < UInt64.size` (a Name's hash): every machine Nat is below it.
    if v == 2 ^ 64 then return .int (2 ^ 63 - 1)
    if v ≥ 2 ^ 63 then
      modify fun s => { s with missing := s.missing.push (Name.mkSimple s!"<Nat literal {v}>") }
      return opApp "error" [.str s!"LeanLB: Nat literal {v} does not fit 64 bits"]
    return .int v
  | .lit (.str s) => return .str s
  | .lit (.uint8 v) => return .int v.toNat
  | .lit (.uint16 v) => return .int v.toNat
  | .lit (.uint32 v) => return .int v.toNat
  | .lit (.uint64 v) => return .int v.toNat
  | .lit (.usize v) => return .int v.toNat
  | .erased => return unit
  | .proj typeName idx s _ => do
    let iv ← getConstInfoInduct typeName
    let p ← freshVar
    return .case (.var (fv s)) [(ctorLabel iv.ctors.head!, p, .app (.sel (idx + 1)) [.var p])]
  | .const n _ args _ => do
    -- `ptrAddrUnsafe a == ptrAddrUnsafe b` is false: a pointer-equality fast path then
    -- rebuilds an equal value, and a pointer-keyed cache never hits (only recomputes).
    if n == ``USize.decEq || n == ``UInt64.decEq || n == ``Nat.decEq then
      let ptrs := (← get).ptrVars
      if args.size == 2 && args.all (fun | Arg.fvar x => ptrs.contains x | _ => false) then
        return .inj "Bool.false" 0 []
    if n == ``ptrAddrUnsafe then return .int 0
    if n == ``getObjTagNat then
      if let some (Arg.fvar x) := args[1]? then
        if let some ty := (← get).types[x]? then
          if let some t ← tagOf ty (.var (fv x)) then return t
    constT n (args.toList.map argT)
  | .fvar f args => return if args.isEmpty then .var (fv f) else .app (.var (fv f)) (args.toList.map argT)
  | .ctor .. | .oproj .. | .uproj .. | .sproj .. | .fap .. | .pap .. | .reset .. | .reuse ..
  | .box .. | .unbox .. | .isShared .. => throwError "impure LCNF value in the mono phase"

/-- Bind an alternative's fields to the payload's selectors. -/
def bindFields (p : String) (ps : Array (Param .pure)) (body : T) : T := Id.run do
  let mut b := body
  for i in [0:ps.size] do
    b := substT (fv ps[i]!.fvarId) (.app (.sel (i + 1)) [.var p]) b
  return b

mutual
partial def codeT : Code .pure → M T
  | .let decl k => do
    modify fun s => { s with types := s.types.insert decl.fvarId decl.type }
    if let .const ``ptrAddrUnsafe .. := decl.value then
      modify fun s => { s with ptrVars := s.ptrVars.insert decl.fvarId }
    let v ← letValT decl.value
    let kt ← codeT k
    return mkLet (fv decl.fvarId) v kt
  | .fun decl k _ => funT decl k
  | .jp decl k => funT decl k
  -- a join point without parameters takes `()`: it is a delayed computation, not a value
  | .jmp f args => return .app (.var (fv f)) (if args.isEmpty then [unit] else args.toList.map argT)
  | .cases cs => casesT cs
  | .return x => return .var (fv x)
  | .unreach _ => return opApp "error" [.str "unreachable code"]
  | .oset .. | .uset .. | .sset .. | .setTag .. | .inc .. | .dec .. | .del .. =>
    throwError "impure LCNF code in the mono phase"

partial def funT (decl : FunDecl .pure) (k : Code .pure) : M T := do
  noteParams decl.params
  let b ← codeT decl.value
  let kt ← codeT k
  let ps := decl.params.toList.map (fv ·.fvarId)
  let ps ← if ps.isEmpty then pure [← freshVar] else pure ps
  return mkLet (fv decl.fvarId) (.lam ps b) kt

partial def casesT (cs : Cases .pure) : M T := do
  let d := T.var (fv cs.discr)
  let dflt? := cs.alts.findSome? fun | .default c => some c | _ => none
  if cs.typeName == ``Nat then
    -- zero / succ n on a machine integer
    let mut z : Option T := none
    let mut s : Option T := none
    for a in cs.alts do
      match a with
      | .alt c ps code _ =>
        let b ← codeT code
        if c == ``Nat.zero then z := some b
        else s := some (substT (fv ps[0]!.fvarId) (opApp "subInt" [d, .int 1]) b)
      | _ => pure ()
    let dt ← match dflt? with
      | some c => codeT c
      | none => pure (opApp "error" [.str "no alternative"])
    return boolCase (opApp "eqInt" [d, .int 0]) (s.getD dt) (z.getD dt)
  -- the constructors' own type: `Expr._impl` where the cases say `Expr`
  let ctor? := cs.alts.findSome? fun | .alt c .. => some c | _ => none
  let ind ← match ctor? with
    | some c => pure (← getConstInfoCtor c).induct
    | none => implInduct cs.typeName
  let iv ← getConstInfoInduct ind
  for a in cs.alts do
    if let .alt _ ps _ _ := a then noteParams ps
  let dt? ← dflt?.mapM codeT
  let mut alts := #[]
  for c in iv.ctors do
    let p ← freshVar
    let alt? := cs.alts.findSome? fun
      | .alt c' ps code _ => if c' == c then some (ps, code) else none
      | _ => none
    match alt? with
    | some (ps, code) => alts := alts.push (ctorLabel c, p, bindFields p ps (← codeT code))
    | none => alts := alts.push (ctorLabel c, p, dt?.getD (opApp "error" [.str "no alternative"]))
  return .case d alts.toList
end

/-! ## `Nat` by the plain operation

`Nat.sub` stops at 0, and `Nat.div` and `Nat.mod` accept the divisor 0: adapters, each a
call, a test and a case. Where the code has tested the operands already, or the divisor is a
positive literal or a parameter that every call fills with a positive number, the pass writes
the machine operation, for a power of two the bit operation. A test's facts hold in its two
alternatives: `b <= a` from `leInt` and `ltInt`, `1 <= x` where `x == 0` is false (the
operand of a `Nat.sub` is not negative). Where the adapter must stay and its operands are
variables or literals, its test and case are written in place of the call. -/

structure NatFacts where
  /-- `x >= k`. -/
  ge : List (String × Int) := []
  /-- `(b, a)`: `b <= a`. -/
  le : List (String × String) := []
  /-- The tests bound to a variable. -/
  tests : List (String × T) := []

namespace NatFacts

/-- With `a <= b`, or `a < b`. -/
def add (f : NatFacts) (strict : Bool) : T → T → NatFacts
  | .int k, .var x => { f with ge := (x, if strict then k + 1 else k) :: f.ge }
  | .var y, .var x => { f with le := (y, x) :: f.le }
  | _, _ => f

/-- The facts in the alternative where the test `s` has the value `holds`. -/
def learn (f : NatFacts) (s : T) (holds : Bool) : NatFacts :=
  let s := match s with
    | .var x => (f.tests.lookup x).getD s
    | _ => s
  match s, holds with
  | .app (.op "eqInt") [.var x, .int 0], false => { f with ge := (x, 1) :: f.ge }
  | .app (.op "eqInt") [.int 0, .var x], false => { f with ge := (x, 1) :: f.ge }
  | .app (.op "leInt") [a, b], true => f.add false a b
  | .app (.op "ltInt") [a, b], true => f.add true a b
  | .app (.op "leInt") [a, b], false => f.add true b a
  | .app (.op "ltInt") [a, b], false => f.add false b a
  | _, _ => f

/-- Whether `b <= a` is known. -/
def leKnown (f : NatFacts) : T → T → Bool
  | .int k, .var a => f.ge.any fun (x, n) => x == a && k ≤ n
  | .var b, .var a => f.le.contains (b, a)
  | .int k, .int a => k ≤ a
  | _, _ => false

/-- A lower bound of a `Nat` term: a literal, a variable the facts bound, a sum, a product. -/
partial def lower (f : NatFacts) : T → Int
  | .int k => k
  | .var x => f.ge.foldl (fun m (y, n) => if y == x then max m n else m) 0
  | .app (.op "plusInt") [a, b] => f.lower a + f.lower b
  | .app (.call "__LeanRT.natAddC") [a, b] => f.lower a + f.lower b
  | .app (.op "mulInt") [a, b] => f.lower a * f.lower b
  | .app (.call "__LeanRT.natMulC") [a, b] => f.lower a * f.lower b
  | _ => 0

end NatFacts

/-- What the pass sees of the functions: each call with its arguments' lower bounds, and the
functions that stand elsewhere than at the head of a call. -/
structure NatSites where
  calls : Array (String × List Int) := #[]
  escapes : Array String := #[]

/-- A variable or a literal: written twice, nothing is computed twice. -/
def T.isOperand : T → Bool
  | .var _ | .int _ => true
  | _ => false

/-- The adapter's body in place of its call, where the operands are at hand. -/
def natInline (op : String) (a b : T) : T :=
  if !(a.isOperand && b.isOperand) then rt op [a, b]
  else match op with
    | "natSub" => boolCase (opApp "leInt" [b, a]) (.int 0) (opApp "subInt" [a, b])
    | "natMod" => boolCase (opApp "eqInt" [b, .int 0]) (opApp "remInt" [a, b]) a
    | "natDiv" => boolCase (opApp "eqInt" [b, .int 0]) (opApp "quotInt" [a, b]) (.int 0)
    | _ => rt op [a, b]

partial def natPlain (f : NatFacts) : T → StateM NatSites T
  | .app (.call "__LeanRT.natSub") [a, b] => do
    let (a, b) := (← natPlain f a, ← natPlain f b)
    return if f.leKnown b a then opApp "subInt" [a, b] else natInline "natSub" a b
  | .app (.call "__LeanRT.natMod") [a, d] => do
    let (a, d) := (← natPlain f a, ← natPlain f d)
    return match d with
      -- a power of two: the low bits
      | .int k => if k > 0 && k.toNat &&& (k.toNat - 1) == 0 then opApp "andInt" [a, .int (k - 1)]
                  else if k > 0 then opApp "remInt" [a, d] else rt "natMod" [a, d]
      | _ => if f.lower d ≥ 1 then opApp "remInt" [a, d] else natInline "natMod" a d
  | .app (.call "__LeanRT.natDiv") [a, d] => do
    let (a, d) := (← natPlain f a, ← natPlain f d)
    return match d with
      | .int k => if k > 0 && k.toNat &&& (k.toNat - 1) == 0 then opApp "shiftRInt" [a, .int k.toNat.log2]
                  else if k > 0 then opApp "quotInt" [a, d] else rt "natDiv" [a, d]
      | _ => if f.lower d ≥ 1 then opApp "quotInt" [a, d] else natInline "natDiv" a d
  | .app (.call g) as => do
    let as ← as.mapM (natPlain f)
    modify fun s => { s with calls := s.calls.push (g, as.map f.lower) }
    return .app (.call g) as
  | .call g => do
    modify fun s => { s with escapes := s.escapes.push g }
    return .call g
  | .app (.lam [x] k) [v] => do
    let v ← natPlain f v
    return .app (.lam [x] (← natPlain { f with tests := (x, v) :: f.tests } k)) [v]
  -- a test's two alternatives are false and true, by position
  | .case s [(tf, xf, ef), (tt, xt, et)] => do
    return .case (← natPlain f s)
      [(tf, xf, ← natPlain (f.learn s false) ef), (tt, xt, ← natPlain (f.learn s true) et)]
  | .lam ps b => return .lam ps (← natPlain f b)
  | .app g as => return .app (← natPlain f g) (← as.mapM (natPlain f))
  | .tuple ts => return .tuple (← ts.mapM (natPlain f))
  | .inj c i fs => return .inj c i (← fs.mapM (natPlain f))
  | .case s alts => return .case (← natPlain f s) (← alts.mapM fun (t, x, e) => return (t, x, ← natPlain f e))
  | t => return t

/-- The pass over every function. A parameter's lower bound is the least over the calls of
its function, each argument bounded under the facts of its place; a function that stands
elsewhere than at the head of a call with all its arguments has none. Every round's bounds
hold (the first assumes nothing), so the rounds need not reach a fixed point: with them
`n % d` in a loop that starts at `d = 2` and goes on with `d + 1` is the machine's. -/
def natPlainAll (funcs : Array (String × T)) : Array (String × T) := Id.run do
  let arity : Std.HashMap String Nat := funcs.foldl (init := {}) fun m (n, t) =>
    m.insert n (match t with | .lam ps _ => ps.length | _ => 0)
  let mut bounds : Std.HashMap String (List Int) := {}
  let mut out := funcs
  for _ in [0:4] do
    let mut sites : NatSites := {}
    let mut res := #[]
    for (n, t) in funcs do
      match t with
      | .lam ps b =>
        let ge := ((bounds.get? n).map fun bs => (ps.zip bs).filter (·.2 ≥ 1)).getD []
        let (b, s) := (natPlain { ge } b).run sites
        sites := s
        res := res.push (n, T.lam ps b)
      | t =>
        let (t, s) := (natPlain {} t).run sites
        sites := s
        res := res.push (n, t)
    out := res
    let mut next : Std.HashMap String (List Int) := {}
    let mut loose : Std.HashSet String := sites.escapes.foldl (·.insert ·) {}
    for (g, lbs) in sites.calls do
      if let some k := arity.get? g then
        if lbs.length < k then loose := loose.insert g
        else next := next.insert g (match next.get? g with
          | some old => List.zipWith min old (lbs.take k)
          | none => lbs.take k)
    bounds := loose.fold (fun m g => m.erase g) next
  return out

/-! ## Parallel `&&` and `||` between self-calls

Lean compiles `a && b` to `cases a | false => false | true => b`, which demands `b` only
after `a`: two halves of a divide-and-conquer check run one after the other. Where both
`a` and `b` are calls of the function being defined, the pass writes the parallel
`__LeanRT.andPar a b` (and `orPar` for `||`), which demands both at once. It is
speculation: `b` is evaluated even when `a` is false, so it is limited to self-calls, the
idiom of a recursive check, never to a guard such as `i < n && a[i] > 0`. The false
(true) value of the short cut may be a variable known false (true) in the alternative
of an enclosing `case` on it, as LCNF writes it. -/

def isSelfCall (self : String) : T → Bool
  | .app (.call f) _ => f == self
  | _ => false

/-- A self-call with an argument that is a field of a payload taken apart by an enclosing
`case` on data: structural recursion on a smaller value, so evaluating it early ends. -/
def isStructSelfCall (self : String) (fields : List String) : T → Bool
  | .app (.call f) as => f == self && as.any fun
      | .app (.sel _) [.var v] => fields.contains v
      | _ => false
  | _ => false

def isBoolVal (b : Bool) (known : List String) : T → Bool
  | .inj c i [] => (c == "Bool.true" && i == 1 && b) || (c == "Bool.false" && i == 0 && !b)
  | .var x => known.contains x
  | _ => false

/-- Whether `a op b` may evaluate `b` early: both halves are self-calls (divide and
conquer), or `b` is a structural self-call (a fold down a list, as `List.all`). -/
def mayParallel (self : String) (fields : List String) (a b : T) : Bool :=
  (isSelfCall self a && isSelfCall self b) || isStructSelfCall self fields b

partial def parAndOr (self : String) (fs kf kt : List String) : T → T
  | .case s [(tf, xf, ef), (tt, xt, et)] =>
    if tf == "Bool.false" && tt == "Bool.true" then
      let (kf', kt') := match s with | .var v => (v :: kf, v :: kt) | _ => (kf, kt)
      let ef := parAndOr self fs kf' kt ef
      let et := parAndOr self fs kf kt' et
      let s := parAndOr self fs kf kt s
      if mayParallel self fs s et && isBoolVal false kf' ef then rt "andPar" [s, et]
      else if mayParallel self fs s ef && isBoolVal true kt' et then rt "orPar" [s, ef]
      else .case s [(tf, xf, ef), (tt, xt, et)]
    else
      .case (parAndOr self fs kf kt s) [(tf, xf, parAndOr self (xf :: fs) kf kt ef),
        (tt, xt, parAndOr self (xt :: fs) kf kt et)]
  | .lam ps b => .lam ps (parAndOr self fs kf kt b)
  | .app f as => .app (parAndOr self fs kf kt f) (as.map (parAndOr self fs kf kt))
  | .tuple ts => .tuple (ts.map (parAndOr self fs kf kt))
  | .inj c i fs' => .inj c i (fs'.map (parAndOr self fs kf kt))
  | .case s alts => .case (parAndOr self fs kf kt s) (alts.map fun (t, x, e) => (t, x, parAndOr self (x :: fs) kf kt e))
  | t => t

/-! ## No speculation where the quantifier changes

`andPar` runs every element: nothing is lost where the property holds, as in a proof by
evaluation. An `orPar` in the work of an element (a `List.any`) then evaluates what the
short cut would skip, for every element. So a function with `orPar` that is reached from
the work of a function with `andPar` -- from its body, or from an argument of a call to
it -- gets the sequential `case` back, and the reverse. An operation below itself stays
parallel, and so does one below the other in the same function. -/

structure Pols where
  all : Bool := false
  any : Bool := false
  deriving BEq, Inhabited

namespace Pols
def union (a b : Pols) : Pols := ⟨a.all || b.all, a.any || b.any⟩
def inter (a b : Pols) : Pols := ⟨a.all && b.all, a.any && b.any⟩
def minus (a b : Pols) : Pols := ⟨a.all && !b.all, a.any && !b.any⟩
def flip (a : Pols) : Pols := ⟨a.any, a.all⟩
def none (a : Pols) : Bool := !a.all && !a.any
end Pols

/-- The parallel operations a term uses. -/
partial def T.pars : T → Pols
  | .call "__LeanRT.andPar" => { all := true }
  | .call "__LeanRT.orPar" => { any := true }
  | .lam _ b => b.pars
  | .app f as => as.foldl (fun p a => p.union a.pars) f.pars
  | .tuple ts => ts.foldl (fun p a => p.union a.pars) {}
  | .inj _ _ fs => fs.foldl (fun p a => p.union a.pars) {}
  | .case s alts => alts.foldl (fun p (_, _, e) => p.union e.pars) s.pars
  | _ => {}

/-- The functions a term names. -/
partial def T.calls : T → List String
  | .call n => [n]
  | .lam _ b => b.calls
  | .app f as => f.calls ++ as.flatMap T.calls
  | .tuple ts => ts.flatMap T.calls
  | .inj _ _ fs => fs.flatMap T.calls
  | .case s alts => s.calls ++ alts.flatMap fun (_, _, e) => e.calls
  | _ => []

/-- The functions an argument hands over to be called: named bare, applied to fewer
arguments than they take, or named under a lambda. A variable bound by a `let` stands for
its value. -/
partial def T.passed (arity : String → Nat) (env : List (String × List String)) (under : Bool) :
    T → List String
  | .call n => [n]
  | .var x => (env.lookup x).getD []
  | .lam _ b => b.passed arity env true
  | .app (.call f) as =>
    let r := as.flatMap (T.passed arity env under)
    if under || as.length < arity f then f :: r else r
  | .app (.var _) as => as.flatMap (T.passed arity env under)
  | .app f as => f.passed arity env under ++ as.flatMap (T.passed arity env under)
  | .tuple ts => ts.flatMap (T.passed arity env under)
  | .inj _ _ fs => fs.flatMap (T.passed arity env under)
  | .case s alts => s.passed arity env under ++ alts.flatMap fun (_, _, e) => e.passed arity env under
  | _ => []

/-- For each call of a function, what its arguments hand over: `(callee, functions)`. -/
partial def T.argCalls (arity : String → Nat) (env : List (String × List String)) :
    T → List (String × List String)
  | .app (.lam [x] k) [v] =>
    v.argCalls arity env ++ k.argCalls arity ((x, v.passed arity env false) :: env)
  | .app (.call f) as =>
    (f, as.flatMap (T.passed arity env false)) :: as.flatMap (T.argCalls arity env)
  | .app f as => f.argCalls arity env ++ as.flatMap (T.argCalls arity env)
  | .lam _ b => b.argCalls arity env
  | .tuple ts => ts.flatMap (T.argCalls arity env)
  | .inj _ _ fs => fs.flatMap (T.argCalls arity env)
  | .case s alts => s.argCalls arity env ++ alts.flatMap fun (_, _, e) => e.argCalls arity env
  | _ => []

/-- The least map with `m h ⊇ init h`, and `m h ⊇ m s ∪ add` for every edge `(s, h, add)`. -/
def polClosure (init : Std.HashMap String Pols) (edges : Array (String × String × Pols)) :
    Std.HashMap String Pols := Id.run do
  let mut out : Std.HashMap String (Array String) := {}
  let mut m := init
  for (s, h, add) in edges do
    out := out.alter s fun o => some ((o.getD #[]).push h)
    unless add.none do m := m.insert h ((m.getD h {}).union add)
  let mut work : Array String := m.fold (fun w k p => if p.none then w else w.push k) #[]
  let mut i := 0
  while i < work.size do
    let s := work[i]!
    i := i + 1
    let ps := m.getD s {}
    for h in out.getD s #[] do
      let old := m.getD h {}
      let new := old.union ps
      if new != old then
        m := m.insert h new
        work := work.push h
  return m

/-- The operations of each function that lie below the other operation. -/
def polDrops (funcs : Array (String × T)) : Std.HashMap String Pols := Id.run do
  let own : Std.HashMap String Pols := funcs.foldl (init := {}) fun m (n, t) =>
    let p := t.pars
    if p.none then m else m.insert n p
  let total : Pols := own.fold (fun a _ p => a.union p) {}
  unless total.all && total.any do return {}
  let arities : Std.HashMap String Nat := funcs.foldl (init := {}) fun m (n, t) =>
    match t with
    | .lam ps _ => m.insert n ps.length
    | _ => m
  let arity := fun f => arities.getD f 0
  let calls := funcs.map fun (n, t) => (n, t.calls.eraseDups)
  let args := funcs.flatMap fun (_, t) => (t.argCalls arity []).toArray
  let below : Array (String × String × Pols) := calls.flatMap fun (f, hs) => hs.toArray.map fun h => (h, f, {})
  let mut drops : Std.HashMap String Pols := {}
  let mut seen : Std.HashMap String Pols := {}
  -- the outer operation stays: a dropped one no longer counts for what it reaches
  for _ in [0:6] do
    let kept : Std.HashMap String Pols := own.fold (init := {}) fun m n p => m.insert n (p.minus (drops.getD n {}))
    let reach := polClosure kept below
    let ctx := polClosure {} <|
      (calls.flatMap fun (f, hs) => (hs.filter (· != f)).toArray.map fun h => (f, h, kept.getD f {})) ++
      args.flatMap fun (p, hs) => hs.toArray.map fun h => (p, h, reach.getD p {})
    let next : Std.HashMap String Pols := own.fold (init := {}) fun m n p =>
      let d := p.inter (ctx.getD n {}).flip
      if d.none then m else m.insert n d
    let same := next.size == drops.size && next.fold (fun ok n p => ok && drops.getD n {} == p) true
    seen := next.fold (fun m n p => m.insert n ((m.getD n {}).union p)) seen
    drops := next
    if same then return drops
  return seen

/-- The sequential `case` in place of the operations `d`. -/
partial def seqPar (d : Pols) : T → T
  | .app (.call "__LeanRT.andPar") [a, b] =>
    let (a, b) := (seqPar d a, seqPar d b)
    if d.all then .case a [("Bool.false", "%%f", .inj "Bool.false" 0 []), ("Bool.true", "%%t", b)]
    else rt "andPar" [a, b]
  | .app (.call "__LeanRT.orPar") [a, b] =>
    let (a, b) := (seqPar d a, seqPar d b)
    if d.any then .case a [("Bool.false", "%%f", b), ("Bool.true", "%%t", .inj "Bool.true" 1 [])]
    else rt "orPar" [a, b]
  | .lam ps b => .lam ps (seqPar d b)
  | .app f as => .app (seqPar d f) (as.map (seqPar d))
  | .tuple ts => .tuple (ts.map (seqPar d))
  | .inj c i fs => .inj c i (fs.map (seqPar d))
  | .case s alts => .case (seqPar d s) (alts.map fun (t, x, e) => (t, x, seqPar d e))
  | t => t

def noCrossSpeculation (funcs : Array (String × T)) : Array (String × T) :=
  let drops := polDrops funcs
  if drops.isEmpty then funcs
  else funcs.map fun (n, t) => match drops.get? n with
    | some d => (n, seqPar d t)
    | none => (n, t)

def declT (d : Decl .pure) : M T := do
  noteParams d.params
  match d.value with
  | .code c =>
    let b ← codeT c
    return .lam (d.params.toList.map (fv ·.fvarId)) (parAndOr (nm d.name) [] [] [] b)
  | .extern _ =>
    modify fun s => { s with missing := s.missing.push d.name }
    return opApp "error" [.str s!"no LambdaBase definition for the built-in {d.name}"]

/-- Every function reachable from `target`, with its name; the missing built-ins. -/
def translate (target : Name) (checked := false) (repl : NameMap Name := {}) :
    CoreM (Array (String × T) × Array Name × Nat) := do
  let act : M (Array (String × T)) := do
    need target
    let mut out := #[]
    let mut i := 0
    while i < (← get).queue.size do
      let n := (← get).queue[i]!
      i := i + 1
      match ← getMonoDecl? n with
      | some d => out := out.push (nm n, ← declT d)
      | none =>
        modify fun s => { s with missing := s.missing.push n }
        out := out.push (nm n, opApp "error" [.str s!"no compiled code for {n}"])
    return out
  let (funcs, st) ← act.run { checked, repl }
  return (funcs, st.missing, st.queue.size)

/-- The program: an entry `LeanLB.main` that evaluates `target` (a `Bool` becomes 0 or 1).
`speculate` keeps `orPar` below `andPar`, and the reverse. -/
def program (target : Name) (checked := false) (repl : NameMap Name := {})
    (speculate := false) :
    CoreM (String × Array Name × Nat) := do
  let some d ← getMonoDecl? target | throwError "{target} has no compiled code (is it noncomputable?)"
  unless d.params.isEmpty do throwError "{target} takes parameters: export a constant"
  let (funcs, missing, n) ← translate target checked repl
  let funcs := natPlainAll funcs
  -- `List.range n` is 0 .. n-1: the pass splits a fold over it by its indices
  let hints := if funcs.any (·.1 == "List.range") then ["; %autopar range List.range"] else []
  let funcs := if speculate then funcs else noCrossSpeculation funcs
  let funcs := funcs.map fun (f, t) => s!"  (func {atom f} {t.render})"
  let body := if d.type.isConstOf ``Bool then
      boolCase (.call (nm target)) (.int 0) (.int 1)
    else .call (nm target)
  let rtFuncs := runtime.map fun (f, t) => s!"  (func __LeanRT.{f} {t})"
  let src := String.intercalate "\n" <|
    [s!"; generated by LeanLB from {target}",
     "; %autopar library __LeanRT",
     "; %autopar assoc __LeanRT.andPar unit Bool.true comm",
     "; %autopar assoc __LeanRT.orPar unit Bool.false comm"] ++ hints ++
    ["(lambdabase 2", "  (module LeanLB)", "  (main LeanLB.main)",
     s!"  (func LeanLB.main {body.render})"] ++ funcs.toList ++ rtFuncs ++ [")"]
  return (src ++ "\n", missing, n)

/-- `#lbs_export c "File.lbs"` writes the program that evaluates the constant `c`; with
`speculate` after the file, `orPar` stays below `andPar`, and the reverse. -/
elab "#lbs_export " id:ident path:str spec:(&" speculate")? : command => do
  let n ← Elab.Command.liftCoreM <| Elab.realizeGlobalConstNoOverloadWithInfo id
  let (src, missing, count) ← Elab.Command.liftCoreM <| program n (speculate := spec.isSome)
  IO.FS.writeFile path.getString src
  let miss := if missing.isEmpty then "" else s!"; missing: {missing.toList}"
  logInfo m!"wrote {path.getString}: {count} functions{miss}"

end LeanLB
