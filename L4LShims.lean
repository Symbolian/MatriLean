/-
Lean definitions of the kernel's C++ term operations, for running lean4lean on the net.

Lean's runtime implements `Expr.instantiate`, `abstract`, `eqv`, the cached `Expr.Data`
and friends in C++ (`@[extern]`), so LeanLB has no code to translate for them. The
definitions below have the same signatures and are put in their place by a replacement
table (`kernelReplacements`), as `implemented_by` would. They follow lean4lean's models
of the same functions (`Lean4Lean/Verify/Axioms.lean`, Apache-2.0), which lean4lean
states equal to the C++ ones by axioms (`instantiate1_eq`, `eqv_eq`, ...). So the net
runs the kernel as lean4lean's proofs model it.

Pointer equality: lean4lean's `ptrEqExpr` is pointer equality and the kernel's control
flow depends on it (`isDefEqCore` re-runs while `whnfCore` returns a new object). The
net has no addresses; strict structural equality takes its place. It is consistent with
lean4lean's axiom `ptrEqExpr_eq : ptrEqExpr a b → a = b`.
-/
import Lean
import LeanLB

open Lean

namespace LeanLB.Shim

/-! ## The cached data of `Expr` and `Level` nodes -/

def exprMkData (h : UInt64) (looseBVarRange : Nat) (approxDepth : UInt32)
    (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) : Expr.Data :=
  let approxDepth : UInt8 := if approxDepth > 255 then 255 else approxDepth.toUInt8
  if looseBVarRange > Nat.pow 2 20 - 1 then panic! "bound variable index is too big"
  else
  h.toUInt32.toUInt64 +
  approxDepth.toUInt64.shiftLeft 32 +
  hasFVar.toUInt64.shiftLeft 40 +
  hasExprMVar.toUInt64.shiftLeft 41 +
  hasLevelMVar.toUInt64.shiftLeft 42 +
  hasLevelParam.toUInt64.shiftLeft 43 +
  looseBVarRange.toUInt64.shiftLeft 44

def exprMkAppData (fData : Expr.Data) (aData : Expr.Data) : Expr.Data :=
  let depth          := max fData.approxDepth.toUInt16 aData.approxDepth.toUInt16 + 1
  let approxDepth    := if depth > 255 then 255 else depth.toUInt8
  let looseBVarRange := max fData.looseBVarRange aData.looseBVarRange
  let hash           := mixHash fData aData
  let fData : UInt64 := fData
  let aData : UInt64 := aData
  (fData ||| aData) &&& (15 : UInt64) <<< (40 : UInt64) |||
  hash.toUInt32.toUInt64 |||
  approxDepth.toUInt64 <<< (32 : UInt64) |||
  looseBVarRange.toUInt64 <<< (44 : UInt64)

def levelMkData (h : UInt64) (depth : Nat) (hasMVar hasParam : Bool) : Level.Data :=
  if depth > Nat.pow 2 24 - 1 then panic! "universe level depth is too big"
  else
    h.toUInt32.toUInt64 +
    hasMVar.toUInt64.shiftLeft 32 +
    hasParam.toUInt64.shiftLeft 33 +
    depth.toUInt64.shiftLeft 40

/-! ## Names and levels -/

def nameBeq : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p s, .str p' s' => s == s' && nameBeq p p'
  | .num p i, .num p' i' => i == i' && nameBeq p p'
  | _, _ => false

def levelBeq : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelBeq a b
  | .max a b, .max a' b' => levelBeq a a' && levelBeq b b'
  | .imax a b, .imax a' b' => levelBeq a a' && levelBeq b b'
  | .param n, .param n' => nameBeq n n'
  | .mvar m, .mvar m' => nameBeq m.name m'.name
  | _, _ => false

/-- `Name.quickCmp` without its pointer-equality fast path. -/
def nameQuickCmp (n₁ n₂ : Name) : Ordering :=
  match compare n₁.hash n₂.hash with
  | .eq => n₁.quickCmpAux n₂
  | ord => ord

/-! ## Bound variables -/

def liftLooseBVars (e : Expr) (s d : Nat) : Expr :=
  match e with
  | .bvar i => .bvar (if i < s then i else i + d)
  | .mdata m e => .mdata m (liftLooseBVars e s d)
  | .proj n i e => .proj n i (liftLooseBVars e s d)
  | .app f a => .app (liftLooseBVars f s d) (liftLooseBVars a s d)
  | .lam n t b bi => .lam n (liftLooseBVars t s d) (liftLooseBVars b (s+1) d) bi
  | .forallE n t b bi => .forallE n (liftLooseBVars t s d) (liftLooseBVars b (s+1) d) bi
  | .letE n t v b bi =>
    .letE n (liftLooseBVars t s d) (liftLooseBVars v s d) (liftLooseBVars b (s+1) d) bi
  | e => e

def lowerLooseBVars (e : Expr) (s d : Nat) : Expr :=
  if s < d then e else
  match e with
  | .bvar i => .bvar (if i < s then i else i - d)
  | .mdata m e => .mdata m (lowerLooseBVars e s d)
  | .proj n i e => .proj n i (lowerLooseBVars e s d)
  | .app f a => .app (lowerLooseBVars f s d) (lowerLooseBVars a s d)
  | .lam n t b bi => .lam n (lowerLooseBVars t s d) (lowerLooseBVars b (s+1) d) bi
  | .forallE n t b bi => .forallE n (lowerLooseBVars t s d) (lowerLooseBVars b (s+1) d) bi
  | .letE n t v b bi =>
    .letE n (lowerLooseBVars t s d) (lowerLooseBVars v s d) (lowerLooseBVars b (s+1) d) bi
  | e => e

def hasLooseBVar : Expr → Nat → Bool
  | .bvar i, d => i == d
  | .mdata _ e, d | .proj _ _ e, d => hasLooseBVar e d
  | .app f a, d => hasLooseBVar f d || hasLooseBVar a d
  | .lam _ t b _, d | .forallE _ t b _, d => hasLooseBVar t d || hasLooseBVar b (d+1)
  | .letE _ t v b _, d => hasLooseBVar t d || hasLooseBVar v d || hasLooseBVar b (d+1)
  | _, _ => false

def instantiate1Go (subst : Expr) : Expr → Nat → Expr
  | e@(.bvar i), d =>
    if i < d then e else if i == d then liftLooseBVars subst 0 d else .bvar (i - 1)
  | .mdata m e, d => .mdata m (instantiate1Go subst e d)
  | .proj s i e, d => .proj s i (instantiate1Go subst e d)
  | .app f a, d => .app (instantiate1Go subst f d) (instantiate1Go subst a d)
  | .lam n t b bi, d => .lam n (instantiate1Go subst t d) (instantiate1Go subst b (d+1)) bi
  | .forallE n t b bi, d =>
    .forallE n (instantiate1Go subst t d) (instantiate1Go subst b (d+1)) bi
  | .letE n t v b bi, d =>
    .letE n (instantiate1Go subst t d) (instantiate1Go subst v d) (instantiate1Go subst b (d+1)) bi
  | e, _ => e

def instantiate1 (e subst : Expr) : Expr :=
  if e.looseBVarRange == 0 then e else instantiate1Go subst e 0

/-- Simultaneous instantiation of `bvar k … bvar (k + n - 1)` by `subst[0] … subst[n-1]`
(lean4lean's `instantiateN`, on an array). -/
def instantiateGo (subst : Array Expr) : Expr → Nat → Expr
  | e@(.bvar i), d =>
    if i < d then e
    else match subst[i - d]? with
      | some a => liftLooseBVars a 0 d
      | none => .bvar (i - subst.size)
  | .mdata m e, d => .mdata m (instantiateGo subst e d)
  | .proj s i e, d => .proj s i (instantiateGo subst e d)
  | .app f a, d => .app (instantiateGo subst f d) (instantiateGo subst a d)
  | .lam n t b bi, d => .lam n (instantiateGo subst t d) (instantiateGo subst b (d+1)) bi
  | .forallE n t b bi, d =>
    .forallE n (instantiateGo subst t d) (instantiateGo subst b (d+1)) bi
  | .letE n t v b bi, d =>
    .letE n (instantiateGo subst t d) (instantiateGo subst v d) (instantiateGo subst b (d+1)) bi
  | e, _ => e

def instantiate (e : Expr) (subst : Array Expr) : Expr :=
  if subst.isEmpty || e.looseBVarRange == 0 then e else instantiateGo subst e 0

def instantiateRev (e : Expr) (subst : Array Expr) : Expr := instantiate e subst.reverse

def instantiateRange (e : Expr) (start stop : Nat) (subst : Array Expr) : Expr :=
  instantiate e (subst.extract start stop)

def instantiateRevRange (e : Expr) (start stop : Nat) (subst : Array Expr) : Expr :=
  instantiateRev e (subst.extract start stop)

/-- Under `d` binders, `xs[i]` (a free variable) becomes `bvar (d + xs.size - 1 - i)`;
the last occurrence of a repeated variable wins (lean4lean's `abstractN`). -/
def abstractIdx (xs : Array Expr) (v : FVarId) : Nat → Option Nat
  | 0 => none
  | k + 1 => match xs[k]? with
    | some (.fvar w) => if nameBeq v.name w.name then some (xs.size - 1 - k) else abstractIdx xs v k
    | _ => abstractIdx xs v k

def abstractGo (xs : Array Expr) : Expr → Nat → Expr
  | e@(.fvar v), d =>
    match abstractIdx xs v xs.size with
    | some r => .bvar (d + r)
    | none => e
  | .mdata m e, d => .mdata m (abstractGo xs e d)
  | .proj s i e, d => .proj s i (abstractGo xs e d)
  | .app f a, d => .app (abstractGo xs f d) (abstractGo xs a d)
  | .lam n t b bi, d => .lam n (abstractGo xs t d) (abstractGo xs b (d+1)) bi
  | .forallE n t b bi, d => .forallE n (abstractGo xs t d) (abstractGo xs b (d+1)) bi
  | .letE n t val b bi, d =>
    .letE n (abstractGo xs t d) (abstractGo xs val d) (abstractGo xs b (d+1)) bi
  | e, _ => e

def abstract (e : Expr) (xs : Array Expr) : Expr :=
  if xs.isEmpty || !e.hasFVar then e else abstractGo xs e 0

def abstractRange (e : Expr) (n : Nat) (xs : Array Expr) : Expr :=
  abstract e (xs.extract 0 n)

/-! ## Equality, traversal -/

def eqvGo (strict : Bool) : Expr → Expr → Bool
  | .bvar i, .bvar i' => i == i'
  | .lit l, .lit l' => l == l'
  | .mvar m, .mvar m' => nameBeq m.name m'.name
  | .fvar v, .fvar v' => nameBeq v.name v'.name
  | .sort u, .sort u' => levelBeq u u'
  | .mdata d e, .mdata d' e' => eqvGo strict e e' && d.entries == d'.entries
  | .proj s i e, .proj s' i' e' => eqvGo strict e e' && nameBeq s s' && i == i'
  | .const n ls, .const n' ls' => nameBeq n n' && levelsBeq ls ls'
  | .app f a, .app f' a' => eqvGo strict f f' && eqvGo strict a a'
  | .lam n t b bi, .lam n' t' b' bi'
  | .forallE n t b bi, .forallE n' t' b' bi' =>
    eqvGo strict t t' && eqvGo strict b b' && (!strict || (nameBeq n n' && bi == bi'))
  | .letE n t v b nd, .letE n' t' v' b' nd' =>
    eqvGo strict t t' && eqvGo strict v v' && eqvGo strict b b' && nd == nd' &&
      (!strict || nameBeq n n')
  | _, _ => false
where
  levelsBeq : List Level → List Level → Bool
    | [], [] => true
    | u :: us, u' :: us' => levelBeq u u' && levelsBeq us us'
    | _, _ => false

def eqv (a b : Expr) : Bool := eqvGo false a b
def equal (a b : Expr) : Bool := eqvGo true a b

def replaceImpl (f? : Expr → Option Expr) (e : Expr) : Expr := e.replaceNoCache f?

def findImpl? (p : Expr → Bool) (e : Expr) : Option Expr :=
  if p e then some e else
  match e with
  | .mdata _ b | .proj _ _ b => findImpl? p b
  | .app f a => (findImpl? p f).orElse fun _ => findImpl? p a
  | .lam _ t b _ | .forallE _ t b _ => (findImpl? p t).orElse fun _ => findImpl? p b
  | .letE _ t v b _ =>
    (findImpl? p t).orElse fun _ => (findImpl? p v).orElse fun _ => findImpl? p b
  | _ => none

def dbgToString (_ : Expr) : String := "<expr>"

/-! ## lean4lean's pointer equality -/

def ptrEqExpr (a b : Expr) : Bool := equal a b
def ptrEqConstantInfo (a b : ConstantInfo) : Bool := nameBeq a.name b.name

end LeanLB.Shim

namespace LeanLB

/-- C++ (or pointer-based) functions and the definitions put in their place. -/
def kernelReplacements : List (Name × Name) := [
  (``Lean.Expr.mkData, ``Shim.exprMkData),
  (``Lean.Expr.mkAppData, ``Shim.exprMkAppData),
  (``Lean.Level.mkData, ``Shim.levelMkData),
  (``Lean.Name.beq, ``Shim.nameBeq),
  (``Lean.Level.beq, ``Shim.levelBeq),
  (Name.mkNum `_private.Lean.Data.Name 0 ++ `Lean.Name.quickCmpImpl, ``Shim.nameQuickCmp),
  (``Lean.Expr.liftLooseBVars, ``Shim.liftLooseBVars),
  (``Lean.Expr.lowerLooseBVars, ``Shim.lowerLooseBVars),
  (``Lean.Expr.hasLooseBVar, ``Shim.hasLooseBVar),
  (``Lean.Expr.instantiate1, ``Shim.instantiate1),
  (``Lean.Expr.instantiate, ``Shim.instantiate),
  (``Lean.Expr.instantiateRev, ``Shim.instantiateRev),
  (``Lean.Expr.instantiateRange, ``Shim.instantiateRange),
  (``Lean.Expr.instantiateRevRange, ``Shim.instantiateRevRange),
  (``Lean.Expr.abstract, ``Shim.abstract),
  (``Lean.Expr.abstractRange, ``Shim.abstractRange),
  (``Lean.Expr.eqv, ``Shim.eqv),
  (``Lean.Expr.equal, ``Shim.equal),
  (``Lean.Expr.replaceImpl, ``Shim.replaceImpl),
  (``Lean.Expr.findImpl?, ``Shim.findImpl?),
  (``Lean.Expr.dbgToString, ``Shim.dbgToString),
  (`Lean4Lean.ptrEqExpr, ``Shim.ptrEqExpr),
  (`Lean4Lean.ptrEqConstantInfo, ``Shim.ptrEqConstantInfo)]

/-- `#lbs_export_kernel c "File.lbs"`: `#lbs_export` with `kernelReplacements`. -/
elab "#lbs_export_kernel " id:ident path:str : command => do
  let n ← Elab.Command.liftCoreM <| Elab.realizeGlobalConstNoOverloadWithInfo id
  let repl := kernelReplacements.foldl (fun m (a, b) => m.insert a b) ({} : NameMap Name)
  let (src, missing, count) ← Elab.Command.liftCoreM <| program n (repl := repl)
  IO.FS.writeFile path.getString src
  let miss := if missing.isEmpty then "" else s!"; missing: {missing.toList}"
  logInfo m!"wrote {path.getString}: {count} functions{miss}"

end LeanLB
