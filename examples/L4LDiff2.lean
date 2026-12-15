import Lean4Lean.Environment
import L4LShims
open Lean Elab Command Lean4Lean

/-! Differential tests: each `#expect n := t` evaluates `t` natively, and defines
`n : Bool` as `t == <that value>` (strict equality on `Expr`), exported for the net. -/

class StrictEq (α : Type) where eq : α → α → Bool
instance : StrictEq Expr := ⟨Expr.equal⟩
instance : StrictEq Nat := ⟨(· == ·)⟩
instance : StrictEq Bool := ⟨(· == ·)⟩
instance : StrictEq Name := ⟨(· == ·)⟩
instance : StrictEq Level := ⟨(· == ·)⟩
instance [StrictEq α] : StrictEq (List α) := ⟨fun a b => a.length == b.length && (a.zip b).all fun (x, y) => StrictEq.eq x y⟩
instance [StrictEq α] [StrictEq β] : StrictEq (α × β) := ⟨fun (a, b) (c, d) => StrictEq.eq a c && StrictEq.eq b d⟩

elab "#expect " n:ident " := " t:term : command => do
  let d := n.getId
  liftTermElabM do
    let v ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    let ty ← Meta.inferType v
    let tmp := d ++ `value
    addAndCompile (.defnDecl (mkDefinitionValEx tmp [] ty v .opaque .safe [tmp]))
    let native ← match ty with
      | .const ``Expr _ => pure (toExpr (← unsafe evalConst Expr tmp))
      | .const ``Nat _ => pure (toExpr (← unsafe evalConst Nat tmp))
      | .const ``Bool _ => pure (toExpr (← unsafe evalConst Bool tmp))
      | .const ``Name _ => pure (toExpr (← unsafe evalConst Name tmp))
      | .const ``Level _ => pure (toExpr (← unsafe evalConst Level tmp))
      | _ => do
        unless ty == toTypeExpr (List Expr) do throwError "#expect: unsupported type {ty}"
        pure (toExpr (← unsafe evalConst (List Expr) tmp))
    let inst ← Meta.synthInstance (mkApp (mkConst ``StrictEq) ty)
    let body := mkApp4 (mkConst ``StrictEq.eq) ty inst (mkConst tmp) native
    addAndCompile (.defnDecl (mkDefinitionValEx d [] (mkConst ``Bool) body .opaque .safe [d]))

def A : Expr := .const `A []
def P : Expr := .sort .zero
def f : Expr := .const `f []
def fv (i : Nat) : Expr := .fvar ⟨Name.mkNum `_ind_fresh i⟩
def bigCtx (n : Nat) : LocalContext :=
  (List.range n).foldl (fun l i => l.mkLocalDecl ⟨Name.mkNum `_ind_fresh i⟩ (Name.mkNum `a i)
    (if i == 0 then P else fv (i - 1)) .default) {}
def args : Array Expr := #[A, P, fv 1, fv 2]

#expect e1 := (args[1:].toArray).toList
#expect e2 := mkAppN f args[2:]
#expect e3 := (bigCtx 3).mkForall #[fv 0, fv 1, fv 2] (.app (fv 2) (fv 0))
#expect e4 := (bigCtx 40).mkForall ((List.range 40).toArray.map fv) (fv 39)
#expect e5 := (bigCtx 40).mkLambda #[fv 30, fv 35] (.app (fv 35) (fv 30))
#expect e6 := (`motive).appendIndexAfter 2
#expect e7 := (`x).appendAfter "_ih"
#expect e8 := (`Two.a).replacePrefix `Two .anonymous
#expect e9 := (Array.ofFn fun i : Fin 3 => Expr.bvar (3 - 1 - i.1)).toList
#expect e10 := (#[A, P, f].modify 1 fun _ => A).toList
#expect e11 := (mkAppN f #[A, P]).withApp fun g as => mkAppN g as.reverse
#expect e12 := (Expr.mdata {} (Expr.app f A)).consumeTypeAnnotations
#expect e13 := ((bigCtx 40).get! ⟨Name.mkNum `_ind_fresh 33⟩).type
#expect e14 := ((bigCtx 40).find? ⟨Name.mkNum `_ind_fresh 7⟩).isSome
#expect e15 := (Name.mkNum `_ind_fresh 5).hash.toNat == (Name.mkNum `_ind_fresh 5).hash.toNat
#expect e16 := (mkAppN f args).getAppFn
#expect e17 := ((mkAppN f args).getAppArgs[2:].toArray).toList
#expect e18 := (mkAppN (mkAppN f args[0:1]) args[1:]).getAppNumArgs

def allE : List Bool := [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18]
#eval allE
def diffCode2 : Nat := allE.foldr (fun b acc => 2 * acc + (if b then 0 else 1)) 0
#lbs_export_kernel diffCode2 "out/b/diff2.lbs"
#lbs_export_kernel e1 "out/b/e1.lbs"
#lbs_export_kernel e2 "out/b/e2.lbs"
#lbs_export_kernel e3 "out/b/e3.lbs"
#lbs_export_kernel e4 "out/b/e4.lbs"
#lbs_export_kernel e5 "out/b/e5.lbs"
#lbs_export_kernel e6 "out/b/e6.lbs"
#lbs_export_kernel e7 "out/b/e7.lbs"
#lbs_export_kernel e8 "out/b/e8.lbs"
#lbs_export_kernel e9 "out/b/e9.lbs"
#lbs_export_kernel e10 "out/b/e10.lbs"
#lbs_export_kernel e11 "out/b/e11.lbs"
#lbs_export_kernel e12 "out/b/e12.lbs"
#lbs_export_kernel e13 "out/b/e13.lbs"
#lbs_export_kernel e14 "out/b/e14.lbs"
#lbs_export_kernel e15 "out/b/e15.lbs"
#lbs_export_kernel e16 "out/b/e16.lbs"
#lbs_export_kernel e17 "out/b/e17.lbs"
#lbs_export_kernel e18 "out/b/e18.lbs"
