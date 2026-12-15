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
def x : Expr := .fvar ⟨`x⟩
def y : Expr := .fvar ⟨`y⟩
def lctx2 : LocalContext :=
  ({} : LocalContext).mkLocalDecl ⟨`x⟩ `x P .default |>.mkLocalDecl ⟨`y⟩ `y x .default

#expect d1 := lctx2.mkForall #[x, y] (.app y x)
#expect d2 := lctx2.mkLambda #[x, y] y
#expect d3 := (Expr.forallE `a P (.forallE `b (.bvar 0) (.bvar 1) .default) .default).bindingBody!.instantiate1 A
#expect d4 := (Expr.app (.bvar 1) (.bvar 0)).instantiateRev #[A, P]
#expect d5 := (Expr.app (.bvar 2) (.bvar 0)).instantiateRange 1 3 #[x, A, P]
#expect d6 := (Expr.app x (.app y x)).abstractRange 2 #[x, y]
#expect d7 := (Expr.lam `a P (.app (.bvar 0) (.bvar 3)) .default).lowerLooseBVars 2 1
#expect d8 := (Expr.lam `a P (.app (.bvar 0) (.bvar 3)) .default).liftLooseBVars 1 2
#expect d9 := (lctx2.mkForall #[x, y] (.app y x)).inferImplicit 1000 false
#expect d10 := (Expr.app (.lam `a P (.bvar 0) .default) (.bvar 5)).looseBVarRange
#expect d11 := (Expr.app (.lam `a P (.bvar 0) .default) x).hasFVar
#expect d12 := (Expr.app (.lam `a P (.bvar 0) .default) (.bvar 5)).approxDepth.toNat
#expect d13 := mkRecName `Two
#expect d14 := mkLevelMax' (.param `u) .zero
#expect d15 := (Level.max (.param `u) (.succ (.param `u))).normalize
#expect d16 := (Expr.sort (.max (.param `u) .zero)).instantiateLevelParams [`u] [.succ .zero]
#expect d17 := (mkAppN (.const `f []) #[A, P, x]).getAppNumArgs
#expect d18 := (mkAppN (.const `f []) #[A, P, x]).getAppArgs.toList
#expect d19 := (Level.geq (.succ (.param `u)) (.param `u))
#expect d20 := (Expr.forallE `a P (.forallE `b (.bvar 0) (.bvar 1) .default) .default).getForallBody
#expect d21 := Name.quickLt `A.b `A.c
#expect d22 := (Expr.forallE `a P (.bvar 0) .default).instantiate #[]
#expect d23 := (Level.imax (.param `u) (.succ .zero)).normalize

#eval [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]
def allD : List Bool := [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]
def diffCode : Nat := allD.foldr (fun b acc => 2 * acc + (if b then 0 else 1)) 0
#lbs_export_kernel diffCode "out/b/diff.lbs"
