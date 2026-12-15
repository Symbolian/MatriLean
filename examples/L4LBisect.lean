import Lean4Lean.Environment
import L4LShims
open Lean Elab Command Lean4Lean
deriving instance ToExpr for ReducibilityHints
deriving instance ToExpr for DefinitionSafety
deriving instance ToExpr for ConstantVal
deriving instance ToExpr for AxiomVal
deriving instance ToExpr for DefinitionVal
deriving instance ToExpr for TheoremVal
deriving instance ToExpr for OpaqueVal
deriving instance ToExpr for Constructor
deriving instance ToExpr for InductiveType
deriving instance ToExpr for Declaration

structure ClosureSt where
  done : NameSet := {}
  out : Array Declaration := #[]
  quot : Bool := false

partial def visit (n : Name) : StateT ClosureSt CoreM Unit := do
  if (← get).done.contains n then return
  modify fun s => { s with done := s.done.insert n }
  let ci ← getConstInfo n
  let deps (e : Expr) := e.getUsedConstants
  match ci with
  | .ctorInfo v => visit v.induct
  | .recInfo v => visit v.all.head!
  | .quotInfo _ =>
    unless (← get).quot do
      visit ``Eq
      modify fun s => { s with quot := true, out := s.out.push .quotDecl }
  | .inductInfo v =>
    let mut types := #[]
    for t in v.all do
      modify fun s => { s with done := s.done.insert t }
      let tv ← getConstInfoInduct t
      for c in tv.ctors do modify fun s => { s with done := s.done.insert c }
    for t in v.all do
      let tv ← getConstInfoInduct t
      for d in deps tv.type do visit d
      let mut ctors := []
      for c in tv.ctors do
        let cv ← getConstInfoCtor c
        for d in deps cv.type do
          unless v.all.contains d do visit d
        ctors := ctors ++ [({ name := c, type := cv.type } : Constructor)]
      types := types.push { name := t, type := tv.type, ctors }
    let decl := Declaration.inductDecl v.levelParams v.numParams types.toList v.isUnsafe
    modify fun s => { s with out := s.out.push decl }
  | .axiomInfo v =>
    for d in deps v.type do visit d
    modify fun s => { s with out := s.out.push (.axiomDecl v) }
  | .defnInfo v =>
    for d in deps v.type ++ deps v.value do visit d
    modify fun s => { s with out := s.out.push (.defnDecl v) }
  | .thmInfo v =>
    for d in deps v.type ++ deps v.value do visit d
    modify fun s => { s with out := s.out.push (.thmDecl v) }
  | .opaqueInfo v =>
    for d in deps v.type ++ deps v.value do visit d
    modify fun s => { s with out := s.out.push (.opaqueDecl v) }

elab "#l4l_closure " id:ident " as " out:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (_, st) ← liftCoreM <| (visit n).run {}
  let decls := st.out.toList
  let d := out.getId
  let ty := toTypeExpr (List Declaration)
  let v := mkDefinitionValEx d [] ty (toExpr decls) .opaque .safe [d]
  liftCoreM <| addAndCompile (.defnDecl v)
  logInfo m!"{d}: {decls.length} declarations"

def checkAll (ds : List Declaration) : Bool :=
  match ds.foldlM (fun env d => Lean4Lean.addDecl env d) (Kernel.Environment.empty `Real) with
  | .ok _ => true
  | .error _ => false

inductive Two | a | b
#l4l_closure Two as dTwo
#l4l_closure Bool as dBool
#l4l_closure PUnit as dPUnit
#l4l_closure Nat as dNat
#l4l_closure Eq as dEq
#l4l_closure List as dList
def iTwo : Bool := checkAll dTwo
def iBool : Bool := checkAll dBool
def iPUnit : Bool := checkAll dPUnit
def iNat : Bool := checkAll dNat
def iEq : Bool := checkAll dEq
def iList : Bool := checkAll dList
#eval (iTwo, iBool, iPUnit, iNat, iEq, iList)
#lbs_export_kernel iTwo "out/b/iTwo.lbs"
#lbs_export_kernel iBool "out/b/iBool.lbs"
#lbs_export_kernel iPUnit "out/b/iPUnit.lbs"
#lbs_export_kernel iNat "out/b/iNat.lbs"
#lbs_export_kernel iEq "out/b/iEq.lbs"
#lbs_export_kernel iList "out/b/iList.lbs"
