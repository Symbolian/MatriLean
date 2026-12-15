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
#l4l_closure PUnit as dPUnit

open AddInductive in
def stage (ds : List Declaration) (k : Nat) : Bool :=
  match ds with
  | [.inductDecl lps np tys u] =>
    let env := Kernel.Environment.empty `S
    let safety := if u then DefinitionSafety.«unsafe» else .safe
    let ctx : AddInductive.Context := { env, allowPrimitive := false, lparams := lps, safety }
    let st0 : ElimNestedInductive.State := { lvls := lps.map (fun n => Level.param n), newTypes := tys.toArray }
    let nested := (ElimNestedInductive.run 1000 np tys env).run' st0
    if k == 0 then (match nested with | .ok _ => true | .error _ => false) else
    let indTypes := tys.toArray
    let act : AddInductive.M Bool :=
      checkInductiveTypes np indTypes fun stats => do
      if k == 1 then return true
      withEnv (← declareInductiveTypes stats np indTypes 0 u) do
      if k == 2 then return true
      let stats ← checkConstructors indTypes stats u
      if k == 3 then return true
      withEnv (← declareConstructors stats indTypes u) do
      if k == 4 then return true
      let elimLevel ← getElimLevel stats indTypes
      if k == 5 then return true
      let _ ← isKTarget stats indTypes
      if k == 6 then return true
      mkRecInfos stats indTypes elimLevel fun _ => return true
    match act ctx with
    | .ok b => b
    | .error _ => false
  | _ => false

def two0 := stage dTwo 0
def two1 := stage dTwo 1
def two2 := stage dTwo 2
def two3 := stage dTwo 3
def two4 := stage dTwo 4
def two5 := stage dTwo 5
def two6 := stage dTwo 6
def two7 := stage dTwo 7
def pu0 := stage dPUnit 0
def pu1 := stage dPUnit 1
def pu3 := stage dPUnit 3
def pu5 := stage dPUnit 5
def pu7 := stage dPUnit 7
#eval [two0, two1, two2, two3, two4, two5, two6, two7, pu0, pu1, pu3, pu5, pu7]
#lbs_export_kernel two0 "out/b/two0.lbs"
#lbs_export_kernel two1 "out/b/two1.lbs"
#lbs_export_kernel two2 "out/b/two2.lbs"
#lbs_export_kernel two3 "out/b/two3.lbs"
#lbs_export_kernel two4 "out/b/two4.lbs"
#lbs_export_kernel two5 "out/b/two5.lbs"
#lbs_export_kernel two6 "out/b/two6.lbs"
#lbs_export_kernel two7 "out/b/two7.lbs"
#lbs_export_kernel pu0 "out/b/pu0.lbs"
#lbs_export_kernel pu1 "out/b/pu1.lbs"
#lbs_export_kernel pu3 "out/b/pu3.lbs"
#lbs_export_kernel pu5 "out/b/pu5.lbs"
#lbs_export_kernel pu7 "out/b/pu7.lbs"
