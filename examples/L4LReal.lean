import Lean4Lean.Environment
import L4LShims
open Lean Elab Command Lean4Lean

/-! Real declarations from Lean's library, re-checked by lean4lean from an empty
environment: `#l4l_closure c as ds` defines `ds : List Declaration`, every declaration
that `c` depends on, dependencies first, as the kernel received them. -/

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

#l4l_closure Nat.add_zero as addZeroDecls
#l4l_closure Nat.zero_add as zeroAddDecls
#l4l_closure Nat.add_comm as addCommDecls
#l4l_closure List.length_append as lengthAppendDecls
#l4l_closure List.append_assoc as appendAssocDecls

/-- `Nat.zero_add` with `Nat.add_zero`'s proof (`fun n => rfl`): `0 + n` is not `n` by
computation, so the checker must reject it. -/
def zeroAddByRflDecls : List Declaration :=
  let pf := match addZeroDecls.getLast? with
    | some (.thmDecl v) => v.value
    | _ => .bvar 0
  zeroAddDecls.map fun
    | .thmDecl v => .thmDecl (if v.name == `Nat.zero_add then { v with value := pf } else v)
    | d => d

def realAddZero : Bool := checkAll addZeroDecls
def realZeroAdd : Bool := checkAll zeroAddDecls
def realAddComm : Bool := checkAll addCommDecls
def realLengthAppend : Bool := checkAll lengthAppendDecls
def realAppendAssoc : Bool := checkAll appendAssocDecls
def realZeroAddByRfl : Bool := checkAll zeroAddByRflDecls

#eval (realAddZero, realZeroAdd, realAddComm, realLengthAppend, realAppendAssoc, realZeroAddByRfl)
#lbs_export_kernel realAddZero "out/L4LAddZero.lbs"
#lbs_export_kernel realZeroAdd "out/L4LZeroAdd.lbs"
#lbs_export_kernel realAddComm "out/L4LAddComm.lbs"
#lbs_export_kernel realLengthAppend "out/L4LLengthAppend.lbs"
#lbs_export_kernel realAppendAssoc "out/L4LAppendAssoc.lbs"
#lbs_export_kernel realZeroAddByRfl "out/L4LZeroAddByRfl.lbs"

/-! The declarations checked each for itself. One pass adds them without their checks and
keeps the environment each one meets; the checks then run by halves, no one waiting for
another. An inductive type and the quotient are checked in the first pass: their check is
their construction. The answer is `checkAll`'s. -/

/-- Each declaration with the environment before it; none where one cannot be added. -/
def withEnvs : Kernel.Environment → List Declaration →
    Option (List (Kernel.Environment × Declaration))
  | _, [] => some []
  | env, d :: ds =>
    let whole := match d with
      | .inductDecl .. | .quotDecl => true
      | _ => false
    match Lean4Lean.addDecl env d (check := whole) with
    | .ok env' => (withEnvs env' ds).map ((env, d) :: ·)
    | .error _ => none

/-- The check of one declaration in its environment. -/
def checkOne (env : Kernel.Environment) (d : Declaration) : Bool :=
  match d with
  | .inductDecl .. | .quotDecl => true
  | _ =>
    match Lean4Lean.addDecl env d with
    | .ok _ => true
    | .error _ => false

/-- The checks of `a[lo..hi)`, by halves. -/
def checkRange (a : Array (Kernel.Environment × Declaration)) (lo hi : Nat) : Bool :=
  if h : hi ≤ lo + 1 then
    (if lo < hi then (match a[lo]? with | some (env, d) => checkOne env d | none => true) else true)
  else
    let mid := (lo + hi) / 2
    have : mid - lo < hi - lo := by omega
    have : hi - mid < hi - lo := by omega
    checkRange a lo mid && checkRange a mid hi
termination_by hi - lo

def checkAllPar (ds : List Declaration) : Bool :=
  match withEnvs (Kernel.Environment.empty `Real) ds with
  | some ps => let a := ps.toArray; checkRange a 0 a.size
  | none => false

def parAddZero : Bool := checkAllPar addZeroDecls
def parZeroAdd : Bool := checkAllPar zeroAddDecls
def parAddComm : Bool := checkAllPar addCommDecls
def parLengthAppend : Bool := checkAllPar lengthAppendDecls
def parAppendAssoc : Bool := checkAllPar appendAssocDecls
def parZeroAddByRfl : Bool := checkAllPar zeroAddByRflDecls

#eval (parAddZero, parZeroAdd, parAddComm, parLengthAppend, parAppendAssoc, parZeroAddByRfl)
#lbs_export_kernel parAddZero "out/L4LParAddZero.lbs"
#lbs_export_kernel parZeroAdd "out/L4LParZeroAdd.lbs"
#lbs_export_kernel parAddComm "out/L4LParAddComm.lbs"
#lbs_export_kernel parLengthAppend "out/L4LParLengthAppend.lbs"
#lbs_export_kernel parAppendAssoc "out/L4LParAppendAssoc.lbs"
#lbs_export_kernel parZeroAddByRfl "out/L4LParZeroAddByRfl.lbs"
