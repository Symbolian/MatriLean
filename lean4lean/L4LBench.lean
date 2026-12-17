import Lean4Lean.Environment
open Lean Lean4Lean

/-! Native timings for the Massimult comparison (README.md): lean4lean, compiled,
and Lean's C++ kernel re-check a library theorem with every declaration it depends on, from an
empty environment. The declarations are collected at run time from the loaded library. -/

structure CSt where
  done : NameSet := {}
  out : Array Declaration := #[]
  quot : Bool := false

partial def visit (env : Environment) (n : Name) : StateM CSt Unit := do
  if (← get).done.contains n then return
  modify fun s => { s with done := s.done.insert n }
  let some ci := env.find? n | return
  let deps (e : Expr) := e.getUsedConstants
  match ci with
  | .ctorInfo v => visit env v.induct
  | .recInfo v => visit env v.all.head!
  | .quotInfo _ =>
    unless (← get).quot do
      visit env ``Eq
      modify fun s => { s with quot := true, out := s.out.push .quotDecl }
  | .inductInfo v =>
    for t in v.all do
      modify fun s => { s with done := s.done.insert t }
      if let some (.inductInfo tv) := env.find? t then
        for c in tv.ctors do modify fun s => { s with done := s.done.insert c }
    let mut types := #[]
    for t in v.all do
      let some (.inductInfo tv) := env.find? t | continue
      for d in deps tv.type do visit env d
      let mut ctors := []
      for c in tv.ctors do
        let some (.ctorInfo cv) := env.find? c | continue
        for d in deps cv.type do
          unless v.all.contains d do visit env d
        ctors := ctors ++ [({ name := c, type := cv.type } : Constructor)]
      types := types.push ({ name := t, type := tv.type, ctors } : InductiveType)
    let decl := Declaration.inductDecl v.levelParams v.numParams types.toList v.isUnsafe
    modify fun s => { s with out := s.out.push decl }
  | .axiomInfo v =>
    for d in deps v.type do visit env d
    modify fun s => { s with out := s.out.push (.axiomDecl v) }
  | .defnInfo v =>
    for d in deps v.type ++ deps v.value do visit env d
    modify fun s => { s with out := s.out.push (.defnDecl v) }
  | .thmInfo v =>
    for d in deps v.type ++ deps v.value do visit env d
    modify fun s => { s with out := s.out.push (.thmDecl v) }
  | .opaqueInfo v =>
    for d in deps v.type ++ deps v.value do visit env d
    modify fun s => { s with out := s.out.push (.opaqueDecl v) }

def closure (env : Environment) (n : Name) : List Declaration :=
  ((visit env n).run {}).2.out.toList

def checkL4L (ds : List Declaration) : Bool :=
  match ds.foldlM (fun env d => Lean4Lean.addDecl env d) (Kernel.Environment.empty `B) with
  | .ok _ => true
  | .error _ => false

def checkCpp (ds : List Declaration) : Bool :=
  match ds.foldlM (fun env d => Kernel.Environment.addDeclCore env 0 100000 d none)
      (Kernel.Environment.empty `B) with
  | .ok _ => true
  | .error _ => false

def bestOf (n : Nat) (f : Unit → Bool) : IO (Bool × Float) := do
  let mut best := 1.0e30
  let mut r := false
  for _ in [0:n] do
    let t0 ← IO.monoNanosNow
    r := f ()
    let t1 ← IO.monoNanosNow
    best := min best ((t1 - t0).toFloat / 1.0e6)
  return (r, best)

-- `Nat.zero_add` with `Nat.add_zero`'s proof (`fun n => rfl`): not definitional, so rejected.
def swapProof (pf : Expr) : Declaration → Declaration
  | .thmDecl v => .thmDecl (if v.name == ``Nat.zero_add then { v with value := pf } else v)
  | d => d

def zeroAddByRfl (env : Environment) : List Declaration :=
  let ds := closure env ``Nat.zero_add
  match env.find? ``Nat.add_zero with
  | some (.thmInfo az) => ds.map (swapProof az.value)
  | _ => ds

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  -- `l4lbench run <theorem | zero_add_rfl> <l4l | cpp>`: one check, its value and ms (leanbench)
  if let ["run", n, which] := args then
    let ds := if n == "zero_add_rfl" then zeroAddByRfl env else closure env n.toName
    let t0 ← IO.monoNanosNow
    let ok ← IO.lazyPure fun _ => if which == "cpp" then checkCpp ds else checkL4L ds
    let t1 ← IO.monoNanosNow
    IO.println s!"{if ok then 1 else 0} {(t1 - t0).toFloat / 1.0e6}"
    return
  let names := if args.isEmpty then
      [``Nat.add_zero, ``Nat.zero_add, ``Nat.add_comm, ``List.length_append, ``List.append_assoc]
    else args.map String.toName
  IO.println "| theorem | declarations | lean4lean native ms | C++ kernel ms |"
  IO.println "|---|---:|---:|---:|"
  for n in names do
    let ds := closure env n
    let (a, ta) ← bestOf 5 fun _ => checkL4L ds
    let (b, tb) ← bestOf 5 fun _ => checkCpp ds
    IO.println s!"| {n} | {ds.length} | {ta} ({a}) | {tb} ({b}) |"
  let ds := zeroAddByRfl env
  let (a, ta) ← bestOf 5 fun _ => checkL4L ds
  let (b, tb) ← bestOf 5 fun _ => checkCpp ds
  IO.println s!"| Nat.zero_add by rfl (must fail) | {ds.length} | {ta} ({a}) | {tb} ({b}) |"
