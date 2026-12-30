/-
Two tactics that use Massimult's engine Matrima from inside Lean.

* `massimult_decide` (A): closes a closed decidable goal `p` by evaluating `decide p` on
  Massimult. Like `native_decide`, the kernel does not re-run the computation: the
  answer is recorded as a fresh axiom `…._massimult_N.certified : decide p = true`, so
  `#print axioms` names every theorem that rests on Massimult's word.

* `massimult_use e` (B): for a goal `∃ n : Nat, q n`, evaluates the search `e : Nat` on
  Massimult and offers the number it finds as the witness. Lean then checks `q n` itself
  (by `decide` in the kernel, or whatever tactic follows): nothing new is trusted. A wrong
  or missing witness only makes the tactic fail.

Both translate with `LeanLB` in its checked mode (a `Nat` overflow of 64 bits stops the
run) and run `LambdaMachine` from the Massimult checkout: `$MASSIMULT_ROOT`, by default
the parent of the working directory (the repository inside a Massimult checkout). The
engine is an endpoint, found as the client finds it (`$MATRIMA_ENDPOINT`, `$MATRIMA_HOME`,
`matrima-job` on the search path). `$MASSIMULT_THREADS` sets the workers (default 8). The
endpoint's profile is `lean-par`: it parallelises the program.
-/
import LeanLB

open Lean Meta Elab Tactic

namespace Massimult

def strip (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

structure Result where
  value : Int
  ms : String
  rewrites : String

/-- Run the program that evaluates the compiled constant `aux` on engine Matrima. -/
def runOnNet (aux : Name) : MetaM Result := do
  let (src, missing, _) ← LeanLB.program aux (checked := true)
  unless missing.isEmpty do
    throwError "massimult: no translation for {missing.toList}"
  let root := (← IO.getEnv "MASSIMULT_ROOT").getD ((← IO.currentDir) / ".." |>.toString)
  let threads := (← IO.getEnv "MASSIMULT_THREADS").getD "8"
  let dir ← IO.FS.createTempDir
  let file := dir / "Goal.lbs"
  IO.FS.writeFile file src
  let child ← IO.Process.spawn {
    cmd := root ++ "/build/exec/LambdaMachine"
    args := #["-l", root ++ "/", "-n", "Matrima", "--threads", threads,
              "--profile", "lean-par", file.toString]
    cwd := dir.toString
    stdin := .piped, stdout := .piped, stderr := .null }
  let (stdin, child) ← child.takeStdin
  stdin.putStr ":e\n"
  stdin.flush
  let out ← child.stdout.readToEnd
  let _ ← child.wait
  IO.FS.removeDirAll dir
  let lines := (out.splitOn "\n").map strip
  let field (key : String) : String :=
    match lines.find? (·.startsWith key) with
    | some l => ((l.splitOn ":").drop 1 |> String.intercalate ":") |> strip
    | none => "?"
  match lines.findSome? (·.toInt?) with
  | some v => return { value := v, ms := field "Execution time", rewrites := field "Rewrites" }
  | none =>
    let err := (lines.find? fun l => (l.splitOn "Error").length > 1).getD "no value printed"
    throwError "massimult: the run failed: {err}"

/-- A compiled auxiliary definition `name : type := value`. -/
def mkCompiledAux (type value : Expr) : TacticM Name := do
  let name ← Term.mkAuxName `_massimult
  addAndCompile (.defnDecl {
    name, levelParams := [], type, value, hints := .opaque, safety := .safe })
  return name

elab "massimult_decide" : tactic => withMainContext do
  let g ← getMainGoal
  let p ← instantiateMVars (← g.getType)
  if p.hasFVar || p.hasMVar then
    throwError "massimult_decide: the goal must be closed (no local hypotheses or metavariables)"
  let d ← mkDecide p
  let aux ← mkCompiledAux (mkConst ``Bool) d
  let r ← runOnNet aux
  unless r.value == 1 do
    throwError "massimult_decide: Massimult evaluated the proposition to false"
  -- The computed fact, as an axiom of its own: decide p = true.
  let ax := aux ++ `certified
  addDecl (.axiomDecl {
    name := ax, levelParams := [], type := ← mkEq d (mkConst ``Bool.true), isUnsafe := false })
  g.assign (mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (mkConst ax))
  replaceMainGoal []
  logInfo m!"massimult_decide: true in {r.ms} ({r.rewrites} rewrites); trusted as axiom {ax}"

elab "massimult_use " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``Exists 2 do
    throwError "massimult_use: the goal must be ∃ n : Nat, …"
  let v ← Term.elabTermEnsuringType e (mkConst ``Nat)
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasFVar || v.hasMVar then
    throwError "massimult_use: the search must be a closed term"
  let aux ← mkCompiledAux (mkConst ``Nat) v
  let r ← runOnNet aux
  if r.value < 0 then throwError "massimult_use: negative result {r.value}"
  let w := mkNatLit r.value.toNat
  -- Offer the witness; what remains, `q w`, is a new goal for Lean to check.
  let α := ty.getArg! 0
  let q := ty.getArg! 1
  let h ← mkFreshExprSyntheticOpaqueMVar (mkApp q w).headBeta
  g.assign (mkApp4 (mkConst ``Exists.intro [levelOne]) α q w h)
  replaceMainGoal [h.mvarId!]
  logInfo m!"massimult_use: witness {r.value}, found in {r.ms} ({r.rewrites} rewrites)"

end Massimult
