import Lean4Lean.Environment
import L4LShims
open Lean Lean4Lean

/-! C2 probe: lean4lean's `addDecl` checking three small declarations, as one closed
`Bool`, exported with LeanLB to see what the translation lacks. -/

def tA : Expr := .const `A []

def probeDecls : List Declaration := [
  -- axiom A : Prop
  .axiomDecl { name := `A, levelParams := [], type := .sort .zero, isUnsafe := false },
  -- def idA : A → A := fun x => x
  .defnDecl { name := `idA, levelParams := [], type := .forallE `x tA tA .default,
              value := .lam `x tA (.bvar 0) .default, hints := .abbrev, safety := .safe },
  -- theorem t : A → A := fun x => idA x
  .thmDecl { name := `t, levelParams := [], type := .forallE `x tA tA .default,
             value := .lam `x tA (.app (.const `idA []) (.bvar 0)) .default } ]

-- rejected: `fun x : A => A` has type `A → Prop`, not `A → A`
def badDecls : List Declaration := probeDecls.take 2 ++ [
  .thmDecl { name := `bad, levelParams := [], type := .forallE `x tA tA .default,
             value := .lam `x tA tA .default } ]

-- accepted only by unfolding: `B` is `A` by definition
def deltaDecls : List Declaration := probeDecls ++ [
  .defnDecl { name := `B, levelParams := [], type := .sort .zero, value := tA,
              hints := .regular 1, safety := .safe },
  .thmDecl { name := `t2, levelParams := [], type := .forallE `x (.const `B []) tA .default,
             value := .lam `x (.const `B []) (.app (.const `t []) (.bvar 0)) .default } ]

def checkAll (ds : List Declaration) : Bool :=
  match ds.foldlM (fun env d => Lean4Lean.addDecl env d) (Kernel.Environment.empty `Probe) with
  | .ok _ => true
  | .error _ => false

def probe : Bool := checkAll probeDecls
def probeBad : Bool := checkAll badDecls
def probeDelta : Bool := checkAll deltaDecls

#eval (probe, probeBad, probeDelta)
#lbs_export_kernel probe "out/L4LProbe.lbs"
#lbs_export_kernel probeBad "out/L4LProbeBad.lbs"
#lbs_export_kernel probeDelta "out/L4LProbeDelta.lbs"
