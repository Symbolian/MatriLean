import Lean4Lean.Environment
import L4LShims
open Lean Lean4Lean

/-! Small pieces of the kernel's runtime, each a closed `Bool`, for testing the
translation (`#eval` each is `true`). -/

def u1 : Bool := `A == `A && !(`A == `B)
def u2 : Bool := (`Foo.bar).hash == (Name.mkStr (Name.mkStr .anonymous "Foo") "bar").hash
def u3 : Bool := "abc".hash != "abd".hash
def u4 : Bool :=
  let e : Expr := .app (.const `f []) (.bvar 0)
  e.instantiate1 (.const `a []) == .app (.const `f []) (.const `a [])
def u5 : Bool :=
  let m : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert `A 1 |>.insert `B 2
  m[`A]? == some 1 && m[`B]? == some 2 && m[`C]? == none
def u6 : Bool :=
  let m : ExprMap Nat := ({} : ExprMap Nat).insert (.const `A []) 1
  m[Expr.const `A []]? == some 1
def u7 : Bool :=
  match Lean4Lean.addDecl (Kernel.Environment.empty `Probe)
      (.axiomDecl { name := `A, levelParams := [], type := .sort .zero, isUnsafe := false }) with
  | .ok _ => true
  | .error _ => false

#eval [u1, u2, u3, u4, u5, u6, u7]
#lbs_export_kernel u1 "out/t/u1.lbs"
#lbs_export_kernel u2 "out/t/u2.lbs"
#lbs_export_kernel u3 "out/t/u3.lbs"
#lbs_export_kernel u4 "out/t/u4.lbs"
#lbs_export_kernel u5 "out/t/u5.lbs"
#lbs_export_kernel u6 "out/t/u6.lbs"
#lbs_export_kernel u7 "out/t/u7.lbs"
