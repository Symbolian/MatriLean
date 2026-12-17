import MassimultTactic
import Searches

/-
B: Massimult searches, Lean's kernel checks. `massimult_use e` evaluates the search
`e : Nat` on the net and offers its result as the witness of `∃ n, q n`; `decide` then
checks `q n` in the kernel. No axiom: `#print axioms` shows none beyond Lean's own.

The searches (`Searches.lean`) return the largest witness in a range (0 if there is none), by halves combined
with `max`, which demands both halves and so runs them in parallel; below 256 numbers a
range is scanned in sequence, to keep the leaves coarse.
-/

/-! ### R(3,3) > 5: a red/blue colouring of K5's 10 edges with no one-coloured triangle -/

theorem ramsey_lower : ∃ c, c < 2 ^ 10 ∧ noMonoK5 c = true := by
  massimult_use searchMax (fun c => if noMonoK5 c then c else 0) 0 (2 ^ 10)
  decide

/-! ### 999985999949 is composite: a divisor between 1 and itself -/

theorem composite : ∃ d, 1 < d ∧ d < 999985999949 ∧ 999985999949 % d = 0 := by
  massimult_use searchMax (fun d => if 999985999949 % d == 0 then d else 0) 2 1000000
  decide

/-! ### The prime 1000000009 (≡ 1 mod 4) is a sum of two squares -/

theorem two_squares : ∃ a, restIsSquare 1000000009 a = true := by
  massimult_use searchMax (fun a => if restIsSquare 1000000009 a then a else 0) 1 31623
  decide

#print axioms ramsey_lower
#print axioms composite
#print axioms two_squares
