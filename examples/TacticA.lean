import MassimultTactic
import Props
open Props

-- A: Massimult evaluates `decide p`; the result is trusted as an axiom of its own.

theorem collatz_20000 : collatzList 20000 = true := by massimult_decide
theorem ramsey_K6 : ramseyList (2 ^ 15) = true := by massimult_decide
theorem gcd_lcm_300 : gcdList 300 = true := by massimult_decide

-- A statement as written, with Lean's own Decidable instances for bounded ∀.
theorem squares_mod4 : ∀ n < 3000, n * n % 4 ≤ 1 := by massimult_decide

#print axioms collatz_20000
#print axioms squares_mod4

-- A false claim is refused.
example : collatzList 20000 = false := by
  fail_if_success massimult_decide
  sorry

-- An overflow stops the run instead of answering. Doubling 1 sixty-four times wraps to
-- 0 in 64 bits, which would make this false claim "true"; the checked mode refuses.
example : (List.range 64).foldl (fun a _ => a * 2) 1 = 0 := by
  fail_if_success massimult_decide
  sorry
