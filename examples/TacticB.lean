import MassimultTactic

/-
B: Massimult searches, Lean's kernel checks. `massimult_use e` evaluates the search
`e : Nat` on the net and offers its result as the witness of `∃ n, q n`; `decide` then
checks `q n` in the kernel. No axiom: `#print axioms` shows none beyond Lean's own.

A search returns the largest witness in a range (0 if there is none), by halves combined
with `max`, which demands both halves and so runs them in parallel; below 256 numbers a
range is scanned in sequence, to keep the leaves coarse.
-/

def scanMax (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, i, acc => scanMax f k (i + 1) (max acc (f i))

def searchMax (f : Nat → Nat) (lo hi : Nat) : Nat :=
  if h : hi ≤ lo + 256 then scanMax f (hi - lo) lo 0
  else
    let mid := (lo + hi) / 2
    have : mid - lo < hi - lo := by omega
    have : hi - mid < hi - lo := by omega
    max (searchMax f lo mid) (searchMax f mid hi)
termination_by hi - lo

/-! ### R(3,3) > 5: a red/blue colouring of K5's 10 edges with no one-coloured triangle -/

def edge5 (i j : Nat) : Nat := i * (9 - i) / 2 + (j - i - 1)

def triangles5 : List (Nat × Nat × Nat) :=
  (List.range 5).flatMap fun i => (List.range 5).flatMap fun j => (List.range 5).filterMap fun k =>
    if i < j && j < k then some (i, j, k) else none

def noMonoK5 (c : Nat) : Bool :=
  triangles5.all fun (i, j, k) =>
    let a := (c >>> edge5 i j) % 2; let b := (c >>> edge5 i k) % 2; let d := (c >>> edge5 j k) % 2
    !(a == b && b == d)

theorem ramsey_lower : ∃ c, c < 2 ^ 10 ∧ noMonoK5 c = true := by
  massimult_use searchMax (fun c => if noMonoK5 c then c else 0) 0 (2 ^ 10)
  decide

/-! ### 999985999949 is composite: a divisor between 1 and itself -/

theorem composite : ∃ d, 1 < d ∧ d < 999985999949 ∧ 999985999949 % d = 0 := by
  massimult_use searchMax (fun d => if 999985999949 % d == 0 then d else 0) 2 1000000
  decide

/-! ### The prime 1000000009 (≡ 1 mod 4) is a sum of two squares -/

def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, n, x => let y := (x + n / x) / 2; if y < x then isqrtAux f n y else x

def isqrt (n : Nat) : Nat := if n == 0 then 0 else isqrtAux 64 n n

def restIsSquare (p a : Nat) : Bool :=
  a * a ≤ p && isqrt (p - a * a) * isqrt (p - a * a) == p - a * a

theorem two_squares : ∃ a, restIsSquare 1000000009 a = true := by
  massimult_use searchMax (fun a => if restIsSquare 1000000009 a then a else 0) 1 31623
  decide

#print axioms ramsey_lower
#print axioms composite
#print axioms two_squares
