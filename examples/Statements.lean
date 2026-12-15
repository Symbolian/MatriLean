/-
The statements benchmarked in README.md, in one file with no imports.
Each is a closed `Bool` claimed equal to `true`. Proved here by `native_decide` so the
file checks in seconds. The other proofs measured:
  `by decide +kernel`   Lean's kernel reduces the claim (kernel.sh, scale.sh)
  `by massimult_decide` Massimult evaluates it (import MassimultTactic; examples/TacticA.lean)
-/

/-! ## Helpers: a range checked or counted by halves (the "DC" forms) -/

def allRange (p : Nat → Bool) (lo hi : Nat) : Bool :=
  if h : hi ≤ lo + 1 then (if lo < hi then p lo else true)
  else
    let mid := (lo + hi) / 2
    have : mid - lo < hi - lo := by omega
    have : hi - mid < hi - lo := by omega
    allRange p lo mid && allRange p mid hi
termination_by hi - lo

def countRange (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : hi ≤ lo + 1 then (if lo < hi && p lo then 1 else 0)
  else
    let mid := (lo + hi) / 2
    have : mid - lo < hi - lo := by omega
    have : hi - mid < hi - lo := by omega
    countRange p lo mid + countRange p mid hi
termination_by hi - lo

/-! ## 1. Collatz: every n < N reaches 1 within 500 steps -/

def reaches1 : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, n => n == 1 || reaches1 fuel (if n % 2 == 0 then n / 2 else 3 * n + 1)

def collatzOK (n : Nat) : Bool := n == 0 || reaches1 500 n

def collatzList (N : Nat) : Bool := (List.range N).all collatzOK
def collatzDC (N : Nat) : Bool := allRange collatzOK 0 N

theorem collatz_list : collatzList 20000 = true := by native_decide
theorem collatz_dc : collatzDC 20000 = true := by native_decide

/-! ## 2. Ramsey R(3,3) ≤ 6: every red/blue colouring of K6's 15 edges has a
one-coloured triangle -/

def edge (i j : Nat) : Nat := i * (11 - i) / 2 + (j - i - 1)

def triangles : List (Nat × Nat × Nat) :=
  (List.range 6).flatMap fun i => (List.range 6).flatMap fun j => (List.range 6).filterMap fun k =>
    if i < j && j < k then some (i, j, k) else none

def colour (c e : Nat) : Bool := (c >>> e) % 2 == 1

def monoTriangle (c : Nat) : Bool :=
  triangles.any fun (i, j, k) =>
    let a := colour c (edge i j); let b := colour c (edge i k); let d := colour c (edge j k)
    a == b && b == d

def ramseyList (m : Nat) : Bool := (List.range m).all monoTriangle
def ramseyDC (m : Nat) : Bool := allRange monoTriangle 0 m

theorem ramsey_list : ramseyList (2 ^ 15) = true := by native_decide
theorem ramsey_dc : ramseyDC (2 ^ 15) = true := by native_decide

/-! ## 3. Primes: 9592 primes below 100000, by trial division -/

def noDivisor (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d => d * d > n || (n % d != 0 && noDivisor n fuel (d + 1))

def isPrime (n : Nat) : Bool := n ≥ 2 && noDivisor n n 2

def primesList (N : Nat) : Nat := ((List.range N).filter isPrime).length
def primesDC (N : Nat) : Nat := countRange isPrime 0 N

theorem primes_list : (primesList 100000 == 9592) = true := by native_decide
theorem primes_dc : (primesDC 100000 == 9592) = true := by native_decide

/-! ## 4. Sorting: merge sort and insertion sort agree on 3000 pseudo-random numbers -/

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def randList : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => (s / 65536 % 10000) :: randList n (lcg s)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (insertionSort xs)

def sortsAgree (n : Nat) : Bool :=
  let l := randList n 42
  l.mergeSort (· ≤ ·) == insertionSort l

theorem sorts_agree : sortsAgree 3000 = true := by native_decide

/-! ## 5. gcd · lcm = a · b for all a, b < N -/

def gcdLcmOK (a b : Nat) : Bool := Nat.gcd a b * Nat.lcm a b == a * b

def gcdList (N : Nat) : Bool := (List.range N).all fun a => (List.range N).all fun b => gcdLcmOK a b
def gcdDC (N : Nat) : Bool := allRange (fun a => allRange (gcdLcmOK a) 0 N) 0 N

theorem gcd_list : gcdList 300 = true := by native_decide
theorem gcd_dc : gcdDC 300 = true := by native_decide
-- rows in parallel by halves, each row a sequential List.all (coarse leaves)
theorem gcd_rows : allRange (fun a => (List.range 1000).all (gcdLcmOK a)) 0 1000 = true := by
  native_decide
