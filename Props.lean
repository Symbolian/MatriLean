/-
Properties decided by computation, written as ordinary Lean: each `…P : Bool` is what
`decide` or `native_decide` would evaluate for `…P = true`. Every number stays below
2^63, since the prototype's `Nat` is a machine integer.

Two ways to quantify over a range:
  * `List.all` over `List.range n`: how Lean code is usually written; sequential.
  * `allRange lo hi p`: the same, split in halves -- divide and conquer, which leaves
    independent halves for a parallel evaluator, with nothing Massimult-specific.
-/
namespace Props

/-- `p i` for every `i` in `[lo, hi)`, by halves. -/
def allRange (p : Nat → Bool) (lo hi : Nat) : Bool :=
  if h : hi ≤ lo + 1 then (if lo < hi then p lo else true)
  else
    let mid := (lo + hi) / 2
    have : mid - lo < hi - lo := by omega
    have : hi - mid < hi - lo := by omega
    allRange p lo mid && allRange p mid hi
termination_by hi - lo

/-- The number of `i` in `[lo, hi)` with `p i`, by halves. -/
def countRange (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : hi ≤ lo + 1 then (if lo < hi && p lo then 1 else 0)
  else
    let mid := (lo + hi) / 2
    have : mid - lo < hi - lo := by omega
    have : hi - mid < hi - lo := by omega
    countRange p lo mid + countRange p mid hi
termination_by hi - lo

/-! ### 1. Collatz: every `n < N` reaches 1 within 500 steps -/

def reaches1 : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, n => n == 1 || reaches1 fuel (if n % 2 == 0 then n / 2 else 3 * n + 1)

def collatzOK (n : Nat) : Bool := n == 0 || reaches1 500 n

def collatzList (N : Nat) : Bool := (List.range N).all collatzOK
def collatzDC (N : Nat) : Bool := allRange collatzOK 0 N

/-! ### 2. Ramsey R(3,3) ≤ 6: every red/blue colouring of the 15 edges of K6 has a
one-coloured triangle (2^15 colourings, 20 triangles each) -/

/-- The index of edge `{i, j}`, `i < j < 6`, among the 15 edges of K6. -/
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

/-! ### 3. Primes: there are 9592 primes below 100000 (trial division) -/

def noDivisor (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d => d * d > n || (n % d != 0 && noDivisor n fuel (d + 1))

def isPrime (n : Nat) : Bool := n ≥ 2 && noDivisor n n 2

def primesList (N : Nat) : Nat := ((List.range N).filter isPrime).length
def primesDC (N : Nat) : Nat := countRange isPrime 0 N

/-! ### 4. Sorting: merge sort and insertion sort agree on 3000 pseudo-random numbers -/

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def randList : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => (s / 65536 % 10000) :: randList n (lcg s)

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def insertionSort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (insertionSort xs)

def sortsAgree (n : Nat) : Bool :=
  let l := randList n 42
  l.mergeSort (· ≤ ·) == insertionSort l

/-! ### 5. gcd · lcm = a · b for all a, b < 300 -/

def gcdLcmOK (a b : Nat) : Bool := Nat.gcd a b * Nat.lcm a b == a * b

def gcdList (N : Nat) : Bool := (List.range N).all fun a => (List.range N).all fun b => gcdLcmOK a b
def gcdDC (N : Nat) : Bool := allRange (fun a => allRange (gcdLcmOK a) 0 N) 0 N

/-! ### The instances measured -/

def collatzListP : Bool := collatzList 20000
def collatzDCP : Bool := collatzDC 20000
def ramseyListP : Bool := ramseyList (2 ^ 15)
def ramseyDCP : Bool := ramseyDC (2 ^ 15)
def primesListP : Bool := primesList 100000 == 9592
def primesDCP : Bool := primesDC 100000 == 9592
def sortP : Bool := sortsAgree 3000
def gcdListP : Bool := gcdList 300
def gcdDCP : Bool := gcdDC 300

end Props

namespace Props
/-- `gcdDC` without the inner closure: the row is its own recursive function. -/
def rowOK (a lo hi : Nat) : Bool :=
  if h : hi ≤ lo + 1 then (if lo < hi then gcdLcmOK a lo else true)
  else
    let mid := (lo + hi) / 2
    have : mid - lo < hi - lo := by omega
    have : hi - mid < hi - lo := by omega
    rowOK a lo mid && rowOK a mid hi
termination_by hi - lo

def gridOK (N lo hi : Nat) : Bool :=
  if h : hi ≤ lo + 1 then (if lo < hi then rowOK lo 0 N else true)
  else
    let mid := (lo + hi) / 2
    have : mid - lo < hi - lo := by omega
    have : hi - mid < hi - lo := by omega
    gridOK N lo mid && gridOK N mid hi
termination_by hi - lo

def gcdDC2P : Bool := gridOK 300 0 300
end Props

namespace Props
/-- Coarse leaves: rows in parallel by halves, each row checked in sequence. -/
def gcdRowsP : Bool := allRange (fun a => (List.range 300).all (gcdLcmOK a)) 0 300
end Props

namespace Props
def gcdRows1000P : Bool := allRange (fun a => (List.range 1000).all (gcdLcmOK a)) 0 1000
def gcdDC1000P : Bool := gcdDC 1000
end Props

namespace Props
/-- Rows in parallel by halves, each row checked in sequence, for any bound. -/
def gcdRows (N : Nat) : Bool := allRange (fun a => (List.range N).all (gcdLcmOK a)) 0 N
end Props
