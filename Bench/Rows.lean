import Props
import Searches
open Props

/-! The benchmark's rows: the programs of the README, by group. -/

namespace Bench

structure Row where
  id : String
  group : String
  title : String
  size : Nat
  /-- The Lean term computed (a `Bool` or a `Nat`); the program's `.lbs` exports it. -/
  expr : String
  /-- The value as the net prints it: a `Bool` as 1 or 0. -/
  expected : String
  /-- Lean's compiled code, from the size (given at run time, so nothing is folded ahead). -/
  native : Option (Nat → String) := none
  /-- The proposition Lean's kernel decides (`decide +kernel`). -/
  kernelProp : Option String := none
  /-- A lean4lean check: the theorem `l4lbench run` takes, or none for a probe. -/
  l4l : Option String := none
  /-- The `.lbs` file, from the repository root. -/
  file : String

/-- Static self-calls, the net unpack, the known case, the lets that remain as functions
(bits 2048, 262144, 524288, 1048576). -/
def maskWritten : Nat := 1837056
/-- The same with the auto-par pass (bit 32768). -/
def maskAutoPar : Nat := 1869824
/-- lean4lean's programs, as written: the same mask since 19.12.2026 (README, Benchmark). -/
def maskKernel : Nat := maskWritten

def b2s (b : Bool) : String := if b then "1" else "0"

/-- A property `f n = true`, timed natively and by the kernel. -/
def prop (id group title : String) (size : Nat) (fname : String) (f : Nat → Bool)
    (kernel : Bool := true) : Row :=
  { id, group, title, size, expr := s!"{fname} {size}", expected := "1",
    native := some (fun n => b2s (f n)),
    kernelProp := if kernel then some s!"{fname} {size} = true" else none,
    file := s!"out/bench/{id}.lbs" }

def primes (id title : String) (fname : String) (f : Nat → Nat) : Row :=
  { id, group := "props", title, size := 100000, expr := s!"{fname} 100000 == 9592",
    expected := "1", native := some (fun n => b2s (f n == 9592)),
    kernelProp := some s!"({fname} 100000 == 9592) = true", file := s!"out/bench/{id}.lbs" }

def search (id title : String) (size : Nat) (fname : String) (f : Nat → Nat) (expected : String)
    (kernel : String) : Row :=
  { id, group := "search", title, size, expr := s!"{fname} {size}", expected,
    native := some (fun n => toString (f n)), kernelProp := some kernel,
    file := s!"out/bench/{id}.lbs" }

def kernelCheck (id title : String) (expected : String) (l4l : Option String) : Row :=
  { id, group := "kernel", title, size := 0, expr := "", expected, l4l, file := s!"out/{id}.lbs" }

def propRows : List Row := [
  prop "CollatzList" "props" "Collatz n < 20000, list" 20000 "collatzList" collatzList,
  prop "CollatzDC" "props" "Collatz n < 20000, halves" 20000 "collatzDC" collatzDC,
  prop "RamseyList" "props" "Ramsey R(3,3) ≤ 6, list" 32768 "ramseyList" ramseyList,
  prop "RamseyDC" "props" "Ramsey R(3,3) ≤ 6, halves" 32768 "ramseyDC" ramseyDC,
  primes "PrimesList" "primes below 10⁵ = 9592, list" "primesList" primesList,
  primes "PrimesDC" "primes below 10⁵ = 9592, halves" "primesDC" primesDC,
  prop "Sort" "props" "merge sort = insertion sort" 3000 "sortsAgree" sortsAgree,
  prop "GcdList" "props" "gcd·lcm = a·b, a, b < 300, list" 300 "gcdList" gcdList,
  prop "GcdDC" "props" "gcd·lcm = a·b, a, b < 300, halves" 300 "gcdDC" gcdDC,
  prop "GcdRows1000" "props" "gcd·lcm = a·b, a, b < 1000, row leaves" 1000 "gcdRows" gcdRows
    (kernel := false) ]

def scaleRows : List Row :=
  [250, 500, 1000, 2000, 4000].map (fun n =>
    prop s!"CollatzList{n}" "scale" s!"Collatz n < {n}, list" n "collatzList" collatzList) ++
  [256, 1024, 4096, 16384].map (fun m =>
    prop s!"RamseyList{m}" "scale" s!"Ramsey, the first {m} colourings, list" m "ramseyList" ramseyList)

def searchRows : List Row := [
  search "RamseyLower" "R(3,3) > 5: a colouring of K5" 1024 "ramseyLowerSearch" ramseyLowerSearch
    "803" "∃ c, c < 1024 ∧ noMonoK5 c = true",
  search "Composite" "999985999949 is composite: a divisor" 1000000 "compositeSearch" compositeSearch
    "999983" "∃ d, d < 1000000 ∧ (1 < d ∧ 999985999949 % d = 0)",
  search "TwoSquares" "1000000009 is a sum of two squares" 31623 "twoSquaresSearch" twoSquaresSearch
    "31400" "∃ a, a < 31623 ∧ restIsSquare 1000000009 a = true" ]

def kernelRows : List Row := [
  kernelCheck "L4LProbe" "probe: axiom, definition, theorem" "1" none,
  kernelCheck "L4LProbeBad" "probe: ill-typed theorem" "0" none,
  kernelCheck "L4LProbeDelta" "probe: theorem needing unfolding" "1" none,
  kernelCheck "L4LAddZero" "Nat.add_zero" "1" (some "Nat.add_zero"),
  kernelCheck "L4LZeroAdd" "Nat.zero_add" "1" (some "Nat.zero_add"),
  kernelCheck "L4LAddComm" "Nat.add_comm" "1" (some "Nat.add_comm"),
  kernelCheck "L4LLengthAppend" "List.length_append" "1" (some "List.length_append"),
  kernelCheck "L4LAppendAssoc" "List.append_assoc" "1" (some "List.append_assoc"),
  kernelCheck "L4LZeroAddByRfl" "Nat.zero_add with rfl as proof (must fail)" "0" (some "zero_add_rfl"),
  kernelCheck "L4LParAddZero" "Nat.add_zero, each declaration for itself" "1" (some "Nat.add_zero"),
  kernelCheck "L4LParZeroAdd" "Nat.zero_add, each declaration for itself" "1" (some "Nat.zero_add"),
  kernelCheck "L4LParAddComm" "Nat.add_comm, each declaration for itself" "1" (some "Nat.add_comm"),
  kernelCheck "L4LParLengthAppend" "List.length_append, each declaration for itself" "1"
    (some "List.length_append"),
  kernelCheck "L4LParAppendAssoc" "List.append_assoc, each declaration for itself" "1"
    (some "List.append_assoc"),
  kernelCheck "L4LParZeroAddByRfl" "Nat.zero_add with rfl as proof, each for itself (must fail)" "0"
    (some "zero_add_rfl") ]

def allRows : List Row := propRows ++ scaleRows ++ searchRows ++ kernelRows

structure Group where
  id : String
  title : String
  /-- The system every other is compared with in the group's overall-speed chart. -/
  baseline : String
  caption : String

def groups : List Group := [
  { id := "props", title := "Properties decided by computation", baseline := "lean-compiled",
    caption := "Nine properties of Props.lean, each as List.all over a range (list) and split in halves by allRange/countRange (halves), and the gcd check with whole rows as leaves. Each is what decide or native_decide evaluates for the statement P = true." },
  { id := "scale", title := "Against Lean's kernel, at sizes it can finish", baseline := "lean-compiled",
    caption := "The list forms of Collatz (bound n) and Ramsey (the first m colourings) at growing sizes." },
  { id := "search", title := "Searches (the tactic massimult_use)", baseline := "lean-compiled",
    caption := "The searches of examples/TacticB.lean (Searches.lean): the largest witness in a range, by halves combined with max, leaves of 256 numbers scanned in sequence. The kernel column decides the bounded ∃ alone (decide +kernel), searching as it checks." },
  { id := "kernel", title := "A kernel written in Lean (lean4lean), run on the net", baseline := "lean-cpp-kernel",
    caption := "lean4lean (the Lean 4 kernel written in Lean) checks a theorem with every declaration it depends on from an empty environment: 861 functions translated whole. The probes are hand-written declarations; a row that must fail has the value 0. Massimult runs them as written only. As lean4lean is written, checking is one sequential fold. The rows \"each declaration for itself\" (examples/L4LReal.lean) add the declarations without their checks first, then check each one in its own environment, by halves: no check waits for another." } ]

def findRow (id : String) : Option Row := allRows.find? (·.id == id)

end Bench
