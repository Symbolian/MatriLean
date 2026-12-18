# LeanLB: Lean 4 to LambdaBase (prototype, 14.12.2026)

A Lean 4 backend for Massimult, built like the Idris 2 backend
(in Massimult: `docs/Idris2-to-LambdaBase.md`). It takes Lean's own compiled form of a program,
writes it as a LambdaBase (`.lbs`) program, and the net machine runs it. The question
it answers: on properties that Lean decides by computation (`decide`, `native_decide`),
how does Massimult compare with Lean's compiled code and with Lean's kernel, and how
much parallelism does it find in ordinary Lean code?

## How it works

```
Lean source
  │  lean (4.36.0), elaborated and compiled as usual
  │    LCNF, phase "mono"           erased, case-compiled, Decidable is Bool
  │    (Lean.Compiler.LCNF.getMonoDecl?, kept for every compiled definition,
  │     the library's included)
  │  #lbs_export c "File.lbs"      LeanLB.lean: everything reachable from c
  ▼
File.lbs                           LambdaBase, format 2, entry LeanLB.main
  │  LambdaMachine -n Matrima --optimize 788480 File.lbs
  ▼
the value of c (a Bool prints as 0 or 1)
```

The mono phase is the counterpart of the Idris `Cases` stage the Idris backend reads:
types and proofs are erased (`◾`), pattern matching is compiled to `cases` on one
variable, type classes are records of closures, and arithmetic is a call of a built-in
(`extern`) function. Reference counting and in-place updates come in a later phase, so
the backend never sees them.

| LCNF | LambdaBase |
|---|---|
| `let x := v; k` | `(app (lam (x) k) v)`; substituted when `x` is used once outside a lambda, or `v` is atomic |
| local `fun` and join point `jp`, `jmp` | a let-bound `lam`, an application |
| `cases x` on an inductive | `case` with one alternative per constructor in index order; a `default` fills the others; fields are `(sel i)` of the payload |
| constructor `C ◾ … a b` | `(inj C idx (tuple a b))`; parameters dropped, erased fields kept as `(tuple)` |
| `proj T i x` | a one-alternative `case` and `(sel i+1)` |
| call of a definition | `(call f)` with its arguments; erased ones are `(tuple)` |
| `extern` built-in | an operation `(op …)` or an adapter in `__LeanRT` (`LeanLB.prim`) |
| `Nat` literal, `cases` on `Nat` | a machine integer; zero/succ by `eqInt` and `subInt` |
| `Nat.sub`, `Nat.div`, `Nat.mod` | the adapters `natSub`, `natDiv`, `natMod`; the operation itself (`subInt`, `quotInt`, `remInt`) where an enclosing test gives `b ≤ a` (or `x ≠ 0` for `x - 1`), or the divisor is a positive literal |
| `Array` | Massimult's pure array, a tuple (written in place when unique, as Lean's is) |

`List.cons` and `List.nil` are written `List.Cons` and `List.Nil`, so the auto-par pass
reads Lean's lists as a list family.

**Parallel `&&` and `||`.** Lean compiles `a && b` to `cases a | false => false |
true => b`, so `b` is demanded only after `a`: the two halves of a check run one after
the other. The translator writes `__LeanRT.andPar a b` instead (`orPar` for `||`), whose
operands are the two fields of one injection, which the net forces together. That
evaluates `b` even when `a` is false, so it is done only where that is safe to start
early:

- both `a` and `b` are calls of the function being defined (divide and conquer), or
- `b` is a self-call on a field of the data the function takes apart (a fold down a
  list, as `List.all` and `List.any`): structural recursion, which ends.

It is never done for a guard such as `n == 1 || loop (n - 1)`, where `b` would recurse
for ever. The value is the same unless `b` fails where `a` was false: then the run
reports `b`'s error. The file declares both operators associative and commutative
(`; %autopar assoc __LeanRT.andPar unit Bool.true comm`), so the auto-par pass turns
`List.all` into a tree fold (its rule T4).

A fold over `List.range n` is split by its indices (18.12.2026). A file that holds
`List.range` says what it is (`; %autopar range List.range`: `List.range n` is the list
0 .. n-1), and the pass then runs a fold that is called with it -- `List.all`,
`List.filter`, a `foldl` with a certified operator -- over the index range `[0, n)` by
halves. A list is built only at a leaf, for a few indices. Without the hint the pass
builds the whole list first and walks it to halve it, at every level.

One operation is not kept in the work of the other (18.12.2026). `andPar` runs every
element, and nothing is lost where the property holds. An `orPar` in an element's work
(Ramsey's `any` over 20 triangles) then evaluates what the short cut would skip, for
every element: 22.6 M rewrites where 9.7 M do. So a function with `orPar` that is reached
from a function with `andPar` -- from its body, or through a function handed to it as an
argument -- gets the sequential `case` back, and the reverse. The same operation below
itself stays parallel (gcd: `all` in `all`). `#lbs_export c "File.lbs" speculate` keeps
the old form.

**The tested variable.** Lean writes `a && b`, `a || b` and `if c then true else e` as
`let x := c; cases x | false => x | true => b`. The translator keeps that `let` (`x` is
used twice), and Massimult then passed the other branch as a thunk, which no worker can
take: the halves combined by `&&` ran on one worker. Massimult's compile step
`known-case` (bit 524288, in the masks used here) writes the constructor for `x` in the
alternative and substitutes the `let`, so the `case` tests `c` itself. lean4lean's rows run
without it: there it gains 2 % on one worker and costs 12 % at 8
(`bench/interpretation.md`, 6).

## Using it

Running a program needs a built Massimult checkout, named by `$MASSIMULT_ROOT` (default:
the parent directory); translating one needs only Lean.

```bash
export MASSIMULT_ROOT=/path/to/Massimult
lake build                                   # LeanLB, Props, and the timing executable
lake env lean examples/First.lean            # four small programs, out/*.lbs
lake env lean examples/ExportProps.lean      # the nine properties, out/*.lbs (kept here)
SPAN=1 ./run.sh out/CollatzDC.lbs            # Massimult: value, rewrites, work/span, 1/4/8 workers
MASK=821248 ./run.sh out/CollatzList.lbs     # the same with the auto-par pass
./.lake/build/bin/props                      # Lean's compiled code (what native_decide runs)
./kernel.sh                                  # Lean's kernel: decide +kernel
./scale.sh                                   # kernel, Massimult and compiled Lean at growing sizes
```

In a Lean file, `import LeanLB` and write `#lbs_export c "File.lbs"` for a constant `c`
(no parameters) whose definition is compiled.

## Benchmark

`./bench.sh` runs every table of this README as one benchmark, in the form of Massimult's
cross-system benchmark (there: `make cross-results`), and writes the document
[docs/Bench-Results.md](docs/Bench-Results.md) and its HTML twin with the charts,
`docs/Bench-Results.html`. A full run takes about 1.5 hours. The rows:

- **Properties:** the nine of `Props.lean` and the gcd row leaves.
- **Scale:** Collatz and Ramsey at the sizes the kernel can finish.
- **Searches:** the three searches of `massimult_use`, from `Searches.lean`.
- **lean4lean:** its nine checks, run only when `vendor/lean4lean` is built (C2 below).

The systems:

- **Lean compiled:** Lean's compiled code. This is the baseline, and for the lean4lean
  rows the baseline is Lean's C++ kernel.
- **Lean kernel:** `decide +kernel`. One run with a limit of 300 s.
- **lean4lean compiled** and **Lean's C++ kernel**, for the lean4lean rows.
- **Massimult:** at 1, 8, 16, 32 and 64 workers, as written and with the auto-par pass,
  with the work/span of the oracle for each row.

`lake exe leanbench` is the tool (`BenchMain.lean`, `Bench/`):

- `run` writes one JSON record a cell into `bench/data/bench_<date>.jsonl`. A cell is one
  row on one system. A run given an existing file with `--out` skips the cells already
  in it.
- `report` writes the document from the file.
- `native ROW SIZE` times a row as Lean's compiled code; the size comes from the command
  line, so the compiler cannot evaluate the row ahead of time.

Every run is in a transient systemd unit, which records its peak memory and stops it at
40 GiB. The workers are pinned to the first CPUs of Massimult's
`benchmark/cpu-order.sh`.

```bash
./bench.sh                                          # everything
./bench.sh --groups props --workers "1 8" --runs 1  # a quick look
lake exe leanbench report bench/data/bench_20261218.jsonl --html /tmp/b.html --md /tmp/b.md
```

The run of 18.12.2026 on an AMD Threadripper 9970X (32 cores, 64 threads) is in
[docs/Bench-Results.md](docs/Bench-Results.md), with its interpretation at the end
(`bench/interpretation.md`). In short:

- **Against Lean's compiled code:** on one worker Massimult is 38× slower on the properties
  and 49× on the searches; the auto-par columns at 64 workers are 1.9× and 4.3× slower. Four
  rows are faster than compiled Lean: gcd by rows 4.5×, gcd by lists 3.8×, gcd by halves
  3.5×, the divisor search 1.8×.
- **Against Lean's kernel:** with its heartbeat limit off, the kernel finishes the
  properties in 3.6–180 s. Massimult is 58–538× faster on one worker and up to 14,300×
  faster at its best.
- **Workers:** every property but the merge sort, as a list or by halves, runs 22–32×
  faster at 64 workers than at one; so do the two larger searches.
- **Still sequential:** the merge sort and lean4lean. lean4lean is 164× slower than Lean's
  C++ kernel on one worker and 1.5–1.7× slower again with workers.

**What changed since the run of 17.12.2026** (`bench/data/bench_20261217_161607.jsonl`).
That run left two questions: Ramsey's auto-par runs were one of two times at 8 workers and
more, and the halves combined by `&&` did not scale. Both are answered, and the list forms
have a parallel form on every row:

- **The generated code** (How it works: the tested variable; one operation in the work of
  the other; `Nat` by the plain operation; the hint for `List.range`).
- **Massimult's auto-par pass:** a loop whose nil row finishes its accumulator is split
  (`List.filterTR.loop` ends in `reverse`), and a fold over `List.range n` runs over the
  index range.
- **Massimult's net machine:** a demand walks a chain of lazy duplications once (Ramsey's
  two times), and a unit is given away without a walk over the giver's stack (a sequential
  program lost time with workers).

Ms at 1 / 8 / 64 workers, every value equal:

| row | 17.12. | 18.12. | rewrites |
|---|---:|---:|---:|
| Collatz, list, auto-par | 555 / 89.1 / 62.0 | 222 / 29.9 / 8.69 | 40.0 M → 24.3 M |
| Collatz, halves | 556 / 253 / 253 | 225 / 30.2 / 8.56 | 39.3 M → 24.3 M |
| Ramsey, list, auto-par | 572 / 113 / 980 | 228 / 29.3 / 7.19 | 23.9 M → 8.6 M |
| Ramsey, halves | 562 / 419 / 410 | 235 / 30.0 / 7.25 | 22.8 M → 8.7 M |
| primes, list, auto-par | 1 030 / 1 041 / 1 065 | 510 / 67.6 / 18.8 | 59.0 M → 39.7 M |
| primes, halves | 1 047 / 135 / 35.0 | 520 / 68.0 / 17.7 | 59.2 M → 40.1 M |
| gcd, list, auto-par | 63.3 / 8.92 / 2.96 | 63.2 / 8.73 / 2.90 | 5.59 M → 5.49 M |
| gcd, halves | 109 / 113 / 112 | 81.9 / 11.2 / 3.40 | 7.1 M → 6.5 M |
| gcd, a, b < 1000, row leaves | 925 / 133 / 45.4 | 883 / 117 / 28.7 | 79.1 M → 75.1 M |
| Collatz, list, as written | 543 / 810 / 807 | 223 / 229 / 229 | 39.1 M → 24.2 M |
| Ramsey, list, as written | 553 / 890 / 892 | 231 / 229 / 230 | 22.6 M → 8.6 M |
| merge sort | 156 / 176 / 184 | 157 / 155 / 155 | 11.7 M → 11.6 M |
| divisor search | 463 / 63.7 / 15.6 | 443 / 59.7 / 14.4 | 20.1 M → 17.1 M |
| two squares | 164 / 22.2 / 7.78 | 118 / 16.1 / 5.43 | 10.4 M → 8.5 M |

`bench/data/base_20261218.jsonl` and `stageA_20261218.jsonl` hold the Massimult cells before
and after the change of the generated code alone.

## Results (14.12.2026)

Apple M3, 8 cores. Nine properties of `Props.lean`, each as `List.all` over a range
("list") and split in halves by `allRange`/`countRange` ("halves"), plus a gcd variant
whose leaves are whole rows checked in sequence. Every value is correct on both net
engines.

- **Lean compiled:** `.lake/build/bin/props`, the code `native_decide` runs, best of 3.
- **Lean kernel:** `kernel.sh`, `decide +kernel`, limit 180 s.
- **Massimult:** `run.sh`, `Matrima`, best of 3. "as written" is mask 264192; "auto-par"
  is 296960. Work/span is the oracle's, with auto-par.

| property | Lean compiled ms | Lean kernel ms | as written 1 w / 8 w ms | auto-par 1 w / 8 w ms | work/span |
|---|---:|---:|---:|---:|---:|
| Collatz n < 20000, list | 3.7 | > 180 000 | 829 / 735 | 801 / **170** | 171 |
| Collatz, halves | 4.0 | > 180 000 | 802 / 357 | 793 / 360 | 6 610 |
| Ramsey R(3,3) ≤ 6, list | 1.7 | > 180 000 | 636 / 655 | 664 / **177** | 81 |
| Ramsey, halves | 1.9 | > 180 000 | 679 / 541 | 707 / 565 | 42 304 |
| primes below 10⁵ = 9592, list | 7.2 | > 180 000 | 1 547 / 1 402 | 1 398 / 1 399 | 1.2 |
| primes, halves | 7.7 | > 180 000 | 1 423 / **258** | 1 442 / **256** | 10 152 |
| merge sort = insertion sort, 3000 | 14.9 | fails to reduce | 249 / 235 | 235 / 234 | 19 |
| gcd·lcm = a·b, a, b < 300, list | 21.8 | 4 100 | 91 / 89 | 88 / **18** | 873 |
| gcd, halves | 23.7 | 123 000 | 153 / 156 | 155 / 148 | 33 476 |
| gcd, a, b < 1000, row leaves | – | – | 1 078 / 689 | 1 101 / 477 | 7 986 |

What it shows:

1. **Lean code runs unchanged.** Library code included (`List.range`, `List.all`,
   `List.mergeSort`, `Nat.gcd`), with about 60 built-ins mapped by name.
2. **One worker: between Lean's two evaluators.** Massimult is 4–400× slower than
   Lean's compiled code: 4× on gcd, 16× on the sort, 200× on Collatz and primes, 400× on
   Ramsey. It is 47× (gcd, list) and 790× (gcd, halves) faster than Lean's kernel, which
   finishes only those two checks within 180 s; on the others at least 125× faster. The kernel cannot reduce `List.mergeSort` at all (well-founded
   recursion), and reduces the halves form (also well-founded) far more slowly than the
   list form: 123 s against 4.1 s for gcd.
3. **Parallelism from ordinary Lean code.** With the parallel `&&` and the auto-par
   pass, the plain `List.all` checks run 3.7–4.9× faster on 8 workers, with no
   annotation in the Lean source. The gcd check (18 ms) then beats Lean's compiled code
   (21.8 ms).
4. **`&&` is the obstacle, as Lean compiles it.** Without the parallel `&&`, only a
   check whose halves are combined by `+` gets faster (primes, halves: 5.5×). The same
   split combined by `&&` ran with span = work.
5. **Grain matters, and the machine does not coarsen.** Halves down to one gcd per
   leaf (about 80 rewrites) give nothing on 8 workers even at a = b < 1000. Whole rows
   as leaves gave 4.7× before the parallel `&&`, which splits the rows again (now 2.3×).
6. **Speculation costs work.** The parallel `||` in Ramsey's 20-triangle `any` checks
   every triangle where the short cut stopped at the first: 2.4× the rewrites (9.6 M
   before, 22.6 M now). Parallelising only the outermost loop, or loops above a size,
   would keep both.
7. **Left sequential.** `filter` then `length` (primes, list) and the merge sort: the
   pass finds no site in the first. The second has work/span 19 but gains nothing.
   Transport is high where little data moves (primes: 30 M words for 59 M rewrites).
   Not investigated.

**18.12.2026.** Findings 4 to 7 are of that day's translation and machine. The halves
combined by `&&` scale now (4, 5), `||` in the work of `&&` is sequential again (6), and
the pass splits `filter` (7). The merge sort is still sequential. The figures are in
Benchmark above.

### Against Lean's kernel, at sizes it can finish (14.12.2026)

`scale.sh`: the list forms of Collatz (bound n) and Ramsey (the first m colourings), the
kernel with a 300 s limit, Massimult with the auto-par pass (best of 3), Lean compiled.

| property | size | Lean kernel ms | Massimult 1 w ms | Massimult 8 w ms | Lean compiled ms |
|---|---:|---:|---:|---:|---:|
| Collatz | 250 | 510 | 5.2 | 3.3 | 0.024 |
| Collatz | 500 | 1 740 | 11.4 | 4.4 | 0.054 |
| Collatz | 1000 | 3 860 | 26.2 | 6.9 | 0.138 |
| Collatz | 2000 | 24 100 | 57.6 | 14.8 | 0.299 |
| Collatz | 4000 | > 300 000 | 131.2 | 33.0 | 0.670 |
| Ramsey | 256 | 63.2 | 4.1 | 3.1 | 0.015 |
| Ramsey | 1024 | 310 | 17.6 | 5.7 | 0.056 |
| Ramsey | 4096 | 1 610 | 76.8 | 18.1 | 0.215 |
| Ramsey | 16384 | 7 260 | 324.1 | 86.6 | 0.853 |

- Massimult and Lean's compiled code grow linearly with the size. The kernel grows
  faster: on Collatz, ×6 from 1000 to 2000 and more than ×12 from 2000 to 4000; on
  Ramsey, about ×4.5–5 for each ×4. Why the kernel grows faster was not investigated.
- So the gap to the kernel widens with the size. On one worker, Massimult is 98× faster
  on Collatz at 250 and 420× at 2000; on Ramsey, 15× at 256 and 22× at 16384. On 8
  workers the factors are 155× to 1 630× and 20× to 84×.
- Lean's compiled code stays about 200× (Collatz) and 380× (Ramsey) ahead of Massimult
  on one worker, and 50–140× ahead on 8.

## Using Massimult in proofs (14.12.2026)

`MassimultTactic.lean` has two tactics. Both translate with LeanLB in its checked mode:
`Nat` `+`, `*`, `^` and `<<<` stop with "Nat overflow" past 64 bits instead of wrapping.
Both run `Matrima` on 8 workers with the auto-par pass. `$MASSIMULT_ROOT` (default
`..`) and `$MASSIMULT_THREADS` change that.

**A. `massimult_decide`: Massimult's answer, trusted.** For a closed decidable goal `p`,
it compiles `decide p`, runs it on the net, and on `true` adds a fresh axiom
`…_massimult_N.certified : decide p = true`, from which `of_decide_eq_true` proves `p`.
This is `native_decide`'s model with the trust made visible: `#print axioms` lists the
axiom under every theorem that rests on it (`examples/TacticA.lean`):

| theorem | Massimult, 8 w | rewrites |
|---|---:|---:|
| `collatzList 20000 = true` | 291 ms | 44.2 M |
| `ramseyList (2 ^ 15) = true` | 154 ms | 28.5 M |
| `gcdList 300 = true` | 29 ms | 7.5 M |
| `∀ n < 3000, n * n % 4 ≤ 1` (Lean's own bounded `∀`) | 3.2 ms | 108 K |

A false claim is refused (`collatzList 20000 = false`). So is a claim that 64-bit
wrapping would make true: doubling 1 sixty-four times "= 0" stops with
`Nat overflow in *`.

**B. `massimult_use e`: Massimult searches, the kernel checks.** For a goal
`∃ n : Nat, q n`, it evaluates the search `e : Nat` on the net and offers the result as
the witness; `decide` then checks `q n` in Lean's kernel. Nothing new is trusted:
`#print axioms` lists none (`examples/TacticB.lean`). The searches return the largest
witness in a range by halves combined with `max`, which demands both halves (parallel),
with leaves of 256 numbers scanned in sequence:

| theorem | witness | Massimult search | kernel searching alone (`decide +kernel` on the bounded ∃) |
|---|---:|---:|---:|
| `∃ c, c < 2^10 ∧ noMonoK5 c` (R(3,3) > 5) | 803 | 5.9 ms | 85.6 ms |
| `∃ d, 1 < d ∧ d < 999985999949 ∧ 999985999949 % d = 0` | 999983 | 117–162 ms | > 300 s (d < 10⁶) |
| `∃ a, a² ≤ p ∧ p − a² is a square`, p = 1000000009 | 31400 | 56 ms | not run |

B helps where finding is much harder than checking: the kernel checks a factor or a
pair of squares at once with its big-number arithmetic, but cannot search 10⁶
candidates. Where the search space is small (K5's 1024 colourings), the kernel's own
search is fast enough.

### C2. A kernel written in Lean, run on the net (14.12.2026)

lean4lean (github.com/digama0/lean4lean, commit d0d21c1 of 13.12.2026, Apache-2.0) is
the Lean 4 kernel rewritten in Lean, on Lean 4.36.0. It is cloned into `vendor/`, which
git ignores, and built there with `lake build Lean4Lean` (Lake fetches Batteries). Its
checker is pure, `Lean4Lean.addDecl : Environment → Declaration → Except Exception
Environment`, with its caches in a state monad, so there is no IO to translate. LeanLB
translates it whole: 861 functions, the type checker, inductive types and recursors,
quotients, levels, the environment, hash maps.

**What it took.**

- *The kernel's C++ term operations* (`Expr.instantiate*`, `abstract*`,
  `lowerLooseBVars`, `hasLooseBVar`, `eqv`, `equal`, `replace`, `find?`, the cached
  `Expr.Data` and `Level.Data`, `Name.beq`, `Level.beq`) have Lean definitions in
  `L4LShims.lean`, following lean4lean's models of them (`Verify/Axioms.lean`, which
  states each equal to the C++ one by an axiom). A replacement table puts them in place
  of the C++ ones, as `implemented_by` would: `#lbs_export_kernel` is `#lbs_export` with
  that table.
- *Computed fields.* `Expr`, `Name` and `Level` cache a hash and flags in every node:
  the compiler builds and takes apart `Expr.app._impl`-style constructors, whose first
  field is the cache. LeanLB now reads a `cases` by the constructors' own type, and reads
  `Expr.data` (C++) as that field.
- *Constructor tags.* `getObjTagNat x` (derived `BEq` on enums) becomes a `case` on the
  type of `x`, which LeanLB now records for every variable.
- *Fixed-width integers and strings:* 30 `UInt*`/`USize` built-ins on the 64-bit
  integer (unsigned order, logical shifts, masks) and 15 `String` ones. Lean's string
  positions are UTF-8 byte offsets; here they count code points, which is the same on
  ASCII text (all names here) and consistent on any text. A hash need only agree with
  itself within one run.
- *Pointer equality.* lean4lean's `ptrEqExpr` is pointer equality and its control flow
  depends on it (`isDefEqCore` runs again while `whnfCore` returns a new object); strict
  structural equality takes its place, consistent with lean4lean's axiom
  `ptrEqExpr_eq : ptrEqExpr a b → a = b`. Everywhere else (`update…!`,
  `Level.substParams`, pointer-keyed caches), `ptrAddrUnsafe a == ptrAddrUnsafe b` is
  compiled to false: a fast path then rebuilds an equal value, a cache never hits. One
  visible effect: where pointers differ, `substParams` rebuilds with `mkLevelMax'`, which
  may simplify `max u u`, so a level can come out simpler than natively (equivalent).
- *A translation bug, found here and fixed for every program:* a join point without
  parameters was translated to its bare body, which the net evaluated even when no
  branch jumped to it. It is now a function of `()`. In lean4lean this panicked
  (`appFn!` on a non-application) or ran out of memory; in the earlier benchmarks it
  was wasted work, so their rewrite counts (above, measured before the fix) may now be
  lower.
- *Massimult:* the net loader's strictness summary does not finish on a program of this
  size (no result in an hour); the runs here switch it off with bit 131072 (mask
  395264 = 264192 + 131072), and the compile then takes about 20 s.

**Tests** (`examples/`): `L4LUnits.lean` (names, hashes, `Expr` operations, hash maps,
one `addDecl`), `L4LDiff.lean` and `L4LDiff2.lean` (41 helpers evaluated natively and
compared on the net: local contexts, fresh names, slices, levels, `inferImplicit`),
`L4LStages.lean` (the steps of adding an inductive type), `L4LProbe.lean` (hand-written
declarations, one ill-typed, one needing unfolding) and `L4LReal.lean` (library
theorems with every declaration they depend on, collected by `#l4l_closure`, checked
from an empty environment). All agree with native Lean on the net.

Set lean4lean up once, then run any of them from the repository root with both projects
on the path, and then the program:

```bash
git clone https://github.com/digama0/lean4lean vendor/lean4lean
(cd vendor/lean4lean && git checkout d0d21c1 && cp ../../lean4lean/L4LBench.lean . \
  && git apply ../../lean4lean/l4lbench.patch && lake build Lean4Lean)
LP=$(cd vendor/lean4lean && lake env printenv LEAN_PATH)
LEAN_PATH="$LP:$(pwd)/.lake/build/lib/lean" lean examples/L4LReal.lean
cd out && MASK=395264 THREADS="1 8" ../run.sh L4LAddZero.lbs
```

The native column comes from `lean4lean/L4LBench.lean` (an executable the patch adds to
lean4lean's lakefile; there: `lake build l4lbench && .lake/build/bin/l4lbench`), which collects the
same declarations at run time and times compiled lean4lean and Lean's C++ kernel
(`Kernel.Environment.addDeclCore`), best of 5.

**Results, 14.12.2026** (Apple M3, 8 cores; Massimult `Matrima`, mask 395264; ms, Massimult
the best of 3, native the best of 5; every value agrees with native Lean):

| check | declarations | value | rewrites | Massimult 1 w | Massimult 8 w | lean4lean native | Lean's C++ kernel |
|---|---:|---:|---:|---:|---:|---:|---:|
| probe: axiom, definition, theorem | 3 | 1 | 14.7 K | 1.2 | 3.2 | – | – |
| probe: ill-typed theorem | 3 | 0 | 15.8 K | 1.4 | 3.1 | – | – |
| probe: theorem needing unfolding | 5 | 1 | 22.8 K | 1.8 | 2.8 | – | – |
| `Nat.add_zero` | 23 | 1 | 1.24 M | 80.8 | 164.7 | 0.55 | 0.38 |
| `Nat.zero_add` | 28 | 1 | 1.82 M | 122.4 | 237.0 | 0.73 | 0.52 |
| `Nat.add_comm` | 37 | 1 | 5.44 M | 353.8 | 617.5 | 1.54 | 1.05 |
| `List.length_append` | 60 | 1 | 7.95 M | 492.9 | 944.0 | 2.67 | 1.92 |
| `List.append_assoc` | 31 | 1 | 4.60 M | 266.8 | 451.4 | 1.25 | 0.99 |
| `Nat.zero_add` with `rfl` as proof (must fail) | 28 | 0 | 1.99 M | 130.2 | 258.3 | 0.83 | 0.60 |

Each library row checks the theorem with every declaration it depends on (`Nat`, `Eq`,
`List`, their recursors and `brecOn`, `HAdd`, `OfNat`, …) from an empty environment.

**Findings.**

1. **lean4lean runs on the net and agrees with Lean.** All tests give native Lean's answer,
   including both rejections. This is the kernel itself executing on Massimult, not a
   decision procedure: the trust story is lean4lean's (its model of the C++ operations,
   its axioms), plus LeanLB and Massimult.
2. **It is about 150–230× slower than compiled lean4lean** (210–340× slower than the C++
   kernel), at about 15 M rewrites a second on one worker.
3. **More workers make it slower** (8 workers take about 1.8× as long as one). Checking
   is one sequential fold over the declarations, each needing the environment the
   previous ones built; inside one declaration, type inference and `whnf` are chains of
   dependent steps. There is nothing for auto-par to split, and the workers only add
   overhead. Parallelism would have to come from checking independent declarations
   separately, which the kernel's interface does not offer as written.
4. **The compile is the other cost:** the program is the same 861 functions for every
   check (about 2.2 MB of LambdaBase), and each run compiles it again in about 20 s.


## Limits of the prototype

- **`Nat` and `Int` are 64-bit machine integers.** A literal of 2^63 or more is
  refused (2^64 itself, `UInt64.size`, is read as 2^63 − 1 for `i < UInt64.size`);
  arithmetic wraps silently unless checked (the tactics). Kernel terms with `Nat`
  literals of 2^63 or more cannot be checked on the net yet. The exact `Integer` of the Idris backend
  (`--directive integer=exact`, `__IdrisInteger`) is the model for big numbers.
- **Built-ins are a hand-written map** (`LeanLB.prim`): `Nat`, `Int`, part of `USize`
  and `Array`, panics. An unmapped one is reported (`missing: […]`) and becomes an
  `error` call. Mapped since C2: most of `UInt8`–`UInt64` and `String` (positions as
  code points). Not yet mapped: `Float`, `ByteArray`, `Thunk`, `IO`, the rest of `String`.
- `Array.push` copies the whole array (a tuple has a fixed size), so a loop of pushes is
  quadratic. Arrays have at most 65534 elements (the tuple limit; `IOArray`/`STArray`
  are the way past it).
- `Task.spawn` is not mapped; a `Task` would be a plain value the net evaluates.
- Evaluation is lazy where Lean's is strict. For pure total code the value is the same;
  a `panic` or `dbgTrace` whose result is unused does not fire. The converse also
  happens: a shared argument may be evaluated before it is needed, which is why a join
  point without parameters must be a function of `()` (C2).

## Files

| file | what it is |
|---|---|
| `LeanLB.lean` | the translator and the `#lbs_export` command |
| `Props.lean` | nine properties decided by computation, each as `List.all` and by halves |
| `PropsMain.lean` | times them as compiled Lean (`.lake/build/bin/props [k]`) |
| `examples/First.lean`, `examples/ExportProps.lean` | the exports |
| `MassimultTactic.lean`, `examples/TacticA.lean`, `examples/TacticB.lean` | the tactics `massimult_decide` (A) and `massimult_use` (B), and their tests |
| `examples/Statements.lean` | the benchmarked statements in one importless file |
| `L4LShims.lean` | Lean versions of the kernel's C++ term operations, the replacement table, `#lbs_export_kernel` |
| `examples/L4L*.lean` | the C2 tests |
| `lean4lean/` | `L4LBench.lean` (the native timings) and the lakefile patch for it |
| `vendor/` (git-ignored) | the lean4lean checkout |
| `out/` | the generated `.lbs` programs; the large ones are git-ignored |
| `run.sh`, `kernel.sh`, `scale.sh` | Massimult and Lean-kernel measurements; the three side by side at growing sizes |
| `bench.sh`, `BenchMain.lean`, `Bench/` | the benchmark (`lake exe leanbench`): rows, runner, report |
| `Searches.lean` | the searches of `examples/TacticB.lean`, by their bound |
| `bench/data/` | the benchmark's data files (JSON lines) |
| `docs/Bench-Results.{md,html}` | the benchmark's document, generated by `bench.sh` |
