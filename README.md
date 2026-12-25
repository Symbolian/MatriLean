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
  │  LambdaMachine -n Matrima --profile lean File.lbs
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
| `Nat.sub`, `Nat.div`, `Nat.mod` | the operation itself (`subInt`, `quotInt`, `remInt`) where an enclosing test gives `b ≤ a` (or `x ≠ 0` for `x - 1`), or the divisor is positive: a literal, or a parameter that every call fills with a positive number; a shift or a mask for a power of two; else the adapter's test and `case` in place of the call where the operands are variables or literals, and the adapters `natSub`, `natDiv`, `natMod` for the rest |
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
alternative and substitutes the `let`, so the `case` tests `c` itself.

**A `let` over a `case`** (19.12.2026). Lean's code binds every intermediate value with a
`let`, and a join point is a local function. Massimult compiles a `let` by abstracting its
variable from the body, and it passes every part of the body that does not use the
variable as an argument: each alternative of a `case` below the `let` becomes a closure,
built at every call, and all but one are thrown away. In lean4lean's kernel 80 % of the
thunks were never evaluated. Two things in Massimult's compiler remove this, both in the
masks used here. The step `known-case` now also writes a `let` where its variable is
used (into the alternatives that use it), a join point at its jumps, and a function that
is one arithmetic term at its calls. The step `let-lift` (bit 1048576) makes each `let`
that remains a function of the program over its free variables, whose alternatives are
its own. With both, Massimult's strictness summary also finishes on lean4lean's 860
functions (it did not before), so every row runs with one mask.

## Using it

Running a program needs Massimult's client, a built Massimult checkout named by
`$MASSIMULT_ROOT` (default: the parent directory), and an endpoint for its engine Matrima on
this machine: `$MATRIMA_HOME` names it, else the program `matrima-job` on the search path
(Massimult's `docs/client-manual`, section 4.2). Translating a program needs only Lean. The
scripts ask the endpoint for its profile `lean`, which runs a program as written, or
`lean-par`, with which the endpoint parallelises it; its default profile would fold a closed
program before it runs. A measurement uses an endpoint program, never a service: a service
has one queue for all its accounts. `$MATRIMA_ENDPOINT` may name another endpoint program,
for instance one of an installation that runs the job on another machine; the times of a
result are those of the machine that ran it.

```bash
export MASSIMULT_ROOT=/path/to/Massimult
export MATRIMA_HOME=/path/to/an/endpoint
lake build                                   # LeanLB, Props, and the timing executable
lake env lean examples/First.lean            # four small programs, out/*.lbs
lake env lean examples/ExportProps.lean      # the nine properties, out/*.lbs (kept here)
./run.sh out/CollatzDC.lbs                   # Massimult: value, rewrites, 1/4/8 workers
PROFILE=lean-par ./run.sh out/CollatzList.lbs    # the same, parallelised by the endpoint
SPAN=1 ./run.sh out/CollatzDC.lbs            # with work/span, where the endpoint has the tool for it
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
- **lean4lean:** its nine checks as it is written and six with each declaration checked for
  itself, run only when `vendor/lean4lean` is built (C2 below).

The systems:

- **Lean compiled:** Lean's compiled code. This is the baseline, and for the lean4lean
  rows the baseline is Lean's C++ kernel.
- **Lean kernel:** `decide +kernel`. One run with a limit of 300 s.
- **lean4lean compiled** and **Lean's C++ kernel**, for the lean4lean rows.
- **Massimult:** at 1, 8, 16, 32 and 64 workers, as written (the endpoint's profile `lean`)
  and parallelised by it (`lean-par`; the tables' "auto-par"), with the work/span of the
  oracle for each row where the endpoint has the tool for it (`bin/matrima-span`).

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
lake exe leanbench report bench/data/bench_20261219.jsonl --html /tmp/b.html --md /tmp/b.md
```

The run of 19.12.2026 on an AMD Threadripper 9970X (32 cores, 64 threads) is in
[docs/Bench-Results.md](docs/Bench-Results.md), with its interpretation at the end
(`bench/interpretation.md`). In short:

- **Against Lean's compiled code:** on one worker Massimult is 30× slower on the properties
  and 35× on the searches; the auto-par columns at 64 workers are 1.6× and 3.4× slower. Four
  rows are faster than compiled Lean: gcd by rows 4.5×, gcd by halves 3.6×, gcd by lists
  3.6×, the divisor search 3.2×.
- **Against Lean's kernel:** with its heartbeat limit off, the kernel finishes the
  properties in 3.6–180 s. Massimult is 58–609× faster on one worker and up to 17,100×
  faster at its best.
- **Workers:** every property but the merge sort, as a list or by halves, runs 21–31×
  faster at 64 workers than at one; so do the two larger searches.
- **lean4lean:** 50× slower than Lean's C++ kernel on one worker (164× on 18.12.). As it is
  written it stays sequential and loses 6–33 % with workers. With each declaration checked
  for itself it runs 1.4–2.1× faster at 8 workers than at one.
- **Still sequential:** the merge sort.

**What changed since the run of 18.12.2026** (`bench/data/bench_20261218.jsonl`). That run
left the one-worker speed and lean4lean:

- **Massimult's compiler** (How it works: a `let` over a `case`): the step `known-case`
  writes a `let` and a join point where they are used, and the step `let-lift` makes a `let`
  that remains a function of the program. The strictness summary now finishes on lean4lean's
  1,900 functions, so lean4lean runs with the mask of the other rows.
- **The generated code:** `Nat` division and remainder by the plain operation where the
  divisor is known to be positive.
- **lean4lean's checker** (C2): a second form that checks each declaration for itself.

Ms at 1 / 8 / 64 workers, every value equal:

| row | 18.12. | 19.12. | rewrites |
|---|---:|---:|---:|
| Collatz, list, auto-par | 222 / 29.9 / 8.69 | 199 / 26.7 / 7.62 | 24.3 M → 19.4 M |
| Collatz, halves | 225 / 30.2 / 8.56 | 200 / 26.7 / 7.12 | 24.3 M → 19.5 M |
| Ramsey, list, auto-par | 228 / 29.3 / 7.19 | 91.4 / 12.3 / 3.58 | 8.6 M → 6.6 M |
| Ramsey, halves | 235 / 30.0 / 7.25 | 96.7 / 12.7 / 3.44 | 8.7 M → 6.8 M |
| primes, list, auto-par | 510 / 67.6 / 18.8 | 429 / 57.8 / 16.8 | 39.7 M → 31.5 M |
| primes, halves | 520 / 68.0 / 17.7 | 447 / 58.3 / 15.2 | 40.1 M → 32.0 M |
| gcd, list, auto-par | 63.2 / 8.73 / 2.90 | 64.0 / 8.87 / 3.00 | 5.49 M → 5.49 M |
| gcd, halves | 81.9 / 11.2 / 3.40 | 81.1 / 10.9 / 3.29 | 6.47 M → 6.56 M |
| gcd, a, b < 1000, row leaves | 883 / 117 / 28.7 | 861 / 113 / 28.2 | 75.1 M → 75.1 M |
| merge sort | 157 / 155 / 155 | 155 / 154 / 155 | 11.6 M → 11.6 M |
| divisor search | 443 / 59.7 / 14.4 | 203 / 27.6 / 7.62 | 17.1 M → 14.1 M |
| two squares | 118 / 16.1 / 5.43 | 103 / 14.2 / 4.94 | 8.5 M → 7.8 M |
| lean4lean, `Nat.add_comm` | 307 / 466 / 473 | 91.4 / 100 / 107 | 5.17 M → 3.33 M |
| the same, each declaration for itself | – | 96.0 / 46.2 / 56.2 | 3.63 M |
| lean4lean, `List.length_append` | 444 / 747 / 768 | 137 / 148 / 156 | 7.56 M → 4.92 M |
| the same, each declaration for itself | – | 144 / 74.3 / 84.3 | 5.33 M |

**What changed between the runs of 17.12. and 18.12.2026**
(`bench/data/bench_20261217_161607.jsonl`).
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
Both run engine `Matrima` on 8 workers with the endpoint's profile `lean-par`.
`$MASSIMULT_ROOT` (default `..`) and `$MASSIMULT_THREADS` change that; the endpoint is found
as the client finds it (`$MATRIMA_ENDPOINT`, `$MATRIMA_HOME`, `matrima-job` on the search path).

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
- *Massimult:* the net loader's strictness summary did not finish on a program of this
  size (no result in an hour), and the runs until 18.12.2026 switched it off with bit
  131072 (mask 395264). It was two things in Massimult's compiler: a table computed again
  for every function (repaired), and the value of a `let` walked once for each use of its
  variable, which doubles with every `let` inside it (the step `let-lift` leaves no such
  `let`). Since 19.12.2026 the summary takes 4 s of a compile of 20 s, and lean4lean runs
  with the mask of the other rows.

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
cd out && THREADS="1 8" ../run.sh L4LAddZero.lbs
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

**Since 19.12.2026** (the Threadripper, mask 1837056, the benchmark's rows; ms):

| check | rewrites | Massimult 1 w | 8 w | 64 w | lean4lean native | Lean's C++ kernel |
|---|---:|---:|---:|---:|---:|---:|
| `Nat.add_zero` | 0.78 M | 24.0 | 29.4 | 29.4 | 0.87 | 0.62 |
| `Nat.zero_add` | 1.14 M | 34.1 | 40.1 | 41.2 | 1.08 | 0.79 |
| `Nat.add_comm` | 3.33 M | 91.4 | 100 | 107 | 1.88 | 1.34 |
| `List.length_append` | 4.92 M | 137 | 148 | 156 | 2.97 | 2.28 |
| `List.append_assoc` | 2.79 M | 70.3 | 74.8 | 79.5 | 1.52 | 1.24 |
| `Nat.zero_add` with `rfl` as proof (must fail) | 1.25 M | 36.9 | 45.3 | 49.1 | 1.14 | 0.88 |

Finding 2 is now 28–49× slower than compiled lean4lean, at about 36 M rewrites a second;
Massimult's compiler writes a `let` where it is used (How it works: a `let` over a `case`),
which took a third of the rewrites and most of the closures. Finding 3 stands for the
checker as lean4lean writes it, with a smaller loss (6–33 %).

**Each declaration for itself** (19.12.2026, `examples/L4LReal.lean`: `checkAllPar`). The
kernel's interface gives no parallel check, but one can be written over it. `withEnvs` adds
the declarations in order without their checks (`addDecl` with `check := false`; an
inductive type is added whole, since its recursors come from that) and keeps each
declaration with the environment before it. `checkRange` then checks each one in its own
environment, by halves combined with `&&`: no check waits for another. The answer is the
sequential checker's on all six rows, the rejection included. Rows `L4LPar*`:

| check | rewrites | 1 w | 8 w | 64 w | work/span |
|---|---:|---:|---:|---:|---:|
| `Nat.add_zero` | 0.83 M | 24.7 | 16.9 | 17.7 | 14.9 |
| `Nat.zero_add` | 1.22 M | 35.1 | 22.6 | 26.4 | 16.2 |
| `Nat.add_comm` | 3.63 M | 96.0 | 46.2 | 56.2 | 18.0 |
| `List.length_append` | 5.33 M | 144 | 74.3 | 84.3 | 18.1 |
| `List.append_assoc` | 3.17 M | 76.1 | 55.6 | 62.8 | 17.0 |
| `Nat.zero_add` with `rfl` as proof (must fail) | 1.34 M | 38.1 | 24.3 | 26.4 | 17.7 |

It does 6–14 % more rewrites than the sequential checker (the first pass, and the `&&` of
term equality, which now runs both sides) and is 1.4–2.1× faster at 8 workers than at one.
What bounds it on `Nat.add_comm`: two of its 37 declarations, the proofs of `Nat.succ_add`
and `Nat.add_comm`, hold 56 % of the checks' rewrites, and the larger takes 25 ms alone, so
33 ms is the least (2.9×). A proof's own check stays a chain of dependent steps.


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
