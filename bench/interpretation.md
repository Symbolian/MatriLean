Of the run `bench_20261219` on the Threadripper (32 cores, 64 threads). "Massimult W" is
the program as written at W workers, "auto-par" the same parallelised by the endpoint (its
profile `lean-par`). The run before it
is `bench_20261218`; the README (Benchmark) says what changed between the two.

**1. Against Lean's compiled code.** On one worker Massimult is 30× slower on the properties,
68× on the scale rows and 35× on the searches (geometric means; 38×, 106× and 49× on 18.12.).
With workers the gap shrinks to 1.6× on the properties (64, auto-par), 12× on the scale rows
(32, auto-par) and 3.4× on the searches (64). Four rows are faster than compiled Lean:

| row | Lean compiled ms | Massimult ms |
|---|---:|---:|
| gcd·lcm, a, b < 1000, row leaves | 126 | 28.2 (64): 4.5× faster |
| gcd·lcm, a, b < 300, halves | 11.7 | 3.29 (64): 3.6× faster |
| gcd·lcm, a, b < 300, list | 10.8 | 3.00 (64 auto-par): 3.6× faster |
| 999985999949 is composite | 24.5 | 7.62 (64): 3.2× faster |

**2. Against Lean's kernel.** With the heartbeat limit off (`maxHeartbeats 0`), the kernel
finishes every property within the 300 s limit except two:

- the sort, which it cannot reduce;
- the divisor search, which stops at its recursion limit.

The kernel takes 120–180 s on Collatz and primes, 13–15 s on Ramsey, and 3.6 s and 7.6 s
on gcd. Massimult is faster on every one of them:

- **one worker:** 606× on Collatz (list), 398× on primes (list), 146× on Ramsey (list), 58× on
  gcd (list);
- **best column:** 17,100× on Collatz (halves) and 11,900× on primes (halves).

On the scale rows the factor grows with the size: Collatz 295× at n = 250 and 545× at
n = 4000 on one worker, Ramsey 53× at 256 colourings and 139× at 16,384.

The kernel's times are with the limit off; with its default limit it stops on Collatz
("(kernel) deterministic timeout"). The README's "> 180 s" (M3) and these times are therefore
not the same measurement. Its 123 s there for gcd by halves against 7.6 s here was not
investigated.

**3. Where the workers pay.** On every property but the sort, in both forms, and on the two
larger searches:

| row | 1 worker ms | 64 workers ms | |
|---|---:|---:|---:|
| Collatz, list, auto-par | 199 | 7.62 | 26× |
| Collatz, halves | 200 | 7.12 | 28× |
| Ramsey, list, auto-par | 91.4 | 3.58 | 26× |
| Ramsey, halves | 96.7 | 3.44 | 28× |
| primes, list, auto-par | 429 | 16.8 | 26× |
| primes, halves | 447 | 15.2 | 29× |
| gcd, list, auto-par | 64.0 | 3.00 | 21× |
| gcd, halves | 81.1 | 3.29 | 25× |
| gcd, a, b < 1000, row leaves | 861 | 28.2 | 31× |
| 999985999949 is composite | 203 | 7.62 | 27× |
| 1000000009 is a sum of two squares | 103 | 4.94 | 21× |

- **A list form needs the endpoint to parallelise it.** As written it is one fold: Ramsey takes
  91–92 ms and the primes 436–444 ms at every count. Parallelised it is as fast as the halves
  written by hand and does the same work: Collatz 19.39 M rewrites against 19.47 M.
- **Up to 32 workers** a doubling nearly halves the time (Collatz 26.7, 14.5 and 8.57 ms at
  8, 16 and 32).
- **From 32 to 64,** onto the SMT siblings, 9–14 % are gained; the two squares gain nothing
  (4.79 and 4.94 ms).
- R(3,3) > 5 is too small (3.6 ms on one worker, 1.2 ms at 8).

**4. Where they do not.**

- **The merge sort:** 154–156 ms at every count, as written and parallelised. The oracle's
  work/span is 154 (23 on 18.12.); the machine gains nothing from it.
- **gcd as a list, as written:** 5× at 8 workers and no more (12.3 ms; 12.6 ms at 64).
- **Collatz as a list, as written:** 198 ms on one worker, 132–137 ms with workers.
- **lean4lean as it is written** (6).

**5. One worker.** Against 18.12. the rows that bind many values with `let` gained most:

| row | 18.12. ms | 19.12. ms | rewrites |
|---|---:|---:|---:|
| Ramsey, halves | 235 | 96.7 | 8.75 M → 6.82 M |
| 999985999949 is composite | 443 | 203 | 17.1 M → 14.1 M |
| primes, halves | 520 | 447 | 40.1 M → 32.0 M |
| Collatz, halves | 225 | 200 | 24.3 M → 19.5 M |
| 1000000009 is a sum of two squares | 118 | 103 | 8.47 M → 7.75 M |
| lean4lean, `Nat.add_comm` | 307 | 91.4 | 5.17 M → 3.33 M |

The sort and gcd are as they were (155 and 63.0 ms).

**6. lean4lean.**

- **Speed:** as it is written, Massimult runs lean4lean 50× slower than Lean's C++ kernel on
  one worker (164× on 18.12.). lean4lean compiled natively is 1.33× slower than the C++
  kernel.
- **Workers, as written:** more workers make it 6–33 % slower (`Nat.add_comm` 91.4 ms on
  one worker, 100–107 ms with workers; 1.5–1.7× slower on 18.12.). Checking is one fold over
  the declarations, and its work/span is 3.1–4.4.
- **Each declaration for itself:** the six rows that add the declarations without their
  checks and then check each one in its own environment are the first that gain from
  workers:

  | check | 1 worker ms | 8 workers ms | | work/span |
  |---|---:|---:|---:|---:|
  | `Nat.add_zero` | 24.7 | 16.9 | 1.5× | 14.9 |
  | `Nat.zero_add` | 35.1 | 22.6 | 1.6× | 16.2 |
  | `Nat.add_comm` | 96.0 | 46.2 | 2.1× | 18.0 |
  | `List.length_append` | 144 | 74.3 | 1.9× | 18.1 |
  | `List.append_assoc` | 76.1 | 55.6 | 1.4× | 17.0 |
  | `Nat.zero_add` with `rfl` (must fail) | 38.1 | 24.3 | 1.6× | 17.7 |

  At 8 workers this is 32× slower than the C++ kernel. More than 8 workers add nothing
  (`Nat.add_comm` 52–56 ms at 16–64). Two things bound it. A few declarations hold most of
  the work: of the 37 of `Nat.add_comm`, two proofs hold 56 % of the checks' rewrites, which
  allows 2.9× at most. And one proof's check is a chain of dependent steps, which the
  machine hands from worker to worker when others have no work.
- **Its profile is that of the other rows** (`lean`), since 19.12.
- **Correctness:** all fifteen checks give native Lean's answer, the three rejections
  included.
