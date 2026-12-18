Of the run `bench_20261218` on the Threadripper (32 cores, 64 threads). "Massimult W" is
the program as written at W workers, "auto-par" the same through the pass. The run before it
is `bench_20261217_161607`; the README (Benchmark) says what changed between the two.

**1. Against Lean's compiled code.** On one worker Massimult is 38× slower on the properties,
106× on the scale rows and 49× on the searches (geometric means; 64×, 231× and 57× on 17.12.).
With workers the gap shrinks to 1.9× on the properties (64, auto-par), 14× on the scale rows
(32, auto-par) and 4.3× on the searches (64). Four rows are faster than compiled Lean:

| row | Lean compiled ms | Massimult ms |
|---|---:|---:|
| gcd·lcm, a, b < 1000, row leaves | 129 | 28.7 (64): 4.5× faster |
| gcd·lcm, a, b < 300, list | 10.9 | 2.90 (64 auto-par): 3.8× faster |
| gcd·lcm, a, b < 300, halves | 11.8 | 3.40 (64): 3.5× faster |
| 999985999949 is composite | 25.2 | 14.4 (64): 1.8× faster |

**2. Against Lean's kernel.** With the heartbeat limit off (`maxHeartbeats 0`), the kernel
finishes every property within the 300 s limit except two:

- the sort, which it cannot reduce;
- the divisor search, which stops at its recursion limit.

The kernel takes 120–180 s on Collatz and primes, 13–15 s on Ramsey, and 3.6 s and 7.7 s
on gcd. Massimult is faster on every one of them:

- **one worker:** 538× on Collatz (list), 344× on primes (list), 58× on Ramsey (list), 58× on
  gcd (list);
- **best column:** 14,300× on Collatz (halves) and 10,200× on primes (halves).

On the scale rows the factor grows with the size: Collatz 269× at n = 250 and 492× at
n = 4000 on one worker, Ramsey 24× at 256 colourings and 55× at 16,384.

The kernel's times are with the limit off; with its default limit it stops on Collatz
("(kernel) deterministic timeout"). The README's "> 180 s" (M3) and these times are therefore
not the same measurement. Its 123 s there for gcd by halves against 7.7 s here was not
investigated.

**3. Where the workers pay.** On every property but the sort, in both forms, and on the two
larger searches:

| row | 1 worker ms | 64 workers ms | |
|---|---:|---:|---:|
| Collatz, list, auto-par | 222 | 8.69 | 26× |
| Collatz, halves | 225 | 8.56 | 26× |
| Ramsey, list, auto-par | 228 | 7.19 | 32× |
| Ramsey, halves | 235 | 7.25 | 32× |
| primes, list, auto-par | 510 | 18.8 | 27× |
| primes, halves | 520 | 17.7 | 29× |
| gcd, list, auto-par | 63.2 | 2.90 | 22× |
| gcd, halves | 81.9 | 3.40 | 24× |
| gcd, a, b < 1000, row leaves | 883 | 28.7 | 31× |
| 999985999949 is composite | 443 | 14.4 | 31× |
| 1000000009 is a sum of two squares | 118 | 5.43 | 22× |

- **A list form needs the pass.** As written it is one fold and runs on one worker at every
  count (Collatz 223–230 ms). With the pass it is as fast as the halves written by hand and
  does the same work: Collatz 24.29 M rewrites against 24.35 M.
- **Up to 32 workers** a doubling nearly halves the time (Collatz 29.9, 16.1 and 9.21 ms at
  8, 16 and 32).
- **From 32 to 64,** onto the SMT siblings, 6–17 % are gained.
- R(3,3) > 5 is too small (4.1 ms on one worker, 1.8 ms at 8).

On 17.12. the halves combined by `&&` stayed flat (Collatz 556 → 253 ms, Ramsey 562 → 410,
gcd 109 → 112), and the primes as a list had no parallel form at all (1,037 ms at every
count).

**4. Where they do not.**

- **The merge sort:** 157 ms on one worker, 155 ms at every count as written, 157–163 ms
  with the pass. Its work/span is 23.
- **gcd as a list, as written:** 5× at 8 workers and no more (12.8 ms; 11.8 ms at 64).
- **lean4lean** (6).

A program that stays sequential no longer loses time with workers. On 17.12. Collatz as a
list went from 543 to 810 ms at 8 workers, Ramsey from 553 to 890, the sort from 156 to
176–184. Now Collatz takes 223 and 229 ms, Ramsey 231 and 229.

**5. The runs repeat.** On 17.12. each auto-par run of Ramsey (list) at 8 workers and more
was one of two times, 53–113 ms or 826–1,077 ms. Now its three runs at 64 workers are 7.15,
7.19 and 7.24 ms, and no cell of the run splits in two.

**6. lean4lean.**

- **Speed:** Massimult runs lean4lean 164× slower than Lean's C++ kernel on one worker (167×
  on 17.12.). lean4lean compiled natively is 1.33× slower than the C++ kernel.
- **Workers:** more workers make Massimult 1.5–1.7× slower. Its work/span is only 8–15,
  since checking is one fold over the declarations.
- **Its mask is without the known case.** With that step `Nat.add_comm` takes 301 ms
  instead of 307 on one worker, but 524 instead of 466 at 8, and its work/span falls from
  14.9 to 4.1. One function carries the fall, the fold over the declarations: the step
  leaves the result of `addDecl` with one use. Why a result with two uses gives the
  shorter span was not investigated.
- **Correctness:** all nine checks give native Lean's answer, both rejections included.
