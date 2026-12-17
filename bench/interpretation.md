Of the run `bench_20261217_161607` on the Threadripper (32 cores, 64 threads). "Massimult W" is
the program as written at W workers, "auto-par" the same through the pass.

**1. Against Lean's compiled code.** On one worker Massimult is 64× slower on the properties,
231× on the scale rows and 57× on the searches (geometric means). With the auto-par pass at 32
or 64 workers the gap shrinks to 19×, 31× and 5×. Three rows are faster than compiled Lean:

| row | Lean compiled ms | Massimult ms |
|---|---:|---:|
| gcd·lcm, a, b < 300, list | 10.9 | 2.96 (64 auto-par): 3.7× faster |
| gcd·lcm, a, b < 1000, row leaves | 127 | 43.6 (64 auto-par): 2.9× faster |
| 999985999949 is composite | 24.7 | 15.6 (64): 1.6× faster |

**2. Against Lean's kernel.** With the heartbeat limit off (`maxHeartbeats 0`), the kernel
finishes every property within the 300 s limit except two:

- the sort, which it cannot reduce;
- the divisor search, which stops at its recursion limit after 32 s.

The kernel takes 120–180 s on Collatz and primes, 13–15 s on Ramsey, and 3.6 s and 7.6 s
on gcd. Massimult is faster on every one of them:

- **one worker:** 221× on Collatz (list), 168× on primes (list), 24× on Ramsey (list), 58× on
  gcd (list);
- **best column:** 2,390× on Collatz (list) and 5,140× on primes (halves).

On the scale rows the factor grows with the size, as on the M3: Collatz 114× at n = 250 and
201× at n = 4000 on one worker.

In a first attempt the kernel stopped at its default heartbeat limit on Collatz ("(kernel)
deterministic timeout"); the timings in this file are with the limit off. The README's
earlier "> 180 s" (M3) and these times are therefore not the same measurement. Its 123 s
for gcd by halves against 7.6 s here was not investigated.

**3. Where the workers pay.**

- **Auto-par on the list forms:** Collatz from 543 to 50 ms (32 workers, 10.8×), gcd from 63
  to 3.0 ms (64 workers, 21×).
- **Searches combined by `max`:** 21× (two squares) and 30× (divisor) at 64 workers; R(3,3) > 5
  is too small (4.5 ms on one worker).
- **Primes by halves (combined by `+`):** from 1,047 to 35 ms, 30×.

Beyond 32 workers, onto the SMT siblings, little is gained: on the properties the geometric
mean is 19.5× slower at 32 auto-par and 19.4× at 64.

**4. Where they do not.** The halves combined by `&&` stay nearly flat, although the oracle
gives them work/span between 6,610 and 42,304:

| row | 1 worker ms | 64 workers ms |
|---|---:|---:|
| Collatz, halves | 556 | 253 (2.2×, already at 8 workers) |
| Ramsey, halves | 562 | 410 |
| gcd, halves | 109 | 112 |

Their leaves are one property check of about 80 to a few hundred rewrites, too fine a grain
(README, finding 5). Without the pass, the list forms run sequentially and more workers cost
time:

- Collatz from 543 to 810 ms at 8 workers;
- Ramsey from 553 to 890 ms;
- the sort from 156 to 176–184 ms.

**5. Auto-par runs on Ramsey (list) do not repeat: each run is one of two times.** At every
count from 8 workers up, a run takes either 53–113 ms (parallel) or 826–1,077 ms, which is
about the as-written time. The medians therefore jump: 113 ms at 8 workers, 1,039 ms at 32,
980 ms at 64. The same happens with 16,384 colourings at 8, 16 and 64 workers (40–50 ms or
236–310 ms). No other row splits like this, though some auto-par cells at many workers spread
widely (Collatz, list, at 64 workers: 54–89 ms). This is a question for the net machine's
scheduler and was not investigated here.

**6. lean4lean.**

- **Speed:** Massimult runs lean4lean 167× slower than Lean's C++ kernel on one worker.
  lean4lean compiled natively is 1.32× slower than the C++ kernel.
- **Workers:** more workers make Massimult 1.4–1.6× slower. Its work/span is only 12–21,
  since checking is one fold over the declarations.
- **Correctness:** all nine checks give native Lean's answer, both rejections included.
