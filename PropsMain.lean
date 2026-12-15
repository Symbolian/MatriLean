import Props
open Props

/-- Lean's own compiled code (what `native_decide` runs): each property's value and wall
time in ms, best of 3. The sizes come from the command line (`props k` multiplies the
measured sizes by k; default 1), so the compiler cannot evaluate them ahead of time. -/
def time (name : String) (f : Unit → IO String) : IO Unit := do
  let mut best := 0
  let mut v := ""
  for i in [0:3] do
    let t0 ← IO.monoNanosNow
    v ← f ()
    let t1 ← IO.monoNanosNow
    if i == 0 || t1 - t0 < best then best := t1 - t0
  IO.println s!"{name} {v} {best.toFloat / 1e6}"

def main (args : List String) : IO Unit := do
  -- `props collatz n` / `props ramsey m`: one instance, for scale.sh
  match args with
  | ["collatz", n] => time "CollatzList" fun _ => pure (toString (collatzList n.toNat!)); return
  | ["ramsey", m] => time "RamseyList" fun _ => pure (toString (ramseyList m.toNat!)); return
  | _ => pure ()
  let k := (args.head? >>= String.toNat?).getD 1
  time "CollatzList" fun _ => pure (toString (collatzList (20000 * k)))
  time "CollatzDC" fun _ => pure (toString (collatzDC (20000 * k)))
  time "RamseyList" fun _ => pure (toString (ramseyList (2 ^ 15 * k)))
  time "RamseyDC" fun _ => pure (toString (ramseyDC (2 ^ 15 * k)))
  time "PrimesList" fun _ => pure (toString (primesList (100000 * k)))
  time "PrimesDC" fun _ => pure (toString (primesDC (100000 * k)))
  time "Sort" fun _ => pure (toString (sortsAgree (3000 * k)))
  time "GcdList" fun _ => pure (toString (gcdList (300 * k)))
  time "GcdDC" fun _ => pure (toString (gcdDC (300 * k)))
