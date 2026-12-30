import Bench.Run
import Bench.Report

/-! `leanbench`: the MatriLean benchmark (README.md, Benchmark).

  leanbench run [options]                    every row on every system, into a JSON-lines file
  leanbench report FILE.jsonl [--html P] [--md P] [--interpretation P]
  leanbench native ROW SIZE                  one row as Lean's compiled code: `value ms`
-/

open Bench

def usage : String :=
  "usage: leanbench run [--out F] [--runs N] [--warmup N] [--workers \"1 8 16 32 64\"] [--rows A,B]\n" ++
  "                     [--groups props,scale,search,kernel] [--systems lean-compiled,lean-kernel,lean4lean,\n" ++
  "                     lean-cpp-kernel,matrima,matrima-autopar,span] [--kernel-limit S] [--kernel-runs N]\n" ++
  "                     [--timeout S] [--mem-limit-mb M] [--no-span] [--redo] [--no-systemd] [--note TEXT]\n" ++
  "       leanbench report FILE.jsonl [--html P] [--md P] [--interpretation P]\n" ++
  "       leanbench native ROW SIZE\n" ++
  "MASSIMULT_ROOT names the Massimult checkout with the client (default ..); MATRIMA_HOME the endpoint\n" ++
  "of this machine (else matrima-job on the search path); MATRIMA_CPU_ORDER the CPUs in the order\n" ++
  "workers take them (default: what the endpoint's bin/matrima-cpu-order prints, else 0, 1, 2, ...)."

def commas (s : String) : List String := (s.splitOn ",").map (·.trim) |>.filter (!·.isEmpty)

partial def parseRun (c : Config) : List String → Except String Config
  | [] => .ok c
  | "--out" :: v :: r => parseRun { c with out := v } r
  | "--runs" :: v :: r => parseRun { c with runs := v.toNat! } r
  | "--warmup" :: v :: r => parseRun { c with warmup := v.toNat! } r
  | "--workers" :: v :: r => parseRun { c with workers := (v.splitOn " ").filterMap (·.toNat?) } r
  | "--rows" :: v :: r => parseRun { c with rows := commas v } r
  | "--groups" :: v :: r => parseRun { c with groups := commas v } r
  | "--systems" :: v :: r => parseRun { c with systems := commas v } r
  | "--kernel-limit" :: v :: r => parseRun { c with kernelLimitS := v.toNat! } r
  | "--kernel-runs" :: v :: r => parseRun { c with kernelRuns := v.toNat! } r
  | "--timeout" :: v :: r => parseRun { c with timeoutS := v.toNat! } r
  | "--mem-limit-mb" :: v :: r => parseRun { c with memLimitMb := v.toNat! } r
  | "--note" :: v :: r => parseRun { c with note := some v } r
  | "--no-span" :: r => parseRun { c with span := false } r
  | "--redo" :: r => parseRun { c with redo := true } r
  | "--no-systemd" :: r => parseRun { c with systemd := false } r
  | a :: _ => .error s!"unknown option {a}"

def native (id : String) (size : Nat) : IO UInt32 := do
  match findRow id >>= (·.native) with
  | none => IO.eprintln s!"leanbench native: no native form of {id}"; return 1
  | some f =>
    let t0 ← IO.monoNanosNow
    let v ← IO.lazyPure fun _ => f size
    let t1 ← IO.monoNanosNow
    IO.println s!"{v} {(t1 - t0).toFloat / 1.0e6}"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "native" :: id :: size :: _ => native id size.toNat!
  | "report" :: file :: rest =>
    let rec opt (k : String) : List String → Option String
      | a :: v :: r => if a == k then some v else opt k (v :: r)
      | _ => none
    let base := if file.endsWith ".jsonl" then file.dropRight 6 else file
    report file ((opt "--html" rest).getD (base ++ ".html")) ((opt "--md" rest).getD (base ++ ".md"))
      (opt "--interpretation" rest)
  | "run" :: rest =>
    let root ← IO.currentDir
    let mroot := (← IO.getEnv "MASSIMULT_ROOT").getD ((root / "..").toString)
    let home ← IO.getEnv "MATRIMA_HOME"
    let date ← sh "date +%Y%m%d_%H%M%S"
    let cpuOrder ← match ← IO.getEnv "MATRIMA_CPU_ORDER" with
      | some s => pure (commas s |>.filterMap (·.toNat?))
      | none =>
        let o ← sh s!"{shq ((home.getD mroot) ++ "/bin/matrima-cpu-order")} 2>/dev/null"
        pure (commas o |>.filterMap (·.toNat?))
    let c0 : Config := { root := root.toString, massimult := mroot, endpoint := home, out := s!"bench/data/bench_{date}.jsonl", cpuOrder }
    match parseRun c0 rest with
    | .error e => IO.eprintln e; IO.eprintln usage; return 2
    | .ok c =>
      IO.FS.createDirAll "bench/data"
      let c := if c.out.startsWith "/" then c else { c with out := s!"{root}/{c.out}" }
      runAll c
  | _ => IO.eprintln usage; return 2
