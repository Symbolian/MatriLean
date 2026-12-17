import Lean.Data.Json

/-! Shell, processes and number formatting for the benchmark. -/

/-- Removed from Lean 4.36's core (it returns slices now): the string forms used here. -/
def String.trim (s : String) : String := s.trimAscii.copy
def String.dropRight (s : String) (n : Nat) : String := (s.dropEnd n).copy

namespace Bench

def shq (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"

def trimS (s : String) : String := s.trimAscii.copy

/-- Run a program; its stdout, trimmed (empty on failure). -/
def capture (cmd : String) (args : Array String) (cwd : Option String := none) : IO String := do
  try
    let o ← IO.Process.output { cmd := cmd, args := args, cwd := cwd }
    return trimS o.stdout
  catch _ => return ""

def sh (script : String) (cwd : Option String := none) : IO String :=
  capture "sh" #["-c", script] cwd

structure UnitResult where
  out : String
  rc : Int
  peakKb : Option Nat
  oom : Bool
  wallMs : Float

structure UnitCfg where
  systemd : Bool
  memLimitMb : Nat
  env : List (String × String)

/-- The value after `@@key ` in the output. -/
def marker (out : String) (key : String) : Option String :=
  (out.splitOn "\n").findSome? fun l =>
    if l.startsWith ("@@" ++ key ++ " ") then some (trimS (l.drop (key.length + 3)).copy) else none

/-- `script` in a transient systemd unit (its cgroup holds every process the script starts): the
output, the script's exit code, the cgroup's peak memory and whether the OOM killer fired. -/
def runUnit (u : UnitCfg) (cwd : String) (script : String) (extraEnv : List (String × String) := [])
    (limitS : Nat := 3600) : IO UnitResult := do
  let wrapped := s!"( {script} ) 2>&1; rc=$?; g=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); " ++
    "echo \"@@rc $rc\"; echo \"@@peak $(cat $g/memory.peak 2>/dev/null)\"; " ++
    "echo \"@@oom $(awk '$1==\"oom_kill\"{print $2}' $g/memory.events 2>/dev/null)\""
  let env := u.env ++ extraEnv
  let (cmd, args) :=
    if u.systemd then
      ("systemd-run", #["--user", "--quiet", "--wait", "--pipe", "--collect",
        s!"--working-directory={cwd}", "-p", "MemoryAccounting=yes", "-p", s!"MemoryMax={u.memLimitMb}M",
        "-p", "MemorySwapMax=0", "-p", s!"RuntimeMaxSec={limitS + 300}", "-p", "KillSignal=SIGKILL"] ++
        (env.map fun (k, v) => s!"--setenv={k}={v}").toArray ++ #["sh", "-c", wrapped])
    else ("sh", #["-c", wrapped])
  let t0 ← IO.monoNanosNow
  let penv : Array (String × Option String) := if u.systemd then #[] else (env.map fun (k, v) => (k, some v)).toArray
  let o ← IO.Process.output { cmd := cmd, args := args, cwd := some cwd, env := penv }
  let t1 ← IO.monoNanosNow
  let out := o.stdout ++ o.stderr
  let rc := ((marker out "rc").bind String.toInt?).getD (Int.ofNat o.exitCode.toNat)
  let peak := (marker out "peak").bind String.toNat? |>.map (· / 1024)
  let oom := ((marker out "oom").bind String.toNat?).getD 0 > 0
  let body := String.intercalate "\n" ((out.splitOn "\n").filter (fun l => !l.startsWith "@@"))
  return { out := body, rc, peakKb := peak, oom, wallMs := (t1 - t0).toFloat / 1.0e6 }

/-! ### Numbers -/

def pow10 (d : Nat) : Nat := 10 ^ d

/-- Digits grouped by `sep` in threes from the right. -/
def group3 (sep : String) (digits : String) : String :=
  let rec go : List Char → String
    | [] => ""
    | c :: cs => c.toString ++ (if cs.length > 0 && cs.length % 3 == 0 then sep else "") ++ go cs
  go digits.toList

/-- `x` with `d` decimals, the integer part grouped by `sep` in threes. -/
def fixed (sep : String) (d : Nat) (x : Float) : String :=
  let neg := x < 0
  let a := if neg then -x else x
  let r := (a * (pow10 d).toFloat).round.toUInt64.toNat
  let ip := r / pow10 d
  let fp := r % pow10 d
  let grouped := group3 sep (toString ip)
  let frac := if d == 0 then "" else
    let f := toString fp
    "." ++ String.ofList (List.replicate (d - f.length) '0') ++ f
  (if neg then "-" else "") ++ grouped ++ frac

/-- Three significant figures, as the cross report shows a time: 1,131 · 48.4 · 0.55. -/
def fmtMs (sep : String) (x : Float) : String :=
  if x >= 100 then fixed sep 0 x
  else if x >= 10 then fixed sep 1 x
  else if x >= 1 then fixed sep 2 x
  else fixed sep 3 x

def fmtInt (sep : String) (n : Nat) : String := fixed sep 0 n.toFloat

def median (xs : Array Float) : Option Float :=
  if xs.isEmpty then none else
    let s := xs.qsort (· < ·)
    let n := s.size
    some (if n % 2 == 1 then s[n / 2]! else (s[n / 2 - 1]! + s[n / 2]!) / 2)

def minF (xs : Array Float) : Option Float := xs.foldl (fun m x => some (match m with | none => x | some y => min x y)) none
def maxF (xs : Array Float) : Option Float := xs.foldl (fun m x => some (match m with | none => x | some y => max x y)) none

/-- "5.591735 M" → 5591735. -/
def parseScaled (s : String) : Option Float :=
  match (trimS s).splitOn " " with
  | [n] => parseFloat n
  | [n, u] => (parseFloat n).map fun v =>
      v * (match u with | "K" => 1e3 | "M" => 1e6 | "B" => 1e9 | "G" => 1e9 | _ => 1)
  | _ => none
where
  parseFloat (n : String) : Option Float :=
    match n.splitOn "." with
    | [i] => i.toNat?.map (·.toFloat)
    | [i, f] => do
        let a ← i.toNat?
        let b ← f.toNat?
        some (a.toFloat + b.toFloat / (pow10 f.length).toFloat)
    | _ => none

end Bench
