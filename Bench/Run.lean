import Bench.Rows
import Bench.Data

/-! `leanbench run`: every row on every system, one record a cell, appended as it is done (a
rerun skips the cells already in the file). -/

open Lean

namespace Bench

structure Config where
  root : String                 -- this repository
  massimult : String            -- the Massimult checkout: the client
  endpoint : Option String := none  -- $MATRIMA_HOME: the endpoint of this machine
  out : String
  runs : Nat := 3
  warmup : Nat := 1
  workers : List Nat := [1, 8, 16, 32, 64]
  kernelLimitS : Nat := 300
  kernelRuns : Nat := 1
  timeoutS : Nat := 1800
  memLimitMb : Nat := 40960
  rows : List String := []      -- empty: all
  groups : List String := []
  systems : List String := []   -- system names or prefixes (matrima, lean-kernel, …)
  span : Bool := true
  redo : Bool := false
  note : Option String := none
  cpuOrder : List Nat := []
  systemd : Bool := true

def Config.lm (c : Config) : String := c.massimult ++ "/build/exec/LambdaMachine"

def Config.cpus (c : Config) (n : Nat) : String :=
  let l := if c.cpuOrder.isEmpty then List.range (max n 1) else c.cpuOrder.take (max n 1)
  ",".intercalate (l.map toString)

def Config.unit (c : Config) (extra : List (String × String) := []) : UnitCfg :=
  { systemd := c.systemd, memLimitMb := c.memLimitMb, env := extra }

/-- The systems of a row, in the report's order. -/
def systemsOf (c : Config) (r : Row) : List String :=
  if r.group == "kernel" then
    (if r.l4l.isSome then ["lean4lean", "lean-cpp-kernel"] else []) ++
    c.workers.map (s!"matrima-{·}")
  else
    (if r.native.isSome then ["lean-compiled"] else []) ++
    (if r.kernelProp.isSome then ["lean-kernel"] else []) ++
    c.workers.map (s!"matrima-{·}") ++ c.workers.map (s!"matrima-autopar-{·}")

def wanted (sel : List String) (x : String) : Bool :=
  sel.isEmpty || sel.any fun s => x == s || (x.startsWith (s ++ "-") && !(s == "matrima" && x.startsWith "matrima-autopar"))

/-- The base environment of a unit: a user unit starts from the user manager's, not ours. -/
def baseEnv : IO (List (String × String)) := do
  let mut e := []
  for k in ["PATH", "HOME", "LANG", "ELAN_HOME", "LEAN_PATH", "MATRIMA_HOME", "MATRIMA_ENDPOINT",
      "MATRIMA_REMOTE", "MATRIMA_REMOTE_HOME", "MATRIMA_REMOTE_SSH", "TMPDIR"] do
    if let some v ← IO.getEnv k then e := e ++ [(k, v)]
  return e

/-! ### Cells -/

def stripPrompt (l : String) : String :=
  -- the client's prompt, `File.lbs> `, may precede a line
  match l.splitOn ".lbs> " with
  | [] => l
  | parts => parts.getLast!

def failNote (out : String) : String :=
  let ls := (out.splitOn "\n").map (fun l => (stripPrompt l).trim)
  let e := ls.find? fun l => l.startsWith "error" || (l.splitOn "Error").length > 1 || l.startsWith "uncaught"
  (e.getD (ls.reverse.find? (!·.isEmpty) |>.getD "no output")).take 160 |>.copy

def statusOf (u : UnitResult) (limitS : Nat) : Option (String × String) :=
  if u.oom then some ("memory_limit", s!"past {u.peakKb.getD 0 / 1024} MB")
  else if u.rc == 124 then some ("timeout", s!"> {limitS} s")
  else none

def matrimaCell (c : Config) (env : List (String × String)) (r : Row) (w : Nat) (profile : String)
    (sys : String) : IO Cell := do
  let n := c.warmup + c.runs
  let cpus := c.cpus w
  let feed := String.join (List.replicate n ":e\\n")
  let script := s!"printf '{feed}' | timeout {c.timeoutS} taskset -c {cpus} {shq c.lm} -l {shq (c.massimult ++ "/")} " ++
    s!"-n Matrima --threads {w} --profile {profile} {shq r.file}"
  let u ← runUnit (c.unit (env ++ [("MATRIMA_AFFINITY", cpus)])) c.root script (limitS := c.timeoutS)
  let base : Cell := { row := r.id, group := r.group, title := r.title, size := r.size, system := sys,
                       file := r.file, status := "ok", peakKb := u.peakKb, profile := some profile, workers := some w }
  if let some (st, note) := statusOf u c.timeoutS then return { base with status := st, note := some note }
  let ls := (u.out.splitOn "\n").map fun l => (stripPrompt l).trim
  let times := ls.filterMap fun l =>
    if l.startsWith "Execution time" then
      ((l.splitOn ":").getD 1 "").trim.splitOn " " |>.head? |>.bind (parseScaled ·) else none
  let values := ls.filter fun l => !l.isEmpty && (l.toInt?).isSome
  let rw := ls.findSome? fun l =>
    if l.startsWith "Rewrites" && !l.startsWith "Rewrites per" then parseScaled ((l.splitOn ":").getD 1 "") else none
  let cell := { base with runsMs := (times.drop c.warmup).toArray, value := values.head?, work := rw,
                          workUnit := rw.map fun _ => "rewrites" }
  if times.length < n then
    return { cell with status := "failed", note := some (failNote u.out) }
  if values.any (· != r.expected) then
    return { cell with status := "value_mismatch", note := some s!"{values} against {r.expected}" }
  return cell

/-- One process a run (`cmd` prints `value ms`), a warm-up first. -/
def processCell (c : Config) (env : List (String × String)) (r : Row) (sys : String) (cwd : String)
    (cmd : String) (runs warmup limitS : Nat) : IO Cell := do
  let base : Cell := { row := r.id, group := r.group, title := r.title, size := r.size, system := sys,
                       file := r.file, status := "ok", workers := some 1 }
  let mut times : Array Float := #[]
  let mut peak : Nat := 0
  let mut value : Option String := none
  for i in List.range (warmup + runs) do
    let u ← runUnit (c.unit env) cwd s!"timeout {limitS} taskset -c {c.cpus 1} {cmd}" (limitS := limitS)
    peak := max peak (u.peakKb.getD 0)
    if let some (st, note) := statusOf u limitS then
      return { base with status := st, note := some note, peakKb := some peak, runsMs := times }
    let last := ((u.out.splitOn "\n").map (·.trim)).filter (!·.isEmpty) |>.getLast?
    match last.map (·.splitOn " ") with
    | some [v, ms] =>
      match parseScaled ms with
      | some t =>
        value := some v
        if v != r.expected then
          return { base with status := "value_mismatch", note := some s!"{v} against {r.expected}",
                             value, peakKb := some peak }
        if i >= warmup then times := times.push t
      | none => return { base with status := "failed", note := some (failNote u.out), peakKb := some peak }
    | _ => return { base with status := "failed", note := some (failNote u.out), peakKb := some peak }
  return { base with runsMs := times, value, peakKb := some peak }

def kernelFile (c : Config) (r : Row) (prop : String) : IO String := do
  let path := s!"{c.root}/out/bench/K_{r.id}.lean"
  IO.FS.writeFile path <| "import Props\nimport Searches\nopen Props\n" ++
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option profiler true in\nset_option profiler.threshold 0 in\n" ++
    s!"theorem t : {prop} := by decide +kernel\n"
  return s!"out/bench/K_{r.id}.lean"

/-- Lean's kernel: the profiler's `type checking` time of `decide +kernel` (no warm-up). -/
def kernelCell (c : Config) (env : List (String × String)) (r : Row) (prop : String) : IO Cell := do
  let f ← kernelFile c r prop
  let base : Cell := { row := r.id, group := r.group, title := r.title, size := r.size, system := "lean-kernel",
                       file := f, status := "ok", workers := some 1 }
  let mut times : Array Float := #[]
  let mut peak := 0
  for _ in List.range c.kernelRuns do
    let u ← runUnit (c.unit env) c.root s!"timeout {c.kernelLimitS} taskset -c {c.cpus 1} lake env lean {f}"
      (limitS := c.kernelLimitS)
    peak := max peak (u.peakKb.getD 0)
    if let some (st, note) := statusOf u c.kernelLimitS then
      return { base with status := st, note := some note, peakKb := some peak }
    let ls := (u.out.splitOn "\n").map (·.trim)
    if let some e := ls.find? (fun l => (l.splitOn "error").length > 1) then
      let e := match e.splitOn "error: " with | _ :: m :: _ => m | _ => e
      return { base with status := "failed", note := some (e.take 160).copy, peakKb := some peak }
    let ms := ls.findSome? fun l =>
      if l.startsWith "type checking " then
        let v := (l.drop 14).copy.trim
        if v.endsWith "ms" then parseScaled (v.dropRight 2)
        else if v.endsWith "s" then (parseScaled (v.dropRight 1)).map (· * 1000)
        else none
      else none
    match ms with
    | some t => times := times.push t
    | none => return { base with status := "failed", note := some ("no type checking time: " ++ failNote u.out),
                                 peakKb := some peak }
  return { base with runsMs := times, value := some r.expected, peakKb := some peak }

/-- Work and span of a program: the figures of the endpoint's tool `bin/matrima-span`, which
prints `work span parallelism rewrites`. An endpoint without the tool has no such figures. -/
def spanOf (c : Config) (env : List (String × String)) (r : Row) (profile : String) : IO (Option Span) := do
  let some home := c.endpoint | return none
  let tool := home ++ "/bin/matrima-span"
  unless ← System.FilePath.pathExists tool do return none
  let script := s!"timeout {c.timeoutS} {shq tool} {shq r.file} {profile}"
  let u ← runUnit (c.unit env) c.root script (limitS := c.timeoutS)
  let last := ((u.out.splitOn "\n").map (·.trim)).filter (!·.isEmpty) |>.getLast?
  return do
    match (← last).splitOn " " with
    | work :: span :: par :: rest =>
      some { row := r.id, work := ← work.toNat?, span := ← span.toNat?, parallelism := ← parseScaled par,
             rewrites := rest.head?.bind (·.toNat?) |>.map (·.toFloat), profile := some profile }
    | _ => none

/-! ### Preparation -/

def run (cmd : String) (args : Array String) (cwd : String) (env : Array (String × Option String) := #[]) :
    IO (UInt32 × String) := do
  let o ← IO.Process.output { cmd, args, cwd := some cwd, env }
  return (o.exitCode, o.stdout ++ o.stderr)

/-- The `.lbs` programs: the exports of the decided rows, and lean4lean's when it is built. -/
def prepare (c : Config) (rows : List Row) : IO (List String) := do
  IO.FS.createDirAll s!"{c.root}/out/bench"
  let decided := rows.filter (·.group != "kernel")
  let mut src := "import LeanLB\nimport Props\nimport Searches\nopen Props\n\n"
  for r in decided do
    let ty := if r.group == "search" then "Nat" else "Bool"
    src := src ++ s!"def bench_{r.id} : {ty} := {r.expr}\n#lbs_export bench_{r.id} \"{r.file}\"\n"
  let mut problems := []
  unless decided.isEmpty do
    IO.FS.writeFile s!"{c.root}/out/bench/Export.lean" src
    let (rc, out) ← run "lake" #["env", "lean", "out/bench/Export.lean"] c.root
    if rc != 0 then problems := problems ++ [s!"the exports failed: {(out.take 400).copy}"]
  if rows.any (·.group == "kernel") then
    let v := s!"{c.root}/vendor/lean4lean"
    if ← System.FilePath.pathExists s!"{v}/.lake/build/lib" then
      IO.FS.writeFile s!"{v}/L4LBench.lean" (← IO.FS.readFile s!"{c.root}/lean4lean/L4LBench.lean")
      let (rc, out) ← run "lake" #["build", "l4lbench"] v
      if rc != 0 then problems := problems ++ [s!"l4lbench did not build: {(out.take 400).copy}"]
      let lp := trimS (← capture "lake" #["env", "printenv", "LEAN_PATH"] (some v))
      let env := #[("LEAN_PATH", some s!"{lp}:{c.root}/.lake/build/lib/lean")]
      for ex in ["examples/L4LReal.lean", "examples/L4LProbe.lean"] do
        let (rc, out) ← run "lean" #[ex] c.root env
        if rc != 0 then problems := problems ++ [s!"{ex} failed: {(out.take 400).copy}"]
    else problems := problems ++ ["vendor/lean4lean is not built (README, C2): the kernel rows are not run"]
  return problems

/-! ### The meta record -/

def metaJson (c : Config) : IO Json := do
  let date ← sh "date '+%Y-%m-%d %H:%M'"
  let commit ← capture "git" #["rev-parse", "HEAD"] (some c.root)
  let dirty := !(← capture "git" #["status", "--porcelain"] (some c.root)).isEmpty
  let mcommit ← capture "git" #["rev-parse", "HEAD"] (some c.massimult)
  let mdirty := !(← capture "git" #["status", "--porcelain", "--untracked-files=no"] (some c.massimult)).isEmpty
  let cpu ← sh "lscpu | sed -n 's/^Model name: *//p' | head -1"
  let lean ← capture "lean" #["--version"] (some c.root)
  -- the endpoint that was measured: its job runner's program, by a digest
  let job := (c.endpoint.map (· ++ "/build/exec/matrima-job_app/matrima-job.so")).getD "matrima-job"
  let server ← sh s!"sha256sum {shq job} 2>/dev/null | cut -c1-16"
  let compiler := ""
  return Json.mkObj ([("kind", toJson ("meta")), ("date", toJson (date)), ("commit", toJson (commit)), ("dirty", toJson (dirty)),
    ("massimult_commit", toJson (mcommit)), ("massimult_dirty", toJson (mdirty)), ("cpu", toJson (cpu)),
    ("nproc", toJson (← sh "nproc").toNat?), ("lean", toJson (lean)), ("server_sha256", toJson (server)),
    ("server_compiler", toJson (compiler)),
    ("profile_written", toJson (profileWritten)), ("profile_autopar", toJson (profileAutoPar)), ("profile_kernel", toJson (profileKernel)),
    ("runs", toJson (c.runs)), ("warmup", toJson (c.warmup)), ("workers", toJson c.workers),
    ("kernel_limit_s", toJson (c.kernelLimitS)), ("kernel_runs", toJson (c.kernelRuns)), ("timeout_s", toJson (c.timeoutS)),
    ("memory_limit_mb", toJson (c.memLimitMb)), ("systemd", toJson (c.systemd)),
    ("cpu_order", ",".intercalate (c.cpuOrder.map toString))] ++ optJ "note" c.note)

/-! ### The run -/

def runAll (c : Config) : IO UInt32 := do
  let rows := allRows.filter fun r =>
    (c.rows.isEmpty || c.rows.contains r.id) && (c.groups.isEmpty || c.groups.contains r.group)
  let env ← baseEnv
  IO.println s!"leanbench: {rows.length} rows into {c.out}"
  for p in ← prepare c rows do IO.eprintln s!"leanbench: {p}"
  let haveVendor ← System.FilePath.pathExists s!"{c.root}/vendor/lean4lean/.lake/build/bin/l4lbench"
  let recs ← readRecords c.out
  if recs.metaJ.isNull then appendLine c.out (← metaJson c)
  for r in rows do
    let fileOk ← System.FilePath.pathExists s!"{c.root}/{r.file}"
    for sys in (systemsOf c r).filter (wanted c.systems) do
      if !c.redo && (recs.cell? r.id sys).isSome then continue
      let t0 ← IO.monoMsNow
      let cell ← match sys with
        | "lean-compiled" =>
          processCell c env r sys c.root s!".lake/build/bin/leanbench native {r.id} {r.size}" c.runs c.warmup c.timeoutS
        | "lean-kernel" => kernelCell c env r (r.kernelProp.getD "")
        | "lean4lean" | "lean-cpp-kernel" =>
          if !haveVendor then
            pure { row := r.id, group := r.group, title := r.title, size := r.size, system := sys, file := "",
                   status := "not_run", note := some "vendor/lean4lean not built" }
          else
            processCell c env r sys s!"{c.root}/vendor/lean4lean"
              s!".lake/build/bin/l4lbench run {r.l4l.getD ""} {if sys == "lean4lean" then "l4l" else "cpp"}"
              c.runs c.warmup c.timeoutS
        | _ =>
          let ap := sys.startsWith "matrima-autopar-"
          let w := ((sys.splitOn "-").getLast!).toNat!
          if !fileOk then
            pure { row := r.id, group := r.group, title := r.title, size := r.size, system := sys, file := r.file,
                   status := "not_run", note := some "no .lbs program" }
          else matrimaCell c env r w (if r.group == "kernel" then profileKernel else if ap then profileAutoPar else profileWritten) sys
      appendLine c.out cell.toJson
      let t1 ← IO.monoMsNow
      let med := (median cell.runsMs).map (fmtMs ",") |>.getD "–"
      IO.println s!"{r.id} {sys}: {cell.status} {med} ms{(cell.note.map (" — " ++ ·)).getD ""} ({(t1 - t0) / 1000} s)"
      (← IO.getStdout).flush
    if c.span && fileOk && (c.redo || (recs.span? r.id).isNone) && wanted c.systems "span" then
      let profile := if r.group == "kernel" then profileKernel else profileAutoPar
      match ← spanOf c env r profile with
      | some s =>
        appendLine c.out s.toJson
        IO.println s!"{r.id} span: work {s.work}, span {s.span}, work/span {fmtMs "," s.parallelism}"
        (← IO.getStdout).flush
      | none => IO.println s!"{r.id} span: no figures (they need an endpoint with bin/matrima-span)"
  return 0

end Bench
