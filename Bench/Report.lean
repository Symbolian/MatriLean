import Bench.Rows
import Bench.Data

/-! `leanbench report`: a benchmark file as an HTML page with charts and as Markdown, in the
form of Massimult's cross-system report (`massimult-perf cross-report`). -/

open Lean

namespace Bench

/-! ### Systems -/

/-- `matrima-8` ↦ (false, 8), `matrima-autopar-8` ↦ (true, 8). -/
def netColumn (s : String) : Option (Bool × Nat) :=
  match s.splitOn "-" with
  | ["matrima", w] => w.toNat?.map (false, ·)
  | ["matrima", "autopar", w] => w.toNat?.map (true, ·)
  | _ => none

def displayName (s : String) : String :=
  match netColumn s with
  | some (false, w) => s!"Massimult {w}"
  | some (true, w) => s!"Massimult {w} auto-par"
  | none => match s with
    | "lean-compiled" => "Lean compiled"
    | "lean-kernel" => "Lean kernel"
    | "lean4lean" => "lean4lean compiled"
    | "lean-cpp-kernel" => "Lean C++ kernel"
    | _ => s

def describe (s : String) : String :=
  match netColumn s with
  | some (false, 1) => "the translated program as written on Massimult's combinator-net machine Matrima (matrima_comb_net), one worker; its work is the net's rewrites"
  | some (false, w) => s!"the same at {w} workers; the rewrite count does not depend on the workers, so only the time moves"
  | some (true, w) => s!"the program parallelised by the endpoint (profile {profileAutoPar}), {w} worker{if w == 1 then "" else "s"}: against Massimult {w} the pass's gain"
  | none => match s with
    | "lean-compiled" => "Lean's own compiled code (what native_decide runs), one process a run, the size given at run time; the baseline"
    | "lean-kernel" => "Lean's kernel deciding the statement alone (decide +kernel): the profiler's type checking time"
    | "lean4lean" => "lean4lean compiled natively, checking the same declarations"
    | "lean-cpp-kernel" => "Lean's C++ kernel (Kernel.Environment.addDeclCore) on the same declarations; the baseline of its group"
    | _ => s

def colorVar (s : String) : String :=
  match netColumn s with
  | some (false, 1) => "var(--s-m1)"
  | some (false, _) => "var(--s-mw)"
  | some (true, 1) => "var(--s-ap1)"
  | some (true, _) => "var(--s-ap)"
  | none => match s with
    | "lean-compiled" => "var(--s-lc)"
    | "lean-kernel" => "var(--s-lk)"
    | "lean4lean" => "var(--s-l4l)"
    | "lean-cpp-kernel" => "var(--s-cpp)"
    | _ => "var(--muted)"

/-- The report's order: Lean's systems, then the net's by workers, as written before auto-par. -/
def sysKey (s : String) : Nat :=
  match netColumn s with
  | some (false, w) => 1000 + w
  | some (true, w) => 100000 + w
  | none => match s with
    | "lean-compiled" => 0 | "lean-kernel" => 1 | "lean4lean" => 2 | "lean-cpp-kernel" => 3 | _ => 50

def statusText : String → String
  | "ok" => "ok"
  | "value_mismatch" => "value mismatch"
  | "timeout" => "timeout"
  | "memory_limit" => "memory limit"
  | "failed" => "failed"
  | "not_run" => "not run"
  | s => s

/-! ### Aggregates -/

structure Agg where
  cell : Cell
  med : Option Float
  min : Option Float
  max : Option Float

def Agg.ok (a : Agg) : Bool := a.cell.status == "ok" && a.med.isSome

def agg (c : Cell) : Agg := { cell := c, med := median c.runsMs, min := minF c.runsMs, max := maxF c.runsMs }

def esc (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;" |>.replace "'" "&#39;"

def orDash (f : Float → String) : Option Float → String
  | some v => f v
  | none => "–"

def fmtMB (sep : String) (kb : Option Nat) : String :=
  match kb with
  | some k => if k == 0 then "–" else fmtInt sep ((k + 512) / 1024)
  | none => "–"

def fmtWork (sep : String) (c : Cell) : String :=
  match c.work with
  | some w => fmtInt sep w.toUInt64.toNat ++ " rew."
  | none => "–"

def runsText (a : Agg) : String :=
  if a.cell.status == "ok" then s!"ok ({a.cell.runsMs.size} run{if a.cell.runsMs.size == 1 then "" else "s"})"
  else statusText a.cell.status ++ ((a.cell.note.map (": " ++ ·)).getD "")

def sizeLabel (n : Nat) : String := if n == 0 then "" else s!" · n = {fmtInt "," n}"

def spanText (s : Span) : String :=
  let how := match s.profile with | some p => s!"profile {p}" | none => s!"mask {s.mask}"
  s!"work/span {fmtMs "," s.parallelism} (the endpoint's oracle, {how}: work {fmtInt "," s.work} steps, span {fmtInt "," s.span})"

/-! ### SVG -/

def f1 (x : Float) : String := fixed "" 1 x

def svgText (x y : Float) (anchor cls s : String) : String :=
  s!"<text x=\"{f1 x}\" y=\"{f1 y}\" text-anchor=\"{anchor}\" class=\"{cls}\">{esc s}</text>"

def svgLine (x1 y1 x2 y2 : Float) (cls : String) : String :=
  s!"<line x1=\"{f1 x1}\" y1=\"{f1 y1}\" x2=\"{f1 x2}\" y2=\"{f1 y2}\" class=\"{cls}\"/>"

/-- A bar with a 4px rounded data end; `right`: the data end is on the right. -/
def bar (right : Bool) (x y w h : Float) (fill title : String) : String :=
  let w' := if w < 1 then 1 else w
  let r := if w' < 8 then w' / 2 else 4
  let s : Float := if right then 1 else -1
  let sweep := if right then "1" else "0"
  let d := s!"M{f1 x} {f1 y} h{f1 (s * (w' - r))} a{f1 r} {f1 r} 0 0 {sweep} {f1 (s * r)} {f1 r} v{f1 (h - 2 * r)} " ++
    s!"a{f1 r} {f1 r} 0 0 {sweep} {f1 (-(s * r))} {f1 r} h{f1 (-(s * (w' - r)))} z"
  s!"<path d=\"{d}\" fill=\"{fill}\"><title>{esc title}</title></path>"

def whisker (xa xb y : Float) : String :=
  svgLine xa y xb y "wh" ++ svgLine xa (y - 3) xa (y + 3) "wh" ++ svgLine xb (y - 3) xb (y + 3) "wh"

def textW (perChar : Float) (ss : List String) : Float :=
  perChar * (ss.foldl (fun (m : Nat) (s : String) => max m s.length) 0).toFloat

def log10 (x : Float) : Float := Float.log x / Float.log 10

def floorI (x : Float) : Int := if x >= 0 then x.floor.toUInt64.toNat else -((-x).ceil.toUInt64.toNat : Int)
def ceilI (x : Float) : Int := -(floorI (-x))

def decadeLabel (d : Int) : String :=
  if d < 0 then "0." ++ String.ofList (List.replicate ((-d).toNat - 1) '0') ++ "1 ms"
  else if d < 3 then fmtInt " " (10 ^ d.toNat) ++ " ms"
  else fmtInt " " (10 ^ (d.toNat - 3)) ++ " s"

def intRange (lo hi : Int) : List Int :=
  (List.range ((hi - lo).toNat + 1)).map fun (i : Nat) => lo + (i : Int)

/-- A row's panel: a log-axis bar for each system, whiskers from min to max. -/
def panelSvg (systems : List String) (aggOf : String → Option Agg) : String := Id.run do
  let labelW := max 60 (textW 6.9 (systems.map displayName))
  let x0 := labelW + 6
  let x1 := labelW + 228
  let width := labelW + 324
  let rowH : Float := 22
  let top : Float := 6
  let plotted := systems.filterMap fun s => (aggOf s).bind fun a => if a.ok then a.med else none
  let (lo, hi) := match plotted with
    | [] => ((0 : Int), (3 : Int))
    | v :: vs =>
      let mn := vs.foldl min v
      let mx := vs.foldl max v
      let lo := floorI (log10 mn)
      let hi0 := ceilI (log10 mx)
      (lo, if hi0 <= lo then lo + 1 else hi0)
  let xAt (v : Float) : Float := x0 + (v - Float.ofInt lo) / Float.ofInt (hi - lo) * (x1 - x0)
  let bottom := top + systems.length.toFloat * rowH
  let mut out := s!"<svg viewBox=\"0 0 {f1 width} {f1 (bottom + 22)}\" role=\"img\" aria-label=\"time per system\">"
  for d in intRange lo hi do
    let x := xAt (Float.ofInt d)
    out := out ++ svgLine x top x bottom "grid" ++ svgText x (bottom + 14) "middle" "tick" (decadeLabel d)
  let mut i := 0
  for s in systems do
    let y := top + i.toFloat * rowH
    out := out ++ svgText labelW (y + 15) "end" "lab" (displayName s)
    out := out ++ match aggOf s with
      | none => svgText (x0 + 2) (y + 15) "start" "mut" "not run"
      | some a =>
        if a.ok then
          let v := a.med.getD 1
          let xe := xAt (log10 v)
          let title := s!"{displayName s}: {fmtMs "," v} ms median of {a.cell.runsMs.size} runs ({orDash (fmtMs ",") a.min} – {orDash (fmtMs ",") a.max})"
          let wh := match a.min, a.max with
            | some mn, some mx => if mx > mn then whisker (xAt (log10 mn)) (xAt (log10 mx)) (y + 11) else ""
            | _, _ => ""
          let xv := max xe ((a.max.map fun mx => xAt (log10 mx)).getD xe)
          bar true x0 (y + 4) (xe - x0) 14 (colorVar s) title ++ wh ++ svgText (xv + 6) (y + 15) "start" "val" (fmtMs " " v ++ " ms")
        else svgText (x0 + 2) (y + 15) "start" "mut" (statusText a.cell.status ++ ((a.cell.note.map (" " ++ ·)).getD ""))
    i := i + 1
  return out ++ "</svg>"

/-! ### Overall speed -/

structure Speed where
  system : String
  geomean : Option Float
  count : Nat
  programs : Nat

/-- Each system against the baseline: the geometric mean of baseline time / system time over the
rows where both are ok. -/
def speeds (rows : List Row) (systems : List String) (baseline : String)
    (aggOf : String → String → Option Agg) : List Speed :=
  systems.map fun s =>
    let pairs := rows.filterMap fun r =>
      match aggOf r.id s, aggOf r.id baseline with
      | some a, some b => if a.ok && b.ok then some ((b.med.getD 1) / (a.med.getD 1)) else none
      | _, _ => none
    let programs := (rows.filter fun r => (aggOf r.id s).isSome && (aggOf r.id baseline).isSome).length
    let g := if pairs.isEmpty then none else
      some (Float.exp ((pairs.foldl (fun acc x => acc + Float.log x) 0) / pairs.length.toFloat))
    { system := s, geomean := g, count := pairs.length, programs }

def factor (f : Float) : String := if f < 10 then fixed "" 1 f else fmtInt " " (f + 0.5).toUInt64.toNat

def speedShort (baseline : String) (sp : Speed) (v : Float) : String :=
  if sp.system == baseline then "the baseline"
  else if v >= 0.95 && v < 1.05 then s!"level with {displayName baseline}"
  else if v >= 1 then factor v ++ "× quicker"
  else factor (1 / v) ++ "× slower"

def speedCount (sp : Speed) : String :=
  s!" · {sp.count}/{sp.programs}" ++ (if sp.count < sp.programs then " ⚠" else "")

def speedSvg (baseline : String) (sps : List Speed) : String := Id.run do
  let rowH : Float := 24
  let top : Float := 6
  let width : Float := 800
  let labelW := max 60 (textW 6.9 (sps.map (displayName ·.system)))
  let valW := 16 + textW 6.1 (sps.map fun sp => match sp.geomean with
    | some v => speedShort baseline sp v ++ speedCount sp
    | none => "no row in common with the baseline")
  let x0 := labelW + 12
  let x1 := width - valW
  let logs := sps.filterMap (·.geomean) |>.map log10
  -- a side ends at 2, 5, 10, 20, … times: the first of them past its extreme
  let nice : List (Nat × Float) := (List.range 7).flatMap fun d =>
    [1, 2, 5].map fun m => (m * 10 ^ d, d.toFloat + log10 m.toFloat)
  let endAt (e : Float) : Float := ((nice.find? fun t => t.2 >= e && t.1 > 1).map (·.2)).getD 6
  let hi := endAt (logs.foldl max 0)
  let lo := -(max 1 (endAt (-(logs.foldl min 0))))
  let xOf (v : Float) : Float := x0 + (v - lo) / (hi - lo) * (x1 - x0)
  let bottom := top + sps.length.toFloat * rowH
  let xRef := xOf 0
  let mut out := s!"<svg viewBox=\"0 0 {f1 width} {f1 (bottom + 22)}\" role=\"img\" aria-label=\"overall speed\">"
  for d in intRange (ceilI lo) (-1) do
    let x := xOf (Float.ofInt d)
    out := out ++ svgLine x top x bottom "grid" ++ svgText x (bottom + 14) "middle" "tick" (fmtInt " " (10 ^ (-d).toNat) ++ "× slower")
  for (m, l) in nice do
    if l <= hi && m != 1 then
      let x := xOf l
      out := out ++ svgLine x top x bottom "grid" ++
        (if l == hi then svgText x (bottom + 14) "start" "tick" (fmtInt " " m ++ "× quicker") else "")
  out := out ++ svgLine xRef top xRef bottom "ref" ++ svgText xRef (bottom + 14) "end" "tick" (displayName baseline)
  let mut i := 0
  for sp in sps do
    let y := top + i.toFloat * rowH
    out := out ++ svgText labelW (y + 16) "end" "lab" (displayName sp.system)
    out := out ++ match sp.geomean with
      | some v =>
        let xe := xOf (log10 v)
        bar (v >= 1) xRef (y + 5) (Float.abs (xe - xRef)) 14 (colorVar sp.system)
            s!"{displayName sp.system}: {speedShort baseline sp v} over {sp.count} of {sp.programs} rows" ++
          s!"<text x=\"{f1 (x1 + 10)}\" y=\"{f1 (y + 16)}\" class=\"val\">{esc (speedShort baseline sp v)}" ++
          s!"<tspan class=\"cnt\">{esc (speedCount sp)}</tspan></text>"
      | none => svgText (x1 + 10) (y + 16) "start" "mut" "no row in common with the baseline"
    i := i + 1
  return out ++ "</svg>"

def fmtSpeed (baseline : String) (v : Float) : String :=
  if v >= 0.95 && v < 1.05 then s!"level with {displayName baseline}"
  else if v >= 1 then fmtMs "," v ++ "× quicker"
  else fmtMs "," (1 / v) ++ "× slower"

/-! ### The page -/

def css : String :=
  "<style>" ++
  ":root{color-scheme:light;--bg:#f9f9f7;--surface:#fcfcfb;--ink:#0b0b0b;--ink2:#52514e;--muted:#898781;" ++
  "--grid:#e1e0d9;--axis:#a5a49c;--border:rgba(11,11,11,0.10);--bad:#d03b3b;" ++
  "--s-lc:#1baf7a;--s-lk:#eb6834;--s-l4l:#eda100;--s-cpp:#8d82e6;--s-m1:#0f9f9a;--s-mw:#0a6f6b;--s-ap1:#e34948;--s-ap:#c2185b}" ++
  "@media (prefers-color-scheme:dark){:root:not([data-theme=light]){color-scheme:dark;--bg:#0d0d0d;--surface:#1a1a19;" ++
  "--ink:#fff;--ink2:#c3c2b7;--muted:#898781;--grid:#2c2c2a;--axis:#5a5a55;--border:rgba(255,255,255,0.10);--bad:#e66767;" ++
  "--s-lc:#199e70;--s-lk:#d95926;--s-l4l:#c98500;--s-cpp:#8d82e6;--s-m1:#0f9f9a;--s-mw:#2a9d98;--s-ap1:#e66767;--s-ap:#d6417a}}" ++
  "body{margin:0;background:var(--bg);color:var(--ink);font:14px/1.45 system-ui,-apple-system,'Segoe UI',sans-serif}" ++
  ".wrap{max-width:1100px;margin:0 auto;padding-block:28px 48px;padding-inline:16px}" ++
  "h1{font-size:26px;margin:0 0 4px;letter-spacing:-0.01em;text-wrap:balance}" ++
  "h2{font-size:18px;margin:36px 0 10px}h3{font-size:14px;margin:0 0 6px;font-weight:600}" ++
  ".sub{color:var(--ink2);margin:0 0 18px}" ++
  ".card{background:var(--surface);border:1px solid var(--border);border-radius:10px;padding:14px 16px}" ++
  ".prov{display:grid;grid-template-columns:repeat(auto-fit,minmax(300px,1fr));gap:4px 24px}" ++
  ".prov div{display:flex;gap:12px;justify-content:space-between}.prov span:first-child{color:var(--muted);white-space:nowrap}" ++
  ".prov span:last-child{text-align:right}" ++
  ".prov div.wide{grid-column:1/-1;justify-content:flex-start}.prov div.wide span:last-child{text-align:left;text-wrap:pretty}" ++
  ".legend{display:grid;grid-template-columns:repeat(auto-fit,minmax(300px,1fr));gap:6px 18px;margin:12px 0 0}" ++
  ".legend div{display:flex;align-items:baseline;gap:8px}.legend small{color:var(--ink2)}" ++
  ".sw{width:11px;height:11px;border-radius:3px;display:inline-block;flex:none;position:relative;top:1px;margin-right:6px}" ++
  ".panels{display:grid;grid-template-columns:repeat(auto-fit,minmax(440px,1fr));gap:14px}" ++
  "svg{display:block;width:100%;height:auto;max-width:100%}.panels svg{max-width:560px}.head svg{max-width:800px}" ++
  "svg text{font-size:11px;fill:var(--ink2)}" ++
  "svg text.val{fill:var(--ink);font-variant-numeric:tabular-nums}svg text.lab{fill:var(--ink);font-size:12px}" ++
  "svg text.mut{fill:var(--muted);font-style:italic}svg text.tick{fill:var(--muted);font-size:10px}svg tspan.cnt{fill:var(--muted)}" ++
  "svg line.grid{stroke:var(--grid);stroke-width:1}svg line.ref{stroke:var(--axis);stroke-width:1}" ++
  "svg line.wh{stroke:var(--ink2);stroke-width:1;opacity:.75}" ++
  ".tbl{overflow-x:auto}table{border-collapse:collapse;width:100%;font-size:13px;background:var(--surface)}" ++
  "th,td{padding:6px 8px;border-bottom:1px solid var(--grid);text-align:left;vertical-align:top}" ++
  "th{color:var(--ink2);font-weight:600}td.num,th.num{text-align:right;font-variant-numeric:tabular-nums;white-space:nowrap}" ++
  "td.bad{color:var(--bad)}td.mut{color:var(--muted)}td.sys,td.st{white-space:nowrap}" ++
  ".cap{color:var(--ink2);font-size:13px;margin:8px 0 0;max-width:80ch}.span{color:var(--ink2);font-size:12px;margin:0 0 6px}" ++
  "</style>"

structure View where
  metaJ : Json
  recs : Records
  rows : List Row
  systemsOfRow : Row → List String
  aggOf : String → String → Option Agg

def metaS (m : Json) (k : String) : String := (getS m k).getD "?"
def metaN (m : Json) (k : String) : String := ((getN m k).map toString).getD "?"
def metaB (m : Json) (k : String) : Bool := ((m.getObjValAs? Bool k).toOption).getD false

def short (c : String) : String := (c.take 10).copy

def provenance (m : Json) : List (String × String) :=
  [("CPU", s!"{metaS m "cpu"}, {metaN m "nproc"} hardware threads"),
   ("Workers pinned to", "the first CPUs of " ++ (if metaS m "cpu_order" == "" then "0, 1, 2, …" else "Massimult's benchmark/cpu-order.sh (a core each first, a CCD filled before the next)") ++ "; one-worker and Lean runs on CPU " ++ ((metaS m "cpu_order").splitOn ",").head!),
   ("MatriLean commit", short (metaS m "commit") ++ (if metaB m "dirty" then " (dirty working tree)" else "")),
   ("Massimult commit", short (metaS m "massimult_commit") ++ (if metaB m "massimult_dirty" then " (dirty working tree)" else "")),
   ("Net server", s!"matrima_comb_net, sha256 {metaS m "server_sha256"}, {metaS m "server_compiler"}"),
   ("Lean", match (metaS m "lean").splitOn "version " with | _ :: r :: _ => (r.splitOn ",").head! | _ => metaS m "lean"),
   ("Date", metaS m "date"),
   ("Runs", s!"{metaN m "runs"} measured after {metaN m "warmup"} warm-up, median shown; Lean's kernel {metaN m "kernel_runs"} run, limit {metaN m "kernel_limit_s"} s"),
   (if (getS m "profile_written").isSome
      then ("Profiles", s!"{metaS m "profile_written"} as written, {metaS m "profile_autopar"} parallelised by the endpoint, {metaS m "profile_kernel"} for lean4lean")
      else ("Optimize masks", s!"{metaN m "mask_written"} as written, {metaN m "mask_autopar"} with the auto-par pass, {metaN m "mask_kernel"} for lean4lean")),
   ("Memory", s!"a transient systemd unit per cell or run, its cgroup's memory.peak; past {metaN m "memory_limit_mb"} MB it is killed")]

def tableHtml (v : View) (r : Row) : String :=
  let td (s : String) := s!"<td class='num'>{s}</td>"
  let rowHtml (sys : String) : String :=
    match v.aggOf r.id sys with
    | none => s!"<tr><td>{esc (displayName sys)}</td>" ++ String.join (List.replicate 5 (td "–")) ++ "<td class='mut'>not run</td></tr>"
    | some a =>
      let st := if a.cell.status == "ok" then s!"<td class='st'>ok · {a.cell.runsMs.size} run{if a.cell.runsMs.size == 1 then "" else "s"}</td>"
        else s!"<td class='{if a.cell.status == "not_run" then "st mut" else "bad"}'>{esc (statusText a.cell.status)}{(a.cell.note.map (" — " ++ esc ·)).getD ""}</td>"
      s!"<tr><td class='sys'><span class='sw' style='background:{colorVar sys}'></span>{esc (displayName sys)}</td>" ++
        td (orDash (fmtMs ",") a.med) ++ td (orDash (fmtMs ",") a.min) ++ td (orDash (fmtMs ",") a.max) ++
        td (fmtMB "," a.cell.peakKb) ++ td (fmtWork "," a.cell) ++ st ++ "</tr>"
  "<div class='tbl'><table><thead><tr><th>System</th><th class='num'>ms (self-measured)</th><th class='num'>min</th>" ++
  "<th class='num'>max</th><th class='num'>Peak memory MB</th><th class='num'>Work</th><th>Status</th></tr></thead><tbody>" ++
  String.join ((v.systemsOfRow r).map rowHtml) ++ "</tbody></table></div>"

def timingText : String :=
  "Each system's own time for the computation alone: for Massimult the net server's clock (from the job's arrival to its end, the image load and the answer's build inside; the translation, the client's compile and the transfer outside), for Lean's compiled code and lean4lean a monotonic clock around the forced result in the process, for Lean's kernel the profiler's type checking time of the theorem. A Massimult cell is one client session: the program compiled once, then a warm-up and the measured runs, each a job of its own on a one-time server for the session; Lean's compiled code, lean4lean and the C++ kernel run one process a run, after a warm-up process."

def renderHtml (v : View) : String := Id.run do
  let m := v.metaJ
  let groupsHere := groups.filter fun g => v.rows.any (·.group == g.id)
  let allSys := (v.rows.flatMap v.systemsOfRow).eraseDups.mergeSort (fun a b => sysKey a <= sysKey b)
  let mut out := "<!doctype html><html lang='en'><head><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'>" ++
    "<title>MatriLean benchmark</title>" ++ css ++ "</head><body><div class='wrap'>" ++
    "<h1>MatriLean benchmark</h1><p class='sub'>" ++
    esc s!"Lean programs on Massimult's net machine against Lean's compiled code and Lean's kernel · {v.rows.length} rows · {metaS m "date"} · {short (metaS m "commit")}" ++ "</p>"
  out := out ++ "<div class='card prov'>" ++
    String.join ((provenance m).map fun (k, x) => s!"<div><span>{k}</span><span>{esc x}</span></div>") ++
    ((getS m "note").map fun n => s!"<div class='wide'><span>Note</span><span>{esc n}</span></div>").getD "" ++ "</div>"
  out := out ++ "<h2>Systems</h2><div class='legend'>" ++
    String.join (allSys.map fun s => s!"<div><span class='sw' style='background:{colorVar s}'></span><span><b>{esc (displayName s)}</b> <small>{esc (describe s)}</small></span></div>") ++
    "</div><p class='cap'>" ++ esc timingText ++ "</p>"
  for g in groupsHere do
    let rows := v.rows.filter (·.group == g.id)
    out := out ++ s!"<h2>{esc g.title}</h2><p class='cap'>{esc g.caption}</p><div class='panels' style='margin-top:12px'>"
    for r in rows do
      out := out ++ s!"<div class='card'><h3>{esc r.title}{esc (sizeLabel r.size)}</h3>" ++
        ((v.recs.span? r.id).map fun s => s!"<p class='span'>{esc (spanText s)}</p>").getD "" ++
        panelSvg (v.systemsOfRow r) (v.aggOf r.id) ++ "</div>"
    out := out ++ "</div><p class='cap'>Log axis; bars end at the median over the measured runs, whiskers span min to max. A system that did not give the expected value, or did not finish, shows its status instead of a bar.</p>"
    let sys := (rows.flatMap v.systemsOfRow).eraseDups.mergeSort (fun a b => sysKey a <= sysKey b)
    let sps := (speeds rows sys g.baseline v.aggOf).mergeSort fun a b => a.geomean.getD 0 >= b.geomean.getD 0
    out := out ++ s!"<h3 style='margin-top:18px'>Overall speed against {esc (displayName g.baseline)}</h3><div class='card head'>" ++
      speedSvg g.baseline sps ++ "</div><p class='cap'>" ++
      esc s!"The geometric mean, over the rows where both gave the expected value, of {displayName g.baseline}'s time divided by the system's; the count of those rows follows. Bars right of the line are quicker, left slower; the axis is logarithmic. ⚠ marks a system averaged over fewer rows than it ran (a timeout or a failure elsewhere)." ++ "</p>"
    out := out ++ "<details style='margin-top:14px'><summary>Tables</summary>"
    for r in rows do
      out := out ++ s!"<h3 style='margin-top:18px'>{esc r.title}{esc (sizeLabel r.size)}</h3>" ++ tableHtml v r
    out := out ++ "</details>"
  return out ++ "</div></body></html>"

def renderMarkdown (v : View) (source html : String) (interp : Option String) : String := Id.run do
  let m := v.metaJ
  let groupsHere := groups.filter fun g => v.rows.any (·.group == g.id)
  let allSys := (v.rows.flatMap v.systemsOfRow).eraseDups.mergeSort (fun a b => sysKey a <= sysKey b)
  let mut out := "# MatriLean benchmark results\n\n" ++
    s!"Generated by `lake exe leanbench report` from `{source}` (`./bench.sh` runs `leanbench run`, then this); the HTML twin with the charts is `{html}`.\n\n" ++
    ((getS m "note").map (· ++ "\n\n")).getD "" ++
    String.join ((provenance m).map fun (k, x) => s!"- {k}: {x}\n") ++ "\n" ++
    "Systems: " ++ "; ".intercalate (allSys.map fun s => s!"{displayName s} = {describe s}") ++ ".\n\n" ++
    timingText ++ "\n\n"
  for g in groupsHere do
    let rows := v.rows.filter (·.group == g.id)
    out := out ++ s!"## {g.title}\n\n{g.caption}\n\n"
    for r in rows do
      out := out ++ s!"### {r.title}{sizeLabel r.size}\n\n" ++
        ((v.recs.span? r.id).map fun s => s!"{spanText s}.\n\n").getD "" ++
        "| System | ms (self-measured) | min | max | Peak memory MB | Work | Status |\n|---|---:|---:|---:|---:|---:|---|\n"
      for sys in v.systemsOfRow r do
        out := out ++ match v.aggOf r.id sys with
          | none => s!"| {displayName sys} | – | – | – | – | – | not run |\n"
          | some a => s!"| {displayName sys} | {orDash (fmtMs ",") a.med} | {orDash (fmtMs ",") a.min} | {orDash (fmtMs ",") a.max} | {fmtMB "," a.cell.peakKb} | {fmtWork "," a.cell} | {runsText a} |\n"
      out := out ++ "\n"
    let sys := (rows.flatMap v.systemsOfRow).eraseDups.mergeSort (fun a b => sysKey a <= sysKey b)
    let sps := (speeds rows sys g.baseline v.aggOf).mergeSort fun a b => a.geomean.getD 0 >= b.geomean.getD 0
    out := out ++ s!"### Overall speed against {displayName g.baseline}\n\n" ++
      s!"The geometric mean, over the rows where both gave the expected value, of {displayName g.baseline}'s time divided by the system's.\n\n" ++
      s!"| System | Against {displayName g.baseline} | Rows |\n|---|---|---:|\n" ++
      String.join (sps.map fun sp => s!"| {displayName sp.system} | {if sp.system == g.baseline then "the baseline" else orDash (fmtSpeed g.baseline) sp.geomean} | {sp.count}/{sp.programs} |\n") ++ "\n"
  return out ++ (interp.map fun t => "## Interpretation\n\n" ++ t ++ "\n").getD ""

def report (jsonl htmlOut mdOut : String) (interp : Option String) : IO UInt32 := do
  let recs ← readRecords jsonl
  if recs.metaJ.isNull then
    IO.eprintln s!"leanbench report: no meta record in {jsonl}"; return 1
  let rows := allRows.filter fun r => recs.cells.any (·.row == r.id)
  let systemsOfRow (r : Row) : List String :=
    (recs.cells.filter (·.row == r.id)).toList.map (·.system) |>.eraseDups |>.mergeSort (fun a b => sysKey a <= sysKey b)
  let aggOf (row sys : String) : Option Agg := (recs.cell? row sys).map agg
  let v : View := { metaJ := recs.metaJ, recs, rows, systemsOfRow, aggOf }
  IO.FS.writeFile htmlOut (renderHtml v)
  let it ← match interp with
    | some p => some <$> IO.FS.readFile p
    | none => pure none
  IO.FS.writeFile mdOut (renderMarkdown v jsonl htmlOut it)
  IO.println s!"wrote {htmlOut} and {mdOut}"
  return 0

end Bench
