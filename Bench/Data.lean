import Lean.Data.Json
import Bench.Util

/-! The records of a benchmark file (JSON lines): one `meta`, then a `cell` for each row and
system and a `span` for each row's work/span. -/

open Lean

namespace Bench

structure Cell where
  row : String
  group : String
  title : String
  size : Nat
  system : String
  file : String
  status : String
  note : Option String := none
  runsMs : Array Float := #[]
  value : Option String := none
  work : Option Float := none
  workUnit : Option String := none
  peakKb : Option Nat := none
  /-- The optimize mask of a run before 26.12.2026, when the client took one. -/
  mask : Option Nat := none
  /-- The endpoint's profile of the run. -/
  profile : Option String := none
  workers : Option Nat := none
  deriving Inhabited

def optJ {α} [ToJson α] (k : String) : Option α → List (String × Json)
  | some v => [(k, Lean.toJson v)]
  | none => [(k, Json.null)]

def Cell.toJson (c : Cell) : Json :=
  Json.mkObj ([("kind", Lean.toJson ("cell")), ("row", Lean.toJson (c.row)), ("group", Lean.toJson (c.group)), ("title", Lean.toJson (c.title)),
    ("size", Lean.toJson (c.size)), ("system", Lean.toJson (c.system)), ("file", Lean.toJson (c.file)), ("status", Lean.toJson (c.status))] ++
    optJ "note" c.note ++ [("runs_ms", Lean.toJson c.runsMs)] ++ optJ "value" c.value ++
    optJ "work" c.work ++ optJ "work_unit" c.workUnit ++ optJ "peak_mem_kb" c.peakKb ++
    optJ "mask" c.mask ++ optJ "profile" c.profile ++ optJ "workers" c.workers)

def getS (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption
def getN (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
def getF (j : Json) (k : String) : Option Float := (j.getObjValAs? Float k).toOption

def Cell.ofJson (j : Json) : Option Cell := do
  let row ← getS j "row"
  let system ← getS j "system"
  some { row, system, group := (getS j "group").getD "", title := (getS j "title").getD row,
         size := (getN j "size").getD 0, file := (getS j "file").getD "",
         status := (getS j "status").getD "?", note := getS j "note",
         runsMs := ((j.getObjValAs? (Array Float) "runs_ms").toOption).getD #[],
         value := getS j "value", work := getF j "work", workUnit := getS j "work_unit",
         peakKb := getN j "peak_mem_kb", mask := getN j "mask", profile := getS j "profile", workers := getN j "workers" }

structure Span where
  row : String
  work : Nat
  span : Nat
  parallelism : Float
  rewrites : Option Float
  mask : Nat := 0
  profile : Option String := none

def Span.toJson (s : Span) : Json :=
  Json.mkObj ([("kind", Lean.toJson ("span")), ("row", Lean.toJson (s.row)), ("work", Lean.toJson (s.work)), ("span", Lean.toJson (s.span)),
    ("parallelism", Lean.toJson s.parallelism), ("mask", Lean.toJson (s.mask))] ++ optJ "profile" s.profile ++ optJ "rewrites" s.rewrites)

def Span.ofJson (j : Json) : Option Span := do
  some { row := ← getS j "row", work := ← getN j "work", span := ← getN j "span",
         parallelism := ← getF j "parallelism", rewrites := getF j "rewrites",
         mask := (getN j "mask").getD 0, profile := getS j "profile" }

/-- A file's records: its meta object, the last cell of each row and system, the spans. -/
structure Records where
  metaJ : Json := Json.null
  cells : Array Cell := #[]
  spans : Array Span := #[]

def Records.cell? (r : Records) (row system : String) : Option Cell :=
  r.cells.find? fun c => c.row == row && c.system == system

def Records.span? (r : Records) (row : String) : Option Span :=
  r.spans.find? (·.row == row)

def readRecords (path : String) : IO Records := do
  unless ← System.FilePath.pathExists path do return {}
  let text ← IO.FS.readFile path
  let mut r : Records := {}
  for l in text.splitOn "\n" do
    if l.trim.isEmpty then continue
    match Json.parse l with
    | .error _ => continue
    | .ok j =>
      match getS j "kind" with
      | some "meta" => r := { r with metaJ := j }
      | some "cell" =>
        if let some c := Cell.ofJson j then
          -- a later record of the same cell (a rerun) replaces the earlier one
          r := { r with cells := (r.cells.filter fun d => !(d.row == c.row && d.system == c.system)).push c }
      | some "span" =>
        if let some s := Span.ofJson j then
          r := { r with spans := (r.spans.filter (·.row != s.row)).push s }
      | _ => pure ()
  return r

def appendLine (path : String) (j : Json) : IO Unit := do
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn j.compress
  h.flush

end Bench
