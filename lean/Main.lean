import Distill

/-! `lake exe distill`: the English of Lean files, on the command line. See `docs/command-line.md`. -/

open Lean Distill Distill.Core

namespace Distill.CommandLine

def usage : String := "\
usage: lake exe distill [--json | --check] FILE.lean …
       lake exe distill verify [--json] FILE.lean …

Prints the English of every declaration in the files.
  --json    print what the editor is sent instead, as one line of JSON for each file
  --check   only list the steps that Distill cannot explain, and fail if there are any

It also fails when Lean reports an error.

`verify` says whether everything in a file is proved, what is not and why, and which sentence may have been meant.
The exit code is 0 if every file is verified, 1 if one is not, and 2 if one could not be checked at all."

/-- What the reader sees of a declaration: its English source, or else what it states. -/
def english (d : InteractiveDecl) : String :=
  d.fullEnglish?.getD (String.join ((d.statement?.getD #[]).toList.map TextPart.plain))
    |>.trimAscii.toString

/-- One line for each step of the file that is shown as Lean. -/
def unexplained (path : String) (inspection : DocumentInspection) : Array String :=
  inspection.declarations.flatMap fun d =>
    (allSteps d.steps).filter (·.isUnexplained) |>.map fun s =>
      let span := s.leanSpans[0]?.getD d.span
      let source := ((s.leanSource? <|> s.tactic?).getD "").trimAscii.toString
      let source := " ".intercalate <|
        (source.split Char.isWhitespace).toStringList.filter (!·.isEmpty)
      s!"{path}:{span.startLine + 1}: {d.declName}: cannot explain `{source}`"

/-! ## Whether a file is verified -/

/-- A place in a file. Lines and columns count from 1, and a column is a character. -/
structure Place where
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  deriving ToJson

/-- A sentence that may have been meant. To accept it, put `newText` in the place of what is there. -/
structure Offer extends Place where
  newText : String
  deriving ToJson

structure Problem extends Place where
  severity : String
  message : String
  offers : Array Offer
  deriving ToJson

structure Proved where
  name : String
  line : Nat
  status : VerificationStatus
  deriving ToJson

structure Verdict where
  file : String
  verified : Bool
  /-- Why it is not verified. -/
  reasons : Array String
  declarations : Array Proved
  problems : Array Problem
  deriving ToJson

private def place (text : FileMap) (start stop : String.Pos.Raw) : Place :=
  let (a, b) := (text.toPosition start, text.toPosition stop)
  { line := a.line, column := a.column + 1, endLine := b.line, endColumn := b.column + 1 }

/-- What the file offers to write instead of something in it. -/
private def offersIn (file : CheckedFile) : Array Offer :=
  file.commands.flatMap fun c => match c.tree? with
    | none => #[]
    | some tree => (tree.collectNodesBottomUp fun _ info _ found => match info with
        | .ofCustomInfo { value, .. } => match value.get? Meta.Tactic.TryThis.TryThisInfo with
          | some offered =>
            let at_ (p : Lsp.Position) := file.text.lspPosToUtf8Pos p
            { place file.text (at_ offered.edit.range.start) (at_ offered.edit.range.end) with newText := offered.edit.newText } :: found
          | none => found
        | _ => found).toArray

def verdict (path : String) (file : CheckedFile) (inspection : DocumentInspection) : IO Verdict := do
  let offers := offersIn file
  let problems ← file.messages.toArray.filter (·.severity != .information) |>.mapM fun m => do
    let stop := m.endPos.getD m.pos
    let place : Place := { line := m.pos.line, column := m.pos.column + 1, endLine := stop.line, endColumn := stop.column + 1 }
    return { place with
      severity := if m.severity == .error then "error" else "warning"
      message := (← m.data.toString).trimAscii.toString
      offers := offers.filter fun o => o.line == place.line && o.column == place.column : Problem }
  let unchecked := inspection.accounting.unchecked.map fun u => s!"line {u.line + 1}: {u.what}: {u.reason}"
  return {
    file := path, verified := inspection.isVerified
    reasons := if inspection.isVerified then #[] else if unchecked.isEmpty then inspection.unfinished?.toArray else unchecked
    declarations := inspection.declarations.map fun d =>
      { name := toString d.declName, line := d.span.startLine + 1, status := d.verification.status }
    problems }

def Verdict.show (v : Verdict) : String := Id.run do
  let mut lines := #[]
  for p in v.problems do
    lines := lines.push s!"{v.file}:{p.line}:{p.column}: {p.severity}: {p.message}"
    for o in p.offers do lines := lines.push s!"  it could say: {o.newText}"
  if v.verified then return "\n".intercalate (lines.push s!"{v.file}: verified").toList
  return "\n".intercalate (lines.push s!"{v.file}: NOT verified" ++ v.reasons.map ("  " ++ ·)).toList

/-- `paths` in their order, with those together that come one after another and import the same. -/
def groupsOf (paths : List String) : IO (List (Array Name × List String)) := do
  let imports ← paths.mapM fun (path : String) => return (← importsOf (System.FilePath.mk path), path)
  return (imports.splitBy (·.1 == ·.1)).filterMap fun group => return ((← group.head?).1, group.map (·.2))

/-- Run this program for each of `groups`. Lean never gives back what it has imported, and a process does. -/
def runEach (arguments : List String) (groups : List (List String)) (before : String → IO Unit := fun _ => pure ()) : IO UInt32 := do
  let mut code : UInt32 := 0
  for paths in groups do
    if let [path] := paths then before path
    (← IO.getStdout).flush
    let result ← (← IO.Process.spawn { cmd := (← IO.appPath).toString, args := (arguments ++ paths).toArray }).wait
    if result > 2 then IO.eprintln s!"{", ".intercalate paths}: could not be checked: the process ended with {result}"
    code := max code (min 2 result)
  return code

unsafe def verify (modules : Array Name) (paths : List String) (asJson : Bool) : IO UInt32 := do
  let env ← importFor modules
  let mut code : UInt32 := 0
  for path in paths do
    let file ← try checkFile env path catch e =>
      IO.eprintln s!"{path}: could not be checked: {e}"
      code := 2
      continue
    let v ← verdict path file (← file.inspection)
    IO.println (if asJson then (toJson v).compress else v.show)
    if !v.verified && code == 0 then code := 1
  return code

end Distill.CommandLine

open Distill.CommandLine

unsafe def main (args : List String) : IO UInt32 := do
  let (flags, paths) := args.partition (·.startsWith "-")
  if flags == ["--help"] then
    IO.println usage
    return 0
  if let "verify" :: paths := paths then
    if paths.isEmpty || !(flags matches [] | ["--json"]) then
      IO.eprintln usage
      return 2
    match ← groupsOf paths with
    | [(modules, paths)] => return ← verify modules paths (flags == ["--json"])
    | groups => return ← runEach ("verify" :: flags) (groups.map (·.2))
  if paths.isEmpty || !(flags matches [] | ["--json"] | ["--check"]) then
    IO.eprintln usage
    return 2
  let (modules, paths) ← match ← groupsOf paths with
    | [group] => pure group
    | groups => return ← runEach flags (groups.map (·.2)) fun path => if flags.isEmpty then IO.println s!"-- {path}\n" else pure ()
  let env ← importFor modules
  let mut failed := false
  for path in paths do
    let file ← try checkFile env path catch e =>
      IO.eprintln s!"{e}"
      failed := true
      continue
    for m in file.messages.toArray do
      if m.severity == .error then
        IO.eprintln (← m.toString).trimAscii
        failed := true
    let inspection ← file.inspection
    match flags with
    | ["--json"] => IO.println ((toJson inspection).setObjVal! "file" path).compress
    | ["--check"] =>
      for line in unexplained path inspection do
        IO.println line
        failed := true
    | _ =>
      if paths.length > 1 then IO.println s!"-- {path}\n"
      for d in inspection.declarations do IO.println s!"{english d}\n"
  return if failed then 1 else 0
