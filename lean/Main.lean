import Distill

/-! `lake exe distill`: the English of Lean files, on the command line. See `docs/command-line.md`. -/

open Lean Distill Distill.Core

namespace Distill.CommandLine

def usage : String := "\
usage: lake exe distill [--json | --check] FILE.lean …

Prints the English of every declaration in the files.
  --json    print what the editor is sent instead, as one line of JSON for each file
  --check   only list the steps that Distill cannot explain, and fail if there are any

It also fails when Lean reports an error."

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

end Distill.CommandLine

open Distill.CommandLine

unsafe def main (args : List String) : IO UInt32 := do
  let (flags, paths) := args.partition (·.startsWith "-")
  if flags == ["--help"] then
    IO.println usage
    return 0
  if paths.isEmpty || !(flags matches [] | ["--json"] | ["--check"]) then
    IO.eprintln usage
    return 2
  let env ← importDistill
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
