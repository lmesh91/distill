import Tests.CodeViewLib

/-!
# Proofs from an introductory course

`tests/student/proofs.txt` has proofs as students in a first course on proofs write them, with exponents, products and
"|" as on paper. Nobody who reads them knows Lean.

- `ok`: the proof is right, so it is accepted without a warning, and its Lean checks by itself.
- `bad`: a mistake that students make. It is not accepted.
- `open`: right, and not accepted yet. When it is, this test says so.
-/

namespace Distill.Tests.StudentProofs

open Lean Elab Command Distill Distill.Core

private def header := "open Distill Distill.Set Distill.English
set_option linter.unusedVariables false
"

private def run (source : String) : CommandElabM (DocumentInspection × List String) := do
  let cs := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let input := Parser.mkInputContext source "student.lean"
  let checked ← IO.processCommandsIncrementally input {} cs none
  let commands := CheckedCommand.allFrom input.fileMap checked.initialSnap
  let messages ← checked.commandState.messages.toList.filter (·.severity != .information) |>.mapM (·.data.toString)
  return ((← ({} : TranslatedDocument).update commands).inspection, messages)

set_option maxRecDepth 4000 in
#eval show CommandElabM Unit from do
  let source ← IO.FS.readFile "../tests/student/proofs.txt"
  -- What a course has defined before.
  let definitions := (← IO.FS.readFile "../scripts/survey/corpus/Preliminaries.lean").replace "import Distill\n" ""
  let mut wrong := #[]
  let mut count := 0
  for part in (source.splitOn "=== ").tail do
    let (first :: body) := part.splitOn "\n" | continue
    let (kind :: name) := first.splitOn " " | continue
    let name := " ".intercalate name
    let proof := s!"distill theorem {name}\n{("\n".intercalate body).trimAsciiEnd}\n"
    let (doc, messages) ← run (header ++ definitions ++ proof)
    count := count + 1
    let isAccepted := doc.isVerified && messages.isEmpty
    match kind with
    | "ok" =>
      if !isAccepted then wrong := wrong.push s!"[{name}] is right, and not accepted: {messages}"
      else if let some problem ← codeViewProblem? (header ++ definitions) proof then
        wrong := wrong.push s!"[{name}] has Lean that does not check: {(problem.splitOn definitions).getLast!}"
    | "bad" => if doc.isVerified then wrong := wrong.push s!"[{name}] is wrong, and accepted"
    | "open" => if isAccepted then wrong := wrong.push s!"[{name}] is accepted now: write 'ok'"
    | _ => throwError "'{kind}' is not a kind of proof"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"
  if count < 26 then throwError "only {count} proofs were read"

end Distill.Tests.StudentProofs
