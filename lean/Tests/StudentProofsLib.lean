import Distill.Course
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

private def translate (above : Above) (source : String) : CommandElabM (DocumentInspection × List String) := do
  let input := Parser.mkInputContext source "student.lean"
  let checked ← IO.processCommandsIncrementally input {} above.state none
  let commands := CheckedCommand.allFrom input.fileMap checked.initialSnap
  let messages ← checked.commandState.messages.toList.filter (·.severity != .information) |>.mapM (·.data.toString)
  return ((← ({} : TranslatedDocument).update commands (first? := above.state.env)).inspection, messages)

/-- How many parts the proofs are in, so that they can be checked side by side. -/
abbrev parts : Nat := 2

/-- Check every proof of one part. -/
def checkPart (part : Fin parts) : CommandElabM Unit := do
  let source ← IO.FS.readFile "../tests/student/proofs.txt"
  -- What a course has defined before.
  let definitions := (← IO.FS.readFile "../scripts/survey/corpus/Preliminaries.lean").replace "import Distill.Course\n" ""
  let above ← above (header ++ definitions)
  let mut wrong := #[]
  let mut count := 0
  for proof in (source.splitOn "=== ").tail do
    let (first :: body) := proof.splitOn "\n" | continue
    let (kind :: name) := first.splitOn " " | continue
    let name := " ".intercalate name
    count := count + 1
    if count % parts != part.val then continue
    let proof := s!"distill theorem {name}\n{("\n".intercalate body).trimAsciiEnd}\n"
    let (doc, messages) ← translate above proof
    let isAccepted := doc.isVerified && messages.isEmpty
    match kind with
    | "ok" =>
      if !isAccepted then wrong := wrong.push s!"[{name}] is right, and not accepted: {messages}"
      else if let some problem ← codeViewProblem? above proof then
        wrong := wrong.push s!"[{name}] has Lean that does not check: {problem}"
    | "bad" => if doc.isVerified then wrong := wrong.push s!"[{name}] is wrong, and accepted"
    | "open" => if isAccepted then wrong := wrong.push s!"[{name}] is accepted now: write 'ok'"
    | _ => throwError "'{kind}' is not a kind of proof"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"
  if count < 26 then throwError "only {count} proofs were read"

end Distill.Tests.StudentProofs
