import Lean.Elab.Command
import Distill.Translation.Programs

/-!
`distill verify` does not run a file with programs, and the app asks before it checks such a text. Both have a reader of their own, and the cases
are meant for both (`tests/programs.json`). This one may be unsure about more, and then it says that there is a program.
-/

open Lean Distill

run_cmd do
  let text ← IO.FS.readFile "../tests/programs.json"
  let .ok cases := Json.parse text | throwError "no JSON"
  let get (name : String) : Elab.Command.CommandElabM (Array String) := do
    let .ok found := cases.getObjValAs? (Array String) name | throwError "no {name}"
    return found
  let (runs, plain, unsure, onlyInApp) := (← get "runs", ← get "plain", ← get "unsure", ← get "onlyInApp")
  unless runs.size > 50 && plain.size > 10 do throwError "cases are missing"
  for text in runs do
    if (programIn? text).isNone && !onlyInApp.contains text then throwError "nobody notices the program in:\n{text}"
  for text in plain do
    if let some (_, word) := programIn? text then unless unsure.contains text do throwError "'{word}' is no program in:\n{text}"
  if let some (line, word) := programIn? "theorem a : True := trivial\n\n#eval 1" then
    unless line == 3 && word == "#eval" do throwError "{line}: {word}"
