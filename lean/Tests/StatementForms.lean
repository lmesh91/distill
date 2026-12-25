import Tests.CodeViewLib

/-!
# How a statement can be put

The first things that stop a text from a course (`docs/scaling/BENCHMARK.md`): the claim after "Prove that", an object that is defined where it is
introduced, and a second part in a sentence. Each has to be the theorem that the plain way to say it is.
-/

namespace Distill.Tests.StatementForms

open Lean Elab Command Distill

private def header := "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n"

private def theoremOf (lines : List String) : String :=
  "distill theorem t\n" ++ String.join (lines.map fun l => s!"  {l}\n") ++ "proof\n  Proof omitted."

/-- What the last theorem says, without names -/
private def meaningOf (lines : List String) : Proofs String := do
  let (trees, messages) ← (← read).check (theoremOf lines)
  let errors ← liftIO <| messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
  unless errors.isEmpty do throwError "{lines}: {errors}"
  let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
  let some meaning := doc.declarations.back?.bind (·.meaning?) | throwError "{lines}: it is not known what this says"
  return meaning

run_cmd below header do
  for (said, plain) in [
      (["Let n be an integer.", "Prove that n + 0 = n."], ["Let n be an integer.", "Then n + 0 = n."]),
      (["Let n be an integer.", "Show that n + 0 = n."], ["Let n be an integer.", "Then n + 0 = n."]),
      (["Let n be an integer.", "We will prove that n + 0 = n."], ["Let n be an integer.", "Then n + 0 = n."]),
      (["Prove that if n is an integer, then n + 0 = n."], ["Then if n is an integer, then n + 0 = n."]),
      (["Let A and B be sets, and let x ∈ A.", "Then x ∈ A ∪ B."], ["Let A and B be sets.", "Let x ∈ A.", "Then x ∈ A ∪ B."]),
      (["Let X be a set and let U, V ⊆ X.", "Then U ∩ V ⊆ X."], ["Let X be a set.", "Let U, V ⊆ X.", "Then U ∩ V ⊆ X."]),
      (["Let n be an integer, and suppose that n > 0.", "Then n ≥ 0."], ["Let n be an integer.", "Suppose that n > 0.", "Then n ≥ 0."])] do
    let (a, b) := (← meaningOf said, ← meaningOf plain)
    unless a == b do throwError "{said} is not {plain}:\n{a}\n{b}"

-- An object that is defined where it is introduced
run_cmd below header do
  let ask (lines : List String) : Proofs (List String) := do
    let (_, messages) ← (← read).check (theoremOf lines)
    liftIO <| messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
  for lines in [["Let A = {1, 2, 3}.", "Then 2 ∈ A."], ["Let A = {1, 2, 3} and let B = {2, 3}.", "Show that B ⊆ A."],
      ["Let n be an integer and let m = 2 * n.", "Then m = n + n."]] do
    let errors ← ask lines
    unless errors.isEmpty do throwError "{lines}: {errors}"
  let errors ← ask ["Let A = A ∪ A.", "Then A = A."]
  unless errors.any fun e => (e.splitOn "this uses A to say what A is").length > 1 do throwError "{errors}"

-- It is what it was said to be, and nobody has to believe it.
run_cmd do
  let source := header ++ "distill theorem t\n  Let n be an integer and let m = 2 * n.\n  Then m = n + n.\nproof\n  Then m = n + n.\n"
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext source "forms.lean") {} (Command.mkState (← getEnv) {} {})
  if s.commandState.messages.hasErrors then throwError "{← s.commandState.messages.toList.mapM (·.toString)}"

end Distill.Tests.StatementForms
