import Distill

/-!
# Checking the Lean of an English proof

What Code view shows for a proof that is written in English has to be Lean that checks by itself, without the
English. The suites with proofs use this for each proof that they accept.
-/

namespace Distill.Tests

open Lean Elab Command Distill Distill.Core

private def run (source : String) : CommandElabM (Array InfoTree × MessageLog) := do
  let state := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext source "code-view.lean") {} state
  return (s.commandState.infoState.trees.toArray, s.commandState.messages)

/-- The Lean of the last declaration in `header ++ proof`, after `header`. -/
def codeViewOf (header proof : String) : CommandElabM String := do
  let (trees, messages) ← run (header ++ proof)
  let doc ← liftIO <| Distill.inspectTreesWithMessages trees messages
  let some decl := doc.declarations.back? | throwError "no declaration"
  let some first := decl.leanHeader? | throwError "no statement in Lean"
  let lines := decl.steps.toList.filterMap (·.leanSource?) |>.flatMap (·.splitOn "\n") |>.map ("  " ++ ·)
  return header ++ "\n".intercalate (first :: lines)

/-- What Lean says is wrong with the Lean of a proof, together with that Lean. -/
def codeViewProblem? (header proof : String) : CommandElabM (Option String) := do
  let lean ← codeViewOf header proof
  let (_, messages) ← run lean
  let problems ← liftIO <| messages.toList.filterMapM fun m => do
    let text ← m.toString
    return if m.severity == .error || (text.splitOn "sorry").length > 1 then some text else none
  return if problems.isEmpty then none else some s!"{lean}\n{problems}"

end Distill.Tests
