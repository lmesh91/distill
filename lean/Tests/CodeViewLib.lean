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

private def inspect (source : String) : CommandElabM (DocumentInspection × MessageLog) := do
  let (trees, messages) ← run source
  return (← liftIO <| Distill.inspectTreesWithMessages trees messages, messages)

/-- The Lean of the last declaration in `header ++ proof`, after `header`. -/
def codeViewOf (header proof : String) : CommandElabM String := return (← codeViewAndMeaning header proof).1
where codeViewAndMeaning (header proof : String) : CommandElabM (String × Option String) := do
  let (doc, _) ← inspect (header ++ proof)
  let some decl := doc.declarations.back? | throwError "no declaration"
  let some first := decl.leanHeader? | throwError "no statement in Lean"
  let lines := decl.steps.toList.filterMap (·.leanSource?) |>.flatMap (·.splitOn "\n") |>.map ("  " ++ ·)
  return (header ++ "\n".intercalate (first.source :: lines), decl.meaning?)

/-- What Lean says is wrong with the Lean of a proof, together with that Lean. It also has to be the same theorem. -/
def codeViewProblem? (header proof : String) : CommandElabM (Option String) := do
  let (lean, meaning?) ← codeViewOf.codeViewAndMeaning header proof
  let (doc, messages) ← inspect lean
  let problems ← liftIO <| messages.toList.filterMapM fun m => do
    let text ← m.toString
    return if m.severity == .error || (text.splitOn "sorry").length > 1 then some text else none
  unless problems.isEmpty do return some s!"{lean}\n{problems}"
  let some meaning := meaning? | return some s!"{lean}\nit is not known what the document says"
  return if (doc.declarations.back?.bind (·.meaning?)) == some meaning then none else some s!"{lean}\nthis is another theorem"

/-- Whether the Lean of the last declaration is another theorem, together with that Lean. The proof does not matter. -/
def meaningProblem? (header proof : String) : CommandElabM (Option String) := do
  let (lean, meaning?) ← codeViewOf.codeViewAndMeaning header proof
  let (doc, _) ← inspect lean
  let some meaning := meaning? | return some s!"{lean}\nit is not known what the document says"
  return if (doc.declarations.back?.bind (·.meaning?)) == some meaning then none else some s!"{lean}\nthis is another theorem"

end Distill.Tests
