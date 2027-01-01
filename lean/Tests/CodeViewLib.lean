import Distill

/-!
# Checking the Lean of an English proof

What Code view shows for a proof that is written in English has to be Lean that checks by itself, without the
English. The suites with proofs use this for each proof that they accept.
-/

namespace Distill.Tests

open Lean Elab Command Distill Distill.Core

/-- What a file says above a proof, such as definitions. It is checked once, and not again for each proof. -/
structure Above where
  text : String
  state : Command.State

def above (text : String) : CommandElabM Above := do
  let state := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext text "above.lean") {} state
  let found ← liftIO <| s.commandState.messages.toList.filter (·.severity != .information) |>.mapM (·.toString)
  unless found.isEmpty do throwError "what comes above the proofs is wrong: {found}"
  return { text, state := { s.commandState with messages := {}, infoState := { enabled := true } } }

/-- Check `source` below what is above it. Only what `source` says is in the trees and messages. -/
def Above.check (above : Above) (source : String) (name := "code-view.lean") : IO (Array InfoTree × MessageLog) := do
  let s ← IO.processCommands (Parser.mkInputContext source name) {} above.state
  return (s.commandState.infoState.trees.toArray, s.commandState.messages)

/-- The warnings and errors for `source`. -/
def Above.messagesOf (above : Above) (source : String) : IO (List String) := do
  (← above.check source).2.toList.filter (·.severity != .information) |>.mapM (·.toString)

/-- Tests of proofs that have the same definitions above them. -/
abbrev Proofs := ReaderT Above CommandElabM

/-- `run_cmd below definitions do …` -/
def below (definitions : String) (tests : Proofs Unit) : CommandElabM Unit := do tests.run (← above definitions)

private def inspect (above : Above) (source : String) : CommandElabM (DocumentInspection × MessageLog) := do
  let (trees, messages) ← above.check source
  return (← liftIO <| Distill.inspectTreesWithMessages trees messages, messages)

/-- The Lean of the last declaration in `proof`. -/
def codeViewOf (above : Above) (proof : String) : CommandElabM String := return (← codeViewAndMeaning above proof).1
where codeViewAndMeaning (above : Above) (proof : String) : CommandElabM (String × Option String) := do
  let (doc, _) ← inspect above proof
  let some decl := doc.declarations.back? | throwError "no declaration"
  let some first := decl.leanHeader? | throwError "no statement in Lean"
  let lines := decl.steps.toList.filterMap (·.leanSource?) |>.flatMap (·.splitOn "\n") |>.map ("  " ++ ·)
  return ("\n".intercalate (first.source :: lines), decl.meaning?)

/-- What Lean says is wrong with the Lean of a proof, together with that Lean. It also has to be the same theorem. -/
def codeViewProblem? (above : Above) (proof : String) : CommandElabM (Option String) := do
  let (lean, meaning?) ← codeViewOf.codeViewAndMeaning above proof
  let (doc, messages) ← inspect above lean
  let problems ← liftIO <| messages.toList.filterMapM fun m => do
    let text ← m.toString
    return if m.severity == .error || (text.splitOn "sorry").length > 1 then some text else none
  unless problems.isEmpty do return some s!"{lean}\n{problems}"
  let some meaning := meaning? | return some s!"{lean}\nit is not known what the document says"
  return if (doc.declarations.back?.bind (·.meaning?)) == some meaning then none else some s!"{lean}\nthis is another theorem"

/-- Whether the Lean of the last declaration is another theorem, together with that Lean. The proof does not matter. -/
def meaningProblem? (above : Above) (proof : String) : CommandElabM (Option String) := do
  let (lean, meaning?) ← codeViewOf.codeViewAndMeaning above proof
  let (doc, _) ← inspect above lean
  let some meaning := meaning? | return some s!"{lean}\nit is not known what the document says"
  return if (doc.declarations.back?.bind (·.meaning?)) == some meaning then none else some s!"{lean}\nthis is another theorem"

end Distill.Tests
