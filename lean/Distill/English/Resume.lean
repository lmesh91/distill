import Distill.English.ProofState
import Distill.English.Recall

/-!
# Going on where nothing has changed

Lean keeps what it knows after each step at the outer level of a proof, so an edit costs only the steps from there on. Of a sentence with steps under it, it
knows nothing but the whole. `resuming` does the same for these steps: what was known after a step is kept, and when the same step comes again at the same
place, it goes on from there. What a step did besides, such as the output of a program in Lean, does not come again.

It is the same place if everything up to the end of the step is the same text, so nothing is kept that an edit above could have changed, and if the step
begins with the same state as last time. Lean gives numbers to all that it makes, in the order in which it makes it, so the numbers show whether it has done the same.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private structure Kept where
  source : String
  step : Syntax
  stop : String.Pos.Raw
  place : String
  after : Tactic.SavedState
  heartbeats : Nat
  /-- Lean has checked everything that the step added, and nobody has stopped it. -/
  isChecked : IO.Ref Bool

/-- The second map is from longer ago, and what nobody asks for goes away with it. -/
private initialize kept : IO.Ref (Std.HashMap UInt64 Kept × Std.HashMap UInt64 Kept) ← IO.mkRef ({}, {})

private def keep (key : UInt64) (entry : Kept) : BaseIO Unit := kept.modify fun (new, old) =>
  let (new, old) := if new.size ≥ 120 then ({}, new) else (new, old)
  (new.insert key entry, old)

/-- What a step begins with. The text above says nearly all of it, but a sentence can look ahead at the steps under it, and those below this step may be new. -/
private def placeOf : TacticM String := do
  let core ← getThe Core.State
  let gt ← getGoalTracking
  let numbers := (gt.currentStepIdx, gt.stepErrors, gt.caseNumbers, gt.leftCases.size, gt.conditionals.size, gt.caseCount?, gt.caseOpens?, gt.knownBefore.length)
  let sizes := (gt.pendingSubgoals.size, gt.closedSubgoalTypes.size, gt.generalGoals.size, gt.divided.size, gt.localLemmas.size, gt.admittedFVars.size, gt.restatedFVars.size,
    gt.caseBranchGoals.size, gt.inductionGoals.size, gt.strongObjects.size, gt.inductionObjects.size, gt.stepsAhead.size)
  let blocks := (gt.above.map (·.name), gt.aboveClosed.map (·.name), gt.blocks, gt.blockCount, gt.blockOf.size, gt.hasClosed, gt.ahead?.map fun (g, b) => (g.name, b))
  let cases := (gt.casesOver.size, gt.lastCase, gt.firstPart?.map (·.name))
  let flags := (gt.inDetailValidation, gt.suppressTacticRecording, gt.isAtBlockEnd, gt.closedInOtherWords, gt.isPartOver, gt.captured?.isSome, gt.flatCase?.isSome,
    gt.subject?.isSome, gt.pair?.isSome)
  let goals := ((← getGoals).map (·.name), gt.lastClaim?.map (·.name), gt.rootGoal?.map (·.name), gt.afterClosed?.map (·.name))
  let hashed (e? : Option Expr) : TacticM UInt64 := do
    let some e := e? | return 0
    return (← instantiateMVars e).hash
  let known ← (← getGoals).mapM fun g => g.withContext do
    let mut h ← hashed (some (← g.getType))
    for d in ← getLCtx do h := mixHash h (mixHash (hash d.fvarId.name) (mixHash (hash d.userName) (← hashed (some d.type))))
    return h
  let meant := (← gt.owed.mapM fun e => hashed (some e), ← hashed (gt.sides?.map (·.1)), ← hashed (gt.sides?.map (·.2)), ← hashed gt.goal?, ← hashed (gt.options?.map (·.1)),
    ← hashed (gt.options?.map (·.2)), gt.subject?.map toString, gt.pair?.map fun (a, b) => s!"{a} {b}")
  return s!"{known} {meant} {core.ngen.namePrefix} {core.ngen.idx} {core.nextMacroScope} {← getCurrMacroScope} {core.messages.toList.length} {numbers} {sizes} {blocks} {cases} {flags} {goals} {
    (← getEnv).header.moduleNames.size} {← getFileName} {← getOptions}"

/-- Carry out `step` with `run`, or take what came of it last time. -/
def resuming (step : Syntax) (run : TacticM Unit) : TacticM Unit := do
  let some range := step.getRangeWithTrailing? | run
  if distill.above.get (← getOptions) == 0 then return ← run
  let source := (← getFileMap).source
  let place ← placeOf
  let key := mixHash (hash (String.Pos.Raw.extract source 0 range.stop)) (hash place)
  let (new, old) ← kept.get
  if let some entry := new[key]? <|> old[key]? then
    let isSame := entry.stop == range.stop && entry.place == place && entry.step.structEq step &&
      String.Pos.Raw.substrEq source 0 entry.source 0 range.stop.byteIdx
    if isSame && (← entry.isChecked.get) then
      unless new.contains key do keep key entry
      -- The time counts as if it had been spent again.
      IO.addHeartbeats entry.heartbeats
      let _ ← withRestoreOrSaveFull (some ((), entry.after)) none (pure ())
      return
  let start ← IO.getNumHeartbeats
  let ((), after) ← withRestoreOrSaveFull none none run
  -- Lean stops a step when the text has changed, and what it has done until then is not the step.
  let stop? := (← readThe Core.Context).cancelTk?
  let isStopped : BaseIO Bool := match stop? with
    | some stop => stop.isSet
    | none => pure false
  if (← IO.checkCanceled) || (← isStopped) then return
  let isChecked ← IO.mkRef false
  let _ ← BaseIO.mapTask (t := (← getEnv).checked) fun _ => do unless ← isStopped do isChecked.set true
  keep key { source, step, stop := range.stop, place, after, heartbeats := (← IO.getNumHeartbeats) - start, isChecked }

end Distill.English
