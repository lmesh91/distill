import Distill.Informalize.PlannedStep

/-!
# Saying things once

Each step is planned by itself, so two of them can say the same: "It suffices to show that P. We show
that P." This goes through the steps in order and leaves out what the last sentence has just said.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

private def isSame (a b : Formula) : Bool := a.expr.consumeMData == b.expr.consumeMData

/-- What the reader has just been told: facts, and the goal if the step says it. -/
private structure Said where
  facts : Array Formula := #[]
  goal? : Option Formula := none

private def Said.after (step : PlannedStep) : Said :=
  match step.action with
  | .move (.claim claims _ _ _ false) => { facts := claims }
  | .move (.suppose fact) => { facts := #[fact] }
  | .move (.introduce items) => { facts := items.filterMap fun | .fact f => some f | _ => none }
  | .move (.obtain _ facts _ _) => { facts }
  | .move (.reduce goal ..) => { goal? := some goal }
  | .branch goal? => { goal? }
  | _ => {}

/-- `∃ x, P x` with `x` as the object says `P x`. -/
private def saysExists (fact : Formula) (x property : Formula) : Bool :=
  let e := fact.expr.consumeMData
  e.isAppOfArity ``Exists 2 && (mkApp e.appArg! x.expr).headBeta == property.expr.consumeMData

/-- Put the steps inside `outer` in its place. The last one stands for the Lean that was written. -/
private def inPlaceOf (outer : PlannedStep) : Array PlannedStep :=
  outer.children.mapIdx fun i inner =>
    let inner := { inner with origin := outer.origin, folded := false }
    if i + 1 < outer.children.size then inner else
      { inner with primaryStep? := outer.primaryStep?, source := outer.source, admittedDeps := outer.admittedDeps }

/-- Leave out what was just said, in a list of steps and in the ones inside them. -/
partial def tidy (steps : Array PlannedStep) (goal? : Option Formula := none) : Array PlannedStep := Id.run do
  let mut out : Array PlannedStep := #[]
  let mut said : Said := { goal? }
  for step in steps do
    let mut new := #[step]
    match step.action with
    | .move (.prove goal _) =>
      -- A contradiction is not something to announce.
      if goal.expr.consumeMData.isFalse || said.goal?.any (isSame goal) then
        if !step.children.isEmpty then new := inPlaceOf step
    | .move (.obtain #[x] #[property] #[] r) =>
      if r.isNone && said.facts.back?.any (saysExists · x property) then
        new := #[{ step with action := .move (.obtain #[x] #[] #[] r) }]
    | _ => pure ()
    for step in new do
      let action := match step.action with
        | .move (.contradiction facts reason) =>
          .move (.contradiction (facts.filter fun f => !said.facts.any (isSame f)) reason)
        | a => a
      let inner? := match action with
        | .branch goal? => goal?
        | _ => none
      let step := { step with action, children := tidy step.children inner? }
      out := out.push step
      said := .after step
  return out

end Distill.Informalize
