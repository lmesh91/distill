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

/-- Put the steps inside `outer` in its place. The last one stands for the Lean that was written. Together they are where `outer` was, so that its first line,
such as `have h : P := by`, belongs to one of them. -/
private def inPlaceOf (outer : PlannedStep) : Array PlannedStep :=
  outer.children.mapIdx fun i inner =>
    let spans := if outer.children.size == 1 then outer.spans else if i == 0 then
        match outer.spans[0]?, inner.spans[0]? with
        | some whole, some first => inner.spans.set! 0 { first with startLine := whole.startLine, startChar := whole.startChar }
        | _, _ => inner.spans
      else inner.spans
    let inner := { inner with origin := outer.origin, folded := false, spans }
    if i + 1 < outer.children.size then inner else
      { inner with primaryStep? := outer.primaryStep?, source := outer.source, admittedDeps := outer.admittedDeps }

/-- `steps` without a last one that only says what the one before has shown, as `rwa` ends. -/
private def withoutEcho (steps : Array PlannedStep) : Array PlannedStep := Id.run do
  let (some before, some last) := (steps[steps.size - 2]?, steps.back?) | return steps
  let (.move (.claim #[claim] facts reason manner false), .move (.claim #[goal] #[fact] r _ true)) := (before.action, last.action)
    | return steps
  unless steps.size > 1 && r.isNone && isSame claim goal && isSame fact goal && before.children.isEmpty do return steps
  let both := { before.mergedWith last (.claim #[goal] facts reason manner true) with trace := before.trace }
  -- `rwa` is one tactic, and `simp at h` with `exact h` in the next line are two.
  let isOneTactic := before.spans.all fun a => last.spans.any fun b => b.contains a
  return steps.pop.pop.push <| if isOneTactic then { both with source := last.source, spans := last.spans } else both

/-- "x ∈ A, y ∈ B, and y ∈ C. So x ∈ A and y ∈ B and y ∈ C." says the same twice, where the second one is what there was to show. -/
private def withoutSecondList (steps : Array PlannedStep) : Array PlannedStep := Id.run do
  let (some before, some last) := (steps[steps.size - 2]?, steps.back?) | return steps
  let (.move (.claim claims facts reason manner false), .move (.claim #[goal] _ r _ true)) := (before.action, last.action) | return steps
  let said := claims.flatMap fun c => c.conjuncts.map (·.consumeMData)
  unless steps.size > 1 && claims.size > 1 && r.isNone && before.children.isEmpty && last.children.isEmpty && before.sourceMode == .lean && last.sourceMode == .lean do return steps
  -- What is not in the goal is news.
  let goals := goal.conjuncts.map (·.consumeMData)
  unless goals.all said.contains && said.all goals.contains do return steps
  return steps.pop.pop.push { before.mergedWith last (.claim #[goal] facts reason manner true) with details := before.details ++ last.details, trace := before.trace }

/-- "We show that P" does not end with a step that says "We show that P", but with the parts of it. -/
private def withoutSecondStart (step : PlannedStep) : Array PlannedStep := Id.run do
  let (.move (.prove goal _), some last) := (step.action, step.children.back?) | return step.children
  let .move (.prove again _) := last.action | return step.children
  if isSame goal again && !last.children.isEmpty then step.children.pop ++ inPlaceOf last else step.children

/-- Whether a single step shows the goal. -/
private def closesAlone (goal : Formula) (steps : Array PlannedStep) : Bool :=
  steps.size == 1 && steps.any fun step => match step.action with
    | .move (.claim #[claim] _ _ _ true) => isSame claim goal
    | _ => false

/-- "It suffices to show that P. We already know that P." is "Since P, …" about the goal itself. -/
private def withoutDetour (steps : Array PlannedStep) : Array PlannedStep := Id.run do
  let (some before, some last) := (steps[steps.size - 2]?, steps.back?) | return steps
  let (.move (.reduce goal r #[]), .move (.claim #[claim] _ r' .known true)) := (before.action, last.action) | return steps
  let some whole := before.primaryStep?.bind fun step => step.goalsBefore.head?.bind (goalFormula? step.mctxBefore) | return steps
  unless steps.size > 1 && r.isNone && r'.isNone && isSame goal claim && !isSame goal whole do return steps
  return steps.pop.pop.push (before.mergedWith last (.claim #[whole] #[claim] {} .plain true))

/-- Whether `fact` says that there are `objects` with these `properties`, and nothing else. -/
private def saysExactly (fact : Formula) (objects properties : Array Formula) : Bool :=
  let rec body? (e : Expr) : List Formula → Option Expr
    | [] => some e
    | x :: xs => match e.consumeMData.getAppFnArgs with
      | (``Exists, #[_, p]) => body? (p.beta #[x.expr.consumeMData]) xs
      | _ => none
  match body? fact.expr objects.toList with
  | none => false
  | some body =>
    let known := ({ fact with expr := body } : Formula).conjuncts.map (·.consumeMData)
    let said := properties.flatMap fun p => p.conjuncts.map (·.consumeMData)
    known.all said.contains && said.all known.contains

/-- "Since a is even, there is an integer k with a = 2k. Let k be such an integer." is "Since a is even, we can choose k such that a = 2k." -/
private def withChosen (steps : Array PlannedStep) : Array PlannedStep :=
  steps.foldl (init := #[]) fun out step => Id.run do
    let some before := out.back? | return out.push step
    -- "Let a be such that there is a b with a = 2b. Let b be such that a = 2b."
    if let .move (.obtain xs #[inner] sources reason) := before.action then if let .move (.obtain ys properties #[] r) := step.action then
      if saysExactly inner ys properties && r.isNone && !properties.isEmpty && before.sourceMode == .lean && step.sourceMode == .lean &&
          before.children.isEmpty && step.children.isEmpty then
        return out.pop.push { before.mergedWith step (.obtain (xs ++ ys) properties sources reason) with details := before.details ++ step.details }
    -- "Let p ∈ A × B. Let x and y be such that p = (x, y)." is "Let (x, y) ∈ A × B."
    if let .move (.introduce items) := before.action then if let .move (.obtain _ #[property] #[] r) := step.action then
      let last? := match items.back?, items.pop.back? with
        | some (.member fact), _ => some (fact, items.pop)
        | some (.fact fact), some (.object x _) => if fact.expr.isAppOfArity ``Membership.mem 5 && fact.expr.appArg! == x.expr then some (fact, items.pop.pop) else none
        | _, _ => none
      if let (some (fact, items), some (_, p, value), true) := (last?, property.expr.consumeMData.eq?, r.isNone) then
        -- Taking `p` apart gives it another identity, and it keeps its name.
        let named (f : Formula) (x : Expr) := x.consumeMData.fvarId?.bind fun x => (f.lctx.find? x).map (·.userName)
        let thing := fact.expr.appArg!.consumeMData
        let isPair := fact.expr.isAppOfArity ``Membership.mem 5 && thing.isFVar && (named fact thing).isSome && named fact thing == named property p && value.consumeMData.getAppFn.isConst
        let pair := fact.expr.replaceFVar thing value
        -- Where `p` is still there after the step, something below can be about it.
        let isGone := step.primaryStep?.all fun s => s.goalsAfter.all fun g => (s.mctxAfter.findDecl? g).all fun d =>
          !d.lctx.any fun d => !d.isImplementationDetail && some d.userName == named fact thing
        if isPair && isGone && !pair.containsFVar thing.fvarId! && !pair.containsFVar p.consumeMData.fvarId! && (collectFVars {} pair).fvarIds.all property.lctx.contains &&
            before.sourceMode == .lean && step.sourceMode == .lean && step.children.isEmpty then
          return out.pop.push { before.mergedWith step (.introduce (items.push (.member { property with expr := pair }))) with children := before.children, details := before.details ++ step.details }
    let .move (.claim #[claim] facts reason .plain false) := before.action | return out.push step
    let .move (.obtain objects properties #[] r) := step.action | return out.push step
    unless saysExactly claim objects properties && r.isNone && !properties.isEmpty && !(facts.isEmpty && reason.isNone) do return out.push step
    unless before.sourceMode == .lean && step.sourceMode == .lean && before.children.isEmpty && step.children.isEmpty do return out.push step
    return out.pop.push { before.mergedWith step (.obtain objects properties facts reason) with details := before.details ++ step.details, trace := before.trace ++ step.trace }

/-- "We show that if P then Q. Suppose that P. Since P, Q by algebra." is "If P, then Q, by algebra", and how it is shown is the detail. -/
private def inOneConditional (step : PlannedStep) : PlannedStep := Id.run do
  let (.move (.prove goal _), #[begins, ends]) := (step.action, step.children) | return step
  let (.move (.introduce #[.fact given]), .move (.claim #[claim] facts reason .plain true)) := (begins.action, ends.action) | return step
  let .forallE _ p q _ := goal.expr.consumeMData | return step
  -- Only one idea, and one that has a name
  unless !q.hasLooseBVars && p == given.expr.consumeMData && q == claim.expr.consumeMData && reason.method?.isSome && reason.theorems.isEmpty do return step
  unless step.sourceMode == .lean && begins.children.isEmpty && ends.children.isEmpty && !step.isAdmitted do return step
  let others := facts.filter fun f => !isSame f given
  return { step with action := .move (.claim #[goal] others reason .plain false), children := #[], details := step.children ++ step.details }

/-- Leave out what was just said, in a list of steps and in the ones inside them. -/
partial def tidy (steps : Array PlannedStep) (goal? : Option Formula := none) : Array PlannedStep := Id.run do
  let mut out : Array PlannedStep := #[]
  let mut said : Said := { goal? }
  for step in withoutSecondList (withChosen (withoutDetour steps)) do
    let children := withoutEcho (withoutSecondStart step)
    let saysNothing (step : PlannedStep) := step.sourceMode == .lean && step.children.isEmpty && step.details.isEmpty &&
      match step.action with | .move m => m.saysNothing | _ => false
    -- A name for a part of a known fact is there for Lean. It stays if more than one step is left, since each line of Lean belongs to one.
    let telling := children.filter (!saysNothing ·)
    let children := if telling.size == 1 then telling else children
    let step := inOneConditional { step with children }
    -- `show P` with a block under it is how the author has put it.
    let isShown := step.isAnnounced || step.primaryStep?.any (·.stx.isOfKind ``Parser.Tactic.show)
    let mut new := #[step]
    match step.action with
    | .move (.prove goal _) =>
      -- A contradiction is not something to announce.
      -- Neither is what a single step shows, if that is all there is.
      if goal.expr.consumeMData.isFalse || said.goal?.any (isSame goal) || closesAlone goal children && !isShown then
        if !step.children.isEmpty then new := inPlaceOf step
    | .move (.obtain #[x] #[property] #[] r) =>
      let isValue := property.expr.eq?.any fun (_, y, value) => y.consumeMData == x.expr && !value.containsFVar x.expr.fvarId!
      -- "Let b be such that b = 3a + 4"
      if let (true, true, some (_, _, value)) := (r.isNone, x.expr.isFVar && isValue, property.expr.eq?) then
        new := #[{ step with action := .move (.define #[x] #[{ property with expr := value }]) }]
      else if r.isNone && said.facts.back?.any (saysExists · x property) then
        new := #[{ step with action := .move (.obtain #[x] #[] #[] r) }]
    | _ => pure ()
    for step in new do
      let action := match step.action with
        | .move (.contradiction facts reason) =>
          -- Neither are the parts of what was just said, if all of it is meant.
          let just := (facts.filter fun f => said.facts.any (isSame f)).flatMap fun f => f.conjuncts.map (·.consumeMData)
          .move (.contradiction (facts.filter fun f => !f.conjuncts.all fun p => just.contains p.consumeMData) reason)
        | a => a
      let inner? := match action with
        | .branch goal? => goal?
        | _ => none
      let step := { step with action, children := tidy step.children inner?, details := tidy step.details }
      out := out.push step
      said := .after step
  return out

end Distill.Informalize
