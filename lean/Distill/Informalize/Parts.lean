import Distill.Informalize.PlannedStep

/-!
# The parts of a proof

"Suppose n = 1. … Conversely, suppose …" is one list of sentences, and a reader still sees two directions in it. Lean's goals say which
sentences belong to which: a step that leaves several goals begins as many parts, and each part goes on until its goal, and all that
came from it, is closed. `findParts` finds them from the goals alone, and `partsOfProof` says what each part shows, with the moves that
every other sentence is made of.

If the steps of two parts are mixed, or nothing is about one of the goals, there are no parts: the page then shows the steps as they are.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- What a step does to the goals. -/
structure GoalStep (γ : Type) where
  before : List γ
  after : List γ
  /-- It says which case comes next, so it begins a part and never ends one. -/
  isHeading : Bool := false
  /-- It is in the first of the parts that it makes: "Suppose n = 1" has the goal of one direction. "We show both directions" is above both. -/
  isInFirst : Bool := false
  deriving Inhabited

/-- The steps from `first` up to `last`, without it, which show `goal`. `madeBy` is the step that has made this goal. -/
structure FoundPart (γ : Type) where
  goal : γ
  first : Nat
  last : Nat
  madeBy : Nat
  isFinished : Bool
  children : Array (FoundPart γ) := #[]
  deriving Inhabited

section
variable {γ : Type} [BEq γ]

def GoalStep.closed (s : GoalStep γ) : List γ := s.before.filter (!s.after.contains ·)
def GoalStep.made (s : GoalStep γ) : List γ := s.after.filter (!s.before.contains ·)

/-- Where the steps end that show `goal`, from the step `start` on, and whether they do. Nothing, if one of them is about something else.
`others` are the goals of the parts after this one. -/
private def endOf? (steps : Array (GoalStep γ)) (goal : γ) (others : List γ) (start stop : Nat) : Option (Nat × Bool) := Id.run do
  let mut left := [goal]
  for i in [start:stop] do
    let some s := steps[i]? | break
    let closed := s.closed
    if closed.isEmpty then continue
    let goesOn := closed.any left.contains
    -- The first step of a part can also finish what the part before it has left.
    if !goesOn then if i == start then continue else return none
    -- The next part has begun, and what was left of this one was routine.
    if i > start && left.all closed.contains && ((s.isHeading && s.made.isEmpty) || closed.any others.contains) then return some (i, true)
    left := left.filter (!closed.contains ·) ++ s.made.filter (!others.contains ·)
    if left.isEmpty then return some (i + 1, true)
  return some (stop, false)

/-- The parts among the steps from `start` up to `stop`. -/
partial def findParts (steps : Array (GoalStep γ)) (start : Nat := 0) (stop : Nat := steps.size) : Array (FoundPart γ) := Id.run do
  let mut found := #[]
  let mut i := start
  while i < stop do
    let some s := steps[i]? | break
    let made := s.made
    if made.length ≥ 2 then if let some parts := partsFrom i made then
      found := found ++ parts
      i := (parts.back?.map (·.last)).getD (i + 1)
      continue
    i := i + 1
  return found
where
  /-- One part for each goal in `made`, in the order in which the steps show them. -/
  partsFrom (at_ : Nat) (made : List γ) : Option (Array (FoundPart γ)) := do
    let mut parts := #[]
    let mut left := made
    let mut i := at_ + 1
    let isInFirst := steps[at_]?.any (·.isInFirst)
    while !left.isEmpty do
      let isFirst := parts.isEmpty && isInFirst
      -- The first step that works on one of the goals says which one comes next.
      let next? := (List.range (stop - i)).findSome? fun j => do left.find? (← steps[i + j]?).closed.contains
      let goal ← if isFirst then left.head? else next?
      let others := left.filter (· != goal)
      let (last, isFinished) ← endOf? steps goal others i stop
      let first := if isFirst then at_ else i
      guard (last > first && (isFinished || others.isEmpty))
      parts := parts.push { goal, first, last, madeBy := at_, isFinished, children := findParts steps i last }
      left := others
      i := last
    return parts

end

/-- What a part shows, once it is shown and before that. -/
private def sayPart (ctx : ContextInfo) (made : ExtractedStep) (goal : MVarId) (hasHeading isConverse : Bool) : IO (Option (RichText × RichText)) := do
  let some after := made.mctxAfter.findDecl? goal | return none
  let before := (made.goalsBefore.head?.bind made.mctxBefore.findDecl?).elim {} (·.lctx)
  try ({ ctx with mctx := made.mctxAfter } : ContextInfo).runMetaM after.lctx <| withOptions (distill.describesObjects.set · true) do
    let mut claim ← instantiateMVars after.type
    -- What the step supposes in this part and not elsewhere is a condition of what the part shows.
    unless hasHeading do
      claim ← instantiateMVars (← mkForallFVars ((newlyIntroducedDeclsPlan before after.lctx).map (mkFVar ·.fvarId)) claim)
    if claim.hasExprMVar then return none
    let said ← Formula.of claim
    let shown ← Move.say (.claim #[said] #[] {} (if ← pure hasHeading <&&> (return !(← said.isFalse)) then .plain else if isConverse then .conversely else .stated) (closes := hasHeading))
    let announced ← Move.say (.prove said {})
    return some (shown.text, announced.text)
  catch _ => return none

/-- What the goal has been split into, if it says so itself. -/
private def splitInto (made : ExtractedStep) : Option Parts := do
  let goal ← made.mctxBefore.findDecl? (← made.goalsBefore.head?)
  match (instantiateMVarsCore made.mctxBefore goal.type).1.consumeMData.getAppFn.constName? with
  | some ``Iff => some .directions
  | some ``And => some .parts
  | _ => none

mutual

/-- A part in words, with those inside it. -/
private partial def sayFound (declName : Name) (ctx : ContextInfo) (steps : Array (PlannedStep × ExtractedStep)) (part : FoundPart MVarId)
    (isFirst : Bool) : IO (Option ProofPart) := do
  let some (_, made) := steps[part.madeBy]? | return none
  let hasHeading := steps[part.first]?.any (·.2.isCaseHeading)
  let some (shown, announced) ← sayPart ctx made part.goal hasHeading (!isFirst && splitInto made matches some .directions) | return none
  -- "We show both directions." A case says what it is about, and needs nothing above it.
  let lead ← match splitInto made with
    | some into => if isFirst && part.first == part.madeBy then (·.text) <$> ctx.runMetaM {} (Move.say (.split #[] into {})) else pure #[]
    | none => pure #[]
  let ids := (steps.extract part.first part.last).map fun (p, _) => makeDocumentId (toString declName) [p.idx]
  return some { steps := ids, hasHeading, lead, shown, announced, isFinished := part.isFinished, children := ← sayAll declName ctx steps part.children }

/-- "We show both directions" with one of them would be wrong, so either all parts that a step makes can be said or none. -/
private partial def sayAll (declName : Name) (ctx : ContextInfo) (steps : Array (PlannedStep × ExtractedStep)) (parts : Array (FoundPart MVarId)) :
    IO (Array ProofPart) := do
  let mut out := #[]
  for made in (parts.map (·.madeBy)).toList.eraseDups do
    let said ← (parts.filter (·.madeBy == made)).mapIdxM fun i p => sayFound declName ctx steps p (i == 0)
    if said.all (·.isSome) then out := out ++ said.filterMap id
  return out

end

/-- The parts of a proof whose steps are `planned`, with their steps by id. -/
def partsOfProof (declName : Name) (ctx : ContextInfo) (planned : Array PlannedStep) : IO (Array ProofPart) := do
  -- Without the goals of every step, nothing says where a part ends.
  let some steps := planned.mapM (·.primaryStep?) | return #[]
  -- What a proof in Lean shows is on the page by lines, and its cases are indented already.
  unless steps.all (·.sourceMode == .english) do return #[]
  let goalSteps := steps.mapIdx fun i s =>
    let context (mctx : MetavarContext) (g? : Option MVarId) := (g?.bind mctx.findDecl?).elim {} (·.lctx)
    let made := ({ before := s.goalsBefore, after := s.goalsAfter : GoalStep MVarId }).made
    let supposes := !(newlyIntroducedDeclsPlan (context s.mctxBefore s.goalsBefore.head?) (context s.mctxAfter made.head?)).isEmpty
    let isAbove := steps[i + 1]?.any (·.isCaseHeading) && !s.isCaseHeading
    { before := s.goalsBefore, after := s.goalsAfter, isHeading := s.isCaseHeading, isInFirst := s.isCaseHeading || (supposes && !isAbove) }
  let parts := findParts goalSteps
  -- "So n = 1." after the last case, when nothing is left to show: it says what the last part has shown.
  let isAfterwards (part : FoundPart MVarId) := part.isFinished && (goalSteps.extract part.last).all (·.before.isEmpty)
  let parts := match parts.back? with
    | some part => if isAfterwards part then parts.pop.push { part with last := steps.size } else parts
    | none => parts
  sayAll declName ctx (planned.zip steps) parts

end Distill.Informalize
