import Distill.Informalize.PlannedStep
import Distill.Core.Arithmetic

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
      let children := findParts steps i last
      -- "Case 2" of three splits what the first case has left, and the third is next to it and not inside of it.
      let isNextCase := steps[at_]?.any (·.isHeading) && steps[i]?.any (·.isHeading) && children[0]?.any (·.first == i)
      parts := if isNextCase then parts ++ children else parts.push { goal, first, last, madeBy := at_, isFinished, children }
      left := others
      i := last
    return parts

end

/-- What a term is applied to, for `supposedBetween?` -/
private inductive Argument where
  /-- A term, with what the binders around it are -/
  | term (e : Expr) (binders : List Bool)
  /-- What a fact has been taken apart into: it is supposed if the fact is. -/
  | part (isSupposed : Bool)

/-- What is supposed on the way from `start` to `goal`, two goals of `mctx`. In `byCases (fun h => ?a) (fun h => ?b)`, the fact `h` is supposed, and in
`(fun h => ?a) proof` it is derived: a sentence such as "If n ≥ 3, then 8 divides a^n" says both at once. Nothing, if there is no such way. -/
private partial def supposedBetween? (mctx : MetavarContext) (start goal : MVarId) : Option (Array FVarId) :=
  (ofGoal start [] |>.run {}).1
where
  /-- `binders` are the `fun`s around a term, the innermost first, and whether what they name is supposed. -/
  isSupposed (e : Expr) (binders : List Bool) : Bool := match e with
    | .bvar i => binders[i]?.getD false
    | _ => false
  ofGoal (g : MVarId) (args : List Argument) : StateM (Std.HashSet MVarId) (Option (Array FVarId)) := do
    if g == goal then return some #[]
    if (← get).contains g then return none
    modify (·.insert g)
    if let some later := mctx.getDelayedMVarAssignmentCore? g then
      let some found ← ofGoal later.mvarIdPending [] | return none
      let named := later.fvars.toList.zip args |>.filterMap fun (x, a) => match a with
        | .term e binders => if isSupposed e binders then some x.fvarId! else none
        | .part _ => none
      return some (named.toArray ++ found)
    let some value := mctx.eAssignment.find? g | return none
    ofTerm value [] args
  ofTerm (e : Expr) (binders : List Bool) (args : List Argument) : StateM (Std.HashSet MVarId) (Option (Array FVarId)) := do
    if !e.hasExprMVar && args.isEmpty then return none
    match e with
    | .mdata _ e | .proj _ _ e => ofTerm e binders args
    | .app f a => ofTerm f binders (.term a binders :: args)
    | .letE _ _ _ b _ => ofTerm b (false :: binders) args
    | .lam _ _ b _ => match args with
      | [] => ofTerm b (true :: binders) []
      | .term .. :: args => ofTerm b (false :: binders) args
      | .part isSupposed :: args => ofTerm b (isSupposed :: binders) args
    | .mvar g =>
      if let some found ← ofGoal g args then return some found
      ofArgs args
    | .const c _ =>
      -- `And.casesOn fact fun h1 h2 => …`. A fact "P or Q" is not taken apart like this: each of its cases supposes something.
      if [``And, ``Exists, ``Subtype].contains c.getPrefix then
        -- The parameters and the motive come first.
        let (major, minor) := if c matches .str _ "rec" then (4, 3) else (3, 4)
        if let (some (Argument.term fact binders), some (Argument.term use around)) := (args[major]?, args[minor]?) then
          let isGiven := isSupposed fact binders
          if let some found ← ofTerm use around ([.part isGiven, .part isGiven] ++ args.drop 5) then return some found
      -- `have ⟨h1, h2⟩ := fact` is a match with one way through it: a motive, the fact and a function of its parts, and nothing else.
      if (c matches .str ..) && c.getString!.startsWith "match_" then
        if let .term use around :: .term fact binders :: .term motive _ :: _ := args.reverse then
          if use.isLambda && !fact.isLambda && motive.isLambda then
            let isGiven := isSupposed fact binders
            if let some found ← ofTerm use around (List.replicate use.getNumHeadLambdas (.part isGiven)) then return some found
      ofArgs args
    | _ => ofArgs args
  ofArgs (args : List Argument) : StateM (Std.HashSet MVarId) (Option (Array FVarId)) := do
    for a in args do if let .term e binders := a then
      if let some found ← ofTerm e binders [] then return some found
    return none

/-- What `goal` supposes that the goal before did not: what its author has supposed, and not what follows from that. -/
private def supposed (made : ExtractedStep) (goal : MVarId) : Array LocalDecl := Id.run do
  let some after := made.mctxAfter.findDecl? goal | return #[]
  let before := (made.goalsBefore.head?.bind made.mctxBefore.findDecl?).elim {} (·.lctx)
  let new := newlyIntroducedDeclsPlan before after.lctx
  let some given := made.goalsBefore.head?.bind (supposedBetween? made.mctxAfter · goal) | return new
  let mut kept := #[]
  let mut needed : FVarIdSet := (collectFVars {} (instantiateMVarsCore made.mctxAfter after.type).1).fvarSet
  for d in new.reverse do
    unless given.contains d.fvarId || needed.contains d.fvarId do continue
    kept := kept.push d
    needed := (collectFVars {} (instantiateMVarsCore made.mctxAfter d.type).1).fvarSet.foldl (·.insert ·) needed
  return kept.reverse

/-- Whether `said` is enough for `facts`: then what is shown from them is shown from it. -/
private def isEnoughFor (said : Expr) (facts : Array LocalDecl) : MetaM Bool := do
  let given ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => pure !d.isImplementationDetail <&&> isProp d.type
  facts.allM fun fact => do isClearFrom ((← given.mapM (instantiateMVars ·.type)).push said) (← instantiateMVars fact.type)

/-- What a part shows, once it is shown and before that. `saidAs?` is what its first sentence supposes, in the words of the author. -/
private def sayPart (ctx : ContextInfo) (made : ExtractedStep) (goal : MVarId) (hasHeading isConverse : Bool) (saidAs? : Option Expr) :
    IO (Option (RichText × RichText)) := do
  let some after := made.mctxAfter.findDecl? goal | return none
  let before := (made.goalsBefore.head?.bind made.mctxBefore.findDecl?).elim {} (·.lctx)
  try ({ ctx with mctx := made.mctxAfter } : ContextInfo).runMetaM after.lctx <| withOptions (distill.describesObjects.set · true) do
    let mut claim ← instantiateMVars after.type
    -- What the step supposes in this part and not elsewhere is a condition of what the part shows.
    unless hasHeading do
      let facts := supposed made goal
      let instances ← getLocalInstances
      let ofAuthor? ← saidAs?.filterM fun said => pure (!said.hasExprMVar && (collectFVars {} said).fvarIds.all before.contains) <&&>
        facts.allM (isProp ·.type) <&&> withLCtx before instances (isEnoughFor said facts)
      claim ← match ofAuthor? with
        | some said => mkArrow said claim
        | none => instantiateMVars (← mkForallFVars (facts.map (mkFVar ·.fvarId)) claim)
    if claim.hasExprMVar then return none
    let said ← Formula.of claim
    let shown ← Move.say (.claim #[said] #[] {} (if ← pure hasHeading <&&> (return !(← said.isFalse)) then .plain else if isConverse then .conversely else .stated) (closes := hasHeading))
    let announced ← Move.say (.prove said {})
    return some (shown.text, announced.text)
  catch _ => return none

/-- Whether `step` says "if P, then …", where `P` is what the case `goal` supposes. The step after it, `made`, has begun the case for what follows from that. -/
private def saysConditionOf (step made : ExtractedStep) (goal : MVarId) : Bool := Id.run do
  let context (mctx : MetavarContext) (g? : Option MVarId) := (g?.bind mctx.findDecl?).elim {} (·.lctx)
  let new := newlyIntroducedDeclsPlan (context step.mctxBefore step.goalsBefore.head?) (context step.mctxAfter step.goalsAfter.head?)
  let #[fact] := supposed made goal | return false
  let condition := (instantiateMVarsCore made.mctxAfter fact.type).1
  return new.any fun d => match (instantiateMVarsCore step.mctxAfter d.type).1.consumeMData with
    | .forallE _ p q _ => !q.hasLooseBVars && p.consumeMData == condition.consumeMData
    | _ => false

/-- The part that begins with `part.madeBy`, with the sentence before that if the case is supposed there. -/
private def FoundPart.withCondition (steps : Array ExtractedStep) (stop : Nat) (part : FoundPart MVarId) : FoundPart MVarId := Id.run do
  unless part.first == part.madeBy && part.first > stop do return part
  let (some step, some made) := (steps[part.first - 1]?, steps[part.madeBy]?) | return part
  return if !made.isCaseHeading && saysConditionOf step made part.goal then { part with first := part.first - 1 } else part

/-- Every case begins where it is supposed. `stop` is the first step that can belong to one of `parts`. -/
private partial def withConditions (steps : Array ExtractedStep) (stop : Nat) (parts : Array (FoundPart MVarId)) : Array (FoundPart MVarId) := Id.run do
  let mut out := #[]
  let mut stop := stop
  for part in parts do
    let part := part.withCondition steps stop
    -- The first sentence of a part is what the part itself is about.
    out := out.push { part with children := withConditions steps (part.first + 1) part.children }
    stop := part.last
  return out

/-- What the goal has been split into, if it says so itself. -/
private def splitInto (made : ExtractedStep) : Option Parts := do
  let goal ← made.mctxBefore.findDecl? (← made.goalsBefore.head?)
  match (instantiateMVarsCore made.mctxBefore goal.type).1.consumeMData.getAppFn.constName? with
  | some ``Iff => some .directions
  | some ``And => some .parts
  | _ => none

mutual

/-- A part in words, with those inside it. -/
private partial def sayFound (declName : Name) (path : List Nat) (ctx : ContextInfo) (steps : Array (PlannedStep × ExtractedStep)) (part : FoundPart MVarId)
    (isFirst : Bool) : IO (Option ProofPart) := do
  let some (_, made) := steps[part.madeBy]? | return none
  let hasHeading := steps[part.first]?.any (·.2.isCaseHeading)
  let isConverse := !isFirst && splitInto made matches some .directions
  let some (shown, announced) ← sayPart ctx made part.goal hasHeading isConverse (steps[part.first]?.bind (·.2.caseSaidAs?)) | return none
  -- "We show both directions." A case says what it is about, and needs nothing above it.
  let lead ← match splitInto made with
    | some into => if isFirst && !hasHeading && part.first ≤ part.madeBy then (·.text) <$> ctx.runMetaM {} (Move.say (.split #[] into {})) else pure #[]
    | none => pure #[]
  let ids := (steps.extract part.first part.last).map fun (p, _) => makeDocumentId (toString declName) (path ++ [p.idx])
  return some { steps := ids, hasHeading, lead, shown, announced, isFinished := part.isFinished, children := ← sayAll declName path ctx steps part.children }

/-- "We show both directions" with one of them would be wrong, so either all parts that a step makes can be said or none. -/
private partial def sayAll (declName : Name) (path : List Nat) (ctx : ContextInfo) (steps : Array (PlannedStep × ExtractedStep)) (parts : Array (FoundPart MVarId)) :
    IO (Array ProofPart) := do
  let mut out := #[]
  for made in (parts.map (·.madeBy)).toList.eraseDups do
    let said ← (parts.filter (·.madeBy == made)).mapIdxM fun i p => sayFound declName path ctx steps p (i == 0)
    if said.all (·.isSome) then out := out ++ said.filterMap id
  return out

end

/-- The directions and cases among `planned` whose steps are not indented under them -/
private def partsInLine (declName : Name) (ctx : ContextInfo) (planned : Array PlannedStep) (path : List Nat := []) : IO (Array ProofPart) := do
  -- Without the goals of every step, nothing says where a part ends.
  let some steps := planned.mapM (·.primaryStep?) | return #[]
  -- What a proof in Lean shows is on the page by lines, and its cases are indented already.
  unless steps.all (·.sourceMode == .english) do return #[]
  let goalSteps := steps.mapIdx fun i s =>
    let context (mctx : MetavarContext) (g? : Option MVarId) := (g?.bind mctx.findDecl?).elim {} (·.lctx)
    let made := ({ before := s.goalsBefore, after := s.goalsAfter : GoalStep MVarId }).made
    let supposes := !(newlyIntroducedDeclsPlan (context s.mctxBefore s.goalsBefore.head?) (context s.mctxAfter made.head?)).isEmpty
    -- "We consider two cases." makes the goals of the cases below it. After "Suppose n ≥ 2.", the first case makes them itself, and the sentence is in a direction.
    let splits (s : ExtractedStep) := ({ before := s.goalsBefore, after := s.goalsAfter : GoalStep MVarId }).made.length ≥ 2
    let isAbove := steps[i + 1]?.any (fun next => next.isCaseHeading && !splits next) && !s.isCaseHeading
    { before := s.goalsBefore, after := s.goalsAfter, isHeading := s.isCaseHeading, isInFirst := s.isCaseHeading || (supposes && !isAbove) }
  let parts := findParts goalSteps
  -- "So n = 1." after the last case, when nothing is left to show: it says what the last part has shown.
  let isAfterwards (part : FoundPart MVarId) := part.isFinished && (goalSteps.extract part.last).all (·.before.isEmpty)
  let parts := match parts.back? with
    | some part => if isAfterwards part then parts.pop.push { part with last := steps.size } else parts
    | none => parts
  sayAll declName path ctx (planned.zip steps) (withConditions steps 0 parts)

/-- The cases with steps indented under them, by the id of the heading, and what is in any steps that are indented. The heading says what the case is about, and here is what
the steps show. -/
private partial def casesWithin (declName : Name) (ctx : ContextInfo) (planned : Array PlannedStep) (path : List Nat := []) : IO (Array ProofPart) := do
  let mut out := #[]
  for step in planned do
    let path := path ++ [step.idx]
    let isCase := step.action matches .move (.case ..) || step.primaryStep?.any (·.isCaseHeading)
    if let (true, some first) := (isCase, step.children[0]?.bind (·.primaryStep?)) then if let some goal := first.goalsBefore.head? then
      let made := { first with mctxAfter := first.mctxBefore }
      if let some (shown, announced) ← sayPart first.ctx made goal true false none then
        out := out.push { steps := #[makeDocumentId (toString declName) path], hasHeading := true, shown, announced, isFinished := !step.isAdmitted }
    out := out ++ (← partsInLine declName ctx step.children path) ++ (← casesWithin declName ctx step.children path)
  return out

/-- The parts of a proof whose steps are `planned`, with their steps by id. One with a single step is a case whose steps are indented under it. -/
def partsOfProof (declName : Name) (ctx : ContextInfo) (planned : Array PlannedStep) : IO (Array ProofPart) :=
  return (← partsInLine declName ctx planned) ++ (← casesWithin declName ctx planned)

end Distill.Informalize
