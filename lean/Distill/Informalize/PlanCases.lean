import Distill.Informalize.Extract
import Distill.Informalize.PlanTerm

/-!
# Tactics that take something apart, or show a goal in part

What `obtain`, `rcases`, `rintro`, `cases`, `induction` and `by_cases` did is read from the proof that
they made, and the names from the goals that they left. `refine`, `use`, `left` and `constructor` make
a proof with holes: `planPartial` says the part that is there.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- The goals that a step made out of its first one. -/
def ExtractedStep.newGoals (step : ExtractedStep) : List MVarId :=
  step.goalsAfter.take (step.goalsAfter.length + 1 - step.goalsBefore.length)

/-- Lean gives a hypothesis a new identity when it only replaces a variable in it. That is not news. -/
private def isOnlyReplaced (vanished : Array LocalDecl) (d : LocalDecl) : MetaM Bool := do
  if hasMadeUpName d then return false
  let some old := vanished.find? (·.userName == d.userName) | return false
  return (← isProp old.type) == (← isProp d.type)

/-- Go to `goal` with the variables that are no longer there, since what replaced them mentions them.
`k` gets what is new. -/
private def inCase [Inhabited α] (before : LocalContext) (goal : MetavarDecl) (taken : Array Expr)
    (k : Array LocalDecl → MetaM α) : MetaM α := do
  let vanished := before.foldl (init := #[]) fun out d =>
    if d.isImplementationDetail || goal.lctx.contains d.fvarId then out else out.push d
  let lctx := vanished.foldl (·.addDecl ·) goal.lctx
  withLCtx lctx goal.localInstances do
    withLCtx (← withReadableNames lctx) goal.localInstances do
      let replaced := vanished.filter fun d => !taken.any (·.consumeMData == d.toExpr)
      let added ← (newlyIntroducedDeclsPlan before goal.lctx).filterM fun d => return !(← isOnlyReplaced replaced d)
      -- An instance such as `Classical.dec` is not news either.
      let added ← added.filterM fun d => return (← isClass? d.type).isNone
      k (← added.mapM (·.fvarId.getDecl))

/-- A case that a tactic made. After the pattern `rfl`, the equation is only in the statement that was
taken apart. -/
private def readTacticCase (before : LocalContext) (old : Expr) (goal : MetavarDecl) (targets : Array Expr)
    (statement? : Option Expr) (a : Alternative) (named : Array Name) : MetaM GivenCase :=
  inCase before goal targets fun added => do
    let added := added.filter (!named.contains ·.userName)
    let case_ ← readCase targets a added
    let lost := before.foldl (init := #[]) fun out d =>
      if d.isImplementationDetail || goal.lctx.contains d.fvarId ||
        targets.any (·.consumeMData == d.toExpr) || goal.lctx.usesUserName d.userName then out else out.push d
    if lost.isEmpty && !case_.facts.isEmpty then return case_
    if let some statement := statement? then
      let equations ← equationsIn statement (← case_.objects.mapM fun x => pure x.expr)
      let equations := equations.filter fun e => !case_.facts.any e.same
      if !equations.isEmpty then return { case_ with facts := case_.facts ++ equations }
    -- What the variable became can be seen in the goal.
    let mut facts := case_.facts
    for d in lost do
      if ← isProp d.type then continue
      let value ← mkFreshExprMVar d.type
      if ← isDefEq (old.replaceFVar d.toExpr value) goal.type then
        let value ← instantiateMVars value
        if !value.hasExprMVar && value != d.toExpr then facts := facts.push (← Formula.of (← mkEq d.toExpr value))
    return { case_ with facts }

/-- After `fun x h => …`, what is taken apart, and the variables before it. -/
private partial def openIntros [Inhabited α] (value : Expr) (k : Array Expr → Elimination → MetaM (Option α)) :
    MetaM (Option α) :=
  go value #[]
where
  go (value : Expr) (xs : Array Expr) : MetaM (Option α) := do
    if let some elimination ← elimination? value then return ← k xs elimination
    let value := value.consumeMData.headBeta
    if !value.isLambda then return none
    lambdaBoundedTelescope value 1 fun x body => go body (xs ++ x)

/-- Moves, and the cases that the last of them makes. -/
abbrev Planned := Array (Move Formula Reason) × Array Branch

/-- `goal` was changed to `goals` by taking the targets of `elimination` apart, after introducing `xs`. -/
private def planTargets (declName : Name) (step : ExtractedStep) (before : MetavarDecl)
    (goals : Array MetavarDecl) (xs : Array Expr) (elimination : Elimination) : MetaM (Option Planned) := do
  let targets := elimination.targets
  let alternatives := elimination.alternatives
  let types ← targets.mapM fun t => do instantiateMVars (← inferType t)
  let isTarget (x : Expr) := targets.any (·.consumeMData == x)
  let named ← (xs.filter (!isTarget ·)).mapM (·.fvarId!.getUserName)
  let mut old ← instantiateMVars before.type
  for x in xs do
    let .forallE _ _ b _ ← whnf old | break
    old := b.instantiate1 x
  let towardsFalse := goals.size == 1 && !xs.isEmpty && old.consumeMData.isFalse
  let intros ← withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) do
    introMoves (← xs.mapM (·.fvarId!.getDecl)) towardsFalse
  if goals.isEmpty then
    if !alternatives.isEmpty then return none
    return some (intros.push (← contradictionBy declName targets), #[])
  -- Lean showed itself that some cases cannot be, and there are no words for that.
  if goals.size < alternatives.size then return none
  -- `rcases` can go on in the cases that it makes, so there can be more goals than alternatives.
  let isFact ← types.allM isProp
  let statements ← match isFact, types with
    | true, #[type] => if goals.size == 1 then pure #[type] else disjuncts type
    | _, _ => pure #[]
  let lctx ← getLCtx
  let mut cases : Array (MetavarDecl × GivenCase) := #[]
  for goal in goals, i in [0:goals.size] do
    let a := if goals.size == alternatives.size then alternatives[i]! else
      { isHypothesis := #[], values := #[], goal := default, proof := default }
    let statement? := if statements.size == goals.size then statements[i]? else none
    cases := cases.push (goal, ← readTacticCase lctx old goal targets statement? a named)
  if let #[(_, only)] := cases then
    if !elimination.isInduction then
      let some moves ← inCase lctx goals[0]! targets fun _ => openTargets declName targets types only | return none
      let goal : Formula := { expr := goals[0]!.type, lctx := goals[0]!.lctx, mctx := ← getMCtx }
      return some (intros ++ moves, if step.hasAlternatives then #[{ goal, isOnly := true }] else #[])
  if !elimination.isInduction && cases.any (·.2.isEmpty) then return none
  let isStrong ← isStrongInduction (cases.map (·.2))
  let start := intros ++ (← beforeCases declName targets types elimination.isInduction goals.size isStrong)
  -- "We proceed by strong induction on n. Suppose that P m for every m < n." There is only this step, and `n` is still `n`.
  if elimination.isInduction && isStrong then if let #[(goal, only)] := cases then
    let known ← targets.filterMapM fun t => match t.consumeMData with
      | .fvar x => some <$> x.getUserName
      | _ => return none
    let only := { only with objects := only.objects.filter fun x => match x.expr.consumeMData with
      | .fvar x => !(goal.lctx.find? x).any fun (d : LocalDecl) => known.contains d.userName
      | _ => true }
    let goal : Formula := { expr := goal.type, lctx := goal.lctx, mctx := ← getMCtx }
    return some (start ++ #[.introduce (only.objects.map (Intro.object ·) ++ only.hypotheses.map (Intro.fact ·))],
      if step.hasAlternatives then #[{ goal, isOnly := true }] else #[])
  if elimination.isInduction && !step.hasAlternatives then if let #[(_, only)] := cases then
    return some (start ++ (only.asBranch true (← Formula.of before.type)).2, #[])
  let general ← Formula.of before.type
  let branches ← cases.mapM fun (goal, case_) => do
    let goal : Formula := { expr := goal.type, lctx := goal.lctx, mctx := ← getMCtx }
    if !elimination.isInduction then
      return { goal, gives := { facts := case_.facts, objects := case_.names } : Branch }
    let start := (case_.asBranch true general).2
    return {
      goal, induction? := some !case_.hypotheses.isEmpty, introSpan := step.span
      intro := start.flatMap fun | .introduce items => items | _ => #[]
      hypothesisFor? := start.findSome? fun | .supposeFor x => some x | _ => none }
  return some (start, branches)

/-- The moves of a tactic that takes something apart, with its cases. `none` if it is another tactic,
or if there are no words for it. -/
def planCases (declName : Name) (step : ExtractedStep) : IO (Option Planned) := do
  let some proof := step.assignedExpr? | return none
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return none
  let goals := step.newGoals.toArray.filterMap step.mctxAfter.findDecl?
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    openIntros proof (planTargets declName step before goals)

/-! ## Proofs with holes -/

/-- Claim what `shown` proves, one fact at a time. -/
private partial def claimParts (declName : Name) (claim shown : Expr) : MetaM (Array (Move Formula Reason)) := do
  if let (``And.intro, #[a, b, p, q]) := shown.consumeMData.getAppFnArgs then
    return (← claimParts declName a p) ++ (← claimParts declName b q)
  if shown.consumeMData.isFVar then return #[]
  let (cited, reason) ← analyzeProofTerm declName (← getLCtx) claim shown
  return #[.claim #[← Formula.of claim] (← cited.mapM (Formula.of ·)) reason .plain (closes := false)]

/-- Say the part of `proof : goal` that is there. `none` if it has another form. -/
partial def planPartial (declName : Name) (goal proof : Expr) : MetaM (Option (Array (Move Formula Reason))) := do
  let proof := proof.consumeMData.headBeta
  if proof.getAppFn.isMVar then return some #[]
  if proof.isLambda then
    return ← lambdaBoundedTelescope proof proof.getNumHeadLambdas fun xs body => do
      withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) do
        let mut goal := goal
        for x in xs do
          let .forallE _ _ b _ ← whnf goal | return none
          goal := b.instantiate1 x
        let some rest ← planPartial declName goal body | return none
        return some ((← introMoves (← xs.mapM (·.fvarId!.getDecl)) goal.consumeMData.isFalse) ++ rest)
  match proof.getAppFnArgs with
  | (``Exists.intro, #[_, p, value, inner]) =>
    let goal' := (mkApp p value).headBeta
    let some rest ← planPartial declName goal' inner | return none
    -- Nobody has heard of the `r` in `∃ r, a = r + r` when the goal is that `a` is even.
    if !goal.consumeMData.isAppOf ``Exists && inner.consumeMData.getAppFn.isMVar then
      if let some concept ← try resolveOverload? goal catch _ => pure none then
        return some #[.reduce (← Formula.of goal') { definition? := concept }]
    return some (#[← witnessMove p value false] ++ rest)
  | (``And.intro, #[a, b, p, q]) =>
    let isOpen (e : Expr) := e.hasExprMVar
    if isOpen p && isOpen q then return none
    let (known, shown, left, inner) := if isOpen p then (b, q, a, p) else (a, p, b, q)
    let some rest ← planPartial declName left inner | return none
    let claims ← claimParts declName known shown
    let left ← Formula.of left
    return some (claims ++ (if inner.consumeMData.getAppFn.isMVar then #[.reduce left {}] else #[]) ++ rest)
  | (``Or.inl, #[a, _, inner]) => reduceTo a inner
  | (``Or.inr, #[_, b, inner]) => reduceTo b inner
  | (c, args) =>
    -- The only field of a structure, such as `Continuous`.
    let env ← getEnv
    let some (.ctorInfo info) := env.find? c | return none
    if !isStructure env info.induct || args.size != info.numParams + 1 || info.numFields != 1 then return none
    let inner := args.back!
    if !inner.consumeMData.getAppFn.isMVar then return none
    let left ← Formula.of (← instantiateMVars (← inferType inner)).headBeta
    return some #[.reduce left { definition? := findByDecl? env info.induct }]
where
  reduceTo (goal inner : Expr) : MetaM (Option (Array (Move Formula Reason))) := do
    let some rest ← planPartial declName goal inner | return none
    let goal ← Formula.of goal
    return some (if rest.isEmpty then #[.reduce goal {}] else rest)

/-- What `⟨by simp, ?_, ?_⟩` shows of a claim with several parts, if at least two are left. -/
partial def knownParts (declName : Name) (goal proof : Expr) : MetaM (Array (Move Formula Reason)) := do
  let some (known, left) ← go goal proof | return #[]
  return if left < 2 then #[] else known
where
  go (goal proof : Expr) : MetaM (Option (Array (Move Formula Reason) × Nat)) := do
    let proof := proof.consumeMData.headBeta
    if proof.isMVar then return some (#[], 1)
    let (``And.intro, #[a, b, p, q]) := proof.getAppFnArgs | do
      if proof.hasExprMVar then return none
      return some (← claimParts declName goal proof, 0)
    let some (known, n) ← go a p | return none
    let some (more, m) ← go b q | return none
    return some (known ++ more, n + m)

end Distill.Informalize
