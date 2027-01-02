import Distill.Informalize.PlanTerm

/-!
# Proofs that leave goals

`refine`, `constructor <;> intro h`, `suffices … from …` and `filter_upwards` all leave a proof with
holes in it: `le_antisymm h fun x hx => ?_`. `planHoles` reads what the proof around the holes does. It
shows the parts that are there, says by which theorem the rest is enough, and introduces the variables
that a hole can use. The goals themselves are explained by the steps that follow.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- The steps that lead to some goals. If there are several, the last step splits into them. -/
private structure HolePlan where
  steps : Array PlannedStep := #[]
  left : Array MVarId := #[]

/-- What does not change on the way through a proof. -/
private structure HoleInput where
  declName : Name
  span : RpcSpan
  goals : Array MVarId
  /-- The metavariables that stand for a goal. Under a binder, it is another one than the goal. -/
  holes : Std.HashMap MVarId MVarId

private def HoleInput.goalAt? (input : HoleInput) (proof : Expr) : Option MVarId :=
  match proof.consumeMData.getAppFn with
  | .mvar m => input.holes[m]?
  | _ => none

private def HoleInput.isOpen (input : HoleInput) (proof : Expr) : Bool :=
  (proof.find? fun e => e.isMVar && input.holes.contains e.mvarId!).isSome

/-- As many theorems as a reader can follow in one step. -/
private def maxTheorems := 3

private def HoleInput.move (input : HoleInput) (m : Move Formula Reason) : PlannedStep :=
  mkLeanStep 0 (.move m) input.span (.written "")

/-- A part that the proof already shows. -/
private def showKnown (input : HoleInput) (claim proof : Expr) : MetaM (Array PlannedStep) := do
  if proof.consumeMData.isFVar then return #[]
  let env ← getEnv
  let said ← Formula.of claim
  if !proof.consumeMData.isLambda && !isUnsupportedTerm env proof then
    let (cited, reason) ← analyzeProofTerm input.declName (← getLCtx) claim proof
    if reason.theorems.size ≤ maxTheorems then
      return #[input.move (.claim #[said] (← cited.mapM (Formula.of ·)) reason .plain (closes := false))]
  let inside ← planExprProof env input.declName input.span claim proof
  let inside := inside.mapIdx fun i s => { s with idx := i }
  return #[{ input.move (.prove said {}) with children := inside, isAdmitted := inside.any (·.isAdmitted) }]

/-- What `fun x hx => ?_` has to show, as the goal says it, with the names that the author gave. -/
private def claimOfHole? (input : HoleInput) (proof : Expr) : MetaM (Option Expr) := do
  let proof := proof.consumeMData
  let some g := input.goalAt? proof.getLambdaBody | return none
  let decl ← g.getDecl
  let new := newlyIntroducedDeclsPlan (← getLCtx) decl.lctx
  if !proof.isLambda || new.size != proof.getNumHeadLambdas then return none
  withLCtx decl.lctx decl.localInstances do
    mkForallFVars (new.map (·.toExpr)) (← instantiateMVars decl.type)

/-- The `claim` of a hole in words. One that uses the variables of its goal is read there. -/
private def sayClaim (input : HoleInput) (claim proof : Expr) : MetaM Formula := do
  let known ← getLCtx
  let some g := input.goalAt? proof | Formula.of claim
  if !claim.hasAnyFVar (!known.contains ·) then return ← Formula.of claim
  let decl ← g.getDecl
  withLCtx (← withReadableNames decl.lctx) decl.localInstances do Formula.of (← instantiateMVars decl.type)

/-- The parts of a proof that puts a statement together, `⟨h, k⟩`, each with what it shows. -/
private partial def partsOfProof? (proof : Expr) : MetaM (Option (Array (Expr × Expr))) := do
  let proof := proof.consumeMData.headBeta
  match proof.getAppFnArgs with
  | (``And.intro, #[a, b, p, q]) =>
    let inside (claim proof : Expr) : MetaM (Array (Expr × Expr)) := do
      if !proof.consumeMData.isAppOf ``And.intro then return #[(claim, proof)]
      return (← partsOfProof? proof).getD #[(claim, proof)]
    return some ((← inside a p) ++ (← inside b q))
  | (``Iff.intro, #[a, b, p, q]) => return some #[(← mkArrow a b, p), (← mkArrow b a, q)]
  | (c, args) =>
    let env ← getEnv
    let some (.ctorInfo info) := env.find? c | return none
    unless isStructure env info.induct && args.size == info.numParams + info.numFields && (← isProof proof) do return none
    let fields := args.extract info.numParams
    if !(← fields.allM isProof) then return none
    return some (← fields.mapM fun p => return ((← instantiateMVars (← inferType p)).headBeta, p))

/-- "By T, it suffices to show that P" after "by S, it suffices to show Q" is one step by S and T, if
that is not too much for one. -/
private def joinReduce (goal : Formula) (facts : Array Formula) (reason : Reason) (rest : Array PlannedStep) :
    Array (Move Formula Reason) × Array PlannedStep :=
  match (rest[0]?.map (·.action) : Option PlannedAction) with
  | some (.move (.reduce goal' reason' facts')) =>
    let new := reason'.theorems.filter fun c => !reason.theorems.any (·.declName == c.declName)
    let theorems := reason.theorems ++ new
    if theorems.size > maxTheorems then (#[.reduce goal reason facts], rest)
    else (#[.reduce goal' { reason' with theorems } (facts ++ facts'.filter fun f => !facts.any f.same)], rest.extract 1)
  | _ => (#[.reduce goal reason facts], rest)

/-- `suffices h : ¬q → ¬p from of_contrapositive h`: if `h` shows `p → q` by logic alone, the proof is by contrapositive, however that is written. -/
private def isByContrapositive (goal enough why : Expr) : MetaM Bool := do
  let .forallE _ p q _ := goal.consumeMData | return false
  if q.hasLooseBVars || !(← isProp p) || !(← isContrapositive enough p q) then return false
  let env ← getEnv
  let isLogic (c : Name) := !isTheorem env c || #[``Distill.of_contrapositive, ``Classical.byContradiction, ``Decidable.byContradiction,
    ``Decidable.of_not_not, ``Classical.not_not, ``Decidable.not_not, ``Decidable.not_imp_not, ``mt, ``Iff.mp, ``Iff.mpr, ``absurd].contains c
  let usesFact := (collectFVars {} why).fvarIds.anyM fun x => do isProp (← x.getType)
  return why.getUsedConstants.all isLogic && !(← usesFact)

/-- What `type` needs to be enough for the goal, if that is one step: `body` proves the goal from it, with the variable for it loose, and supposes at most what the
goal supposes. Anything else that it shows on the way, or takes apart, is for steps of their own. -/
private def enoughInOneStep? (input : HoleInput) (goal type body : Expr) : MetaM (Option (Array Formula × Reason)) := do
  let stands ← mkFreshExprMVar type
  let why := (body.instantiate1 stands).consumeMData
  let isLong (e : Expr) := (e.find? fun | .letE .. => true | .app (.lam ..) _ => true | .lam .. => true | _ => false).isSome
  lambdaTelescope why fun xs inner => do
    let inner := inner.consumeMData
    -- Only where the claim is what is applied: `fun h => this (h _)`. Anything else that uses it is planned as an argument is.
    if inner.getAppFn.consumeMData != stands || !inner.isApp then return none
    if isLong inner || isUnsupportedTerm (← getEnv) inner || !(← xs.allM isProof) then return none
    let (cited, reason) ← analyzeProofTerm input.declName (← getLCtx) goal inner
    if reason.theorems.size > maxTheorems then return none
    let supposed ← xs.mapM inferType
    let facts := cited.filter fun fact => fact != type && !supposed.contains fact
    if facts.any (·.hasAnyFVar fun x => xs.contains (.fvar x)) then return none
    return some (← facts.mapM (Formula.of ·), reason)

private partial def planHole (input : HoleInput) (goal proof : Expr) : MetaM (Option HolePlan) := do
  let proof := proof.consumeMData
  if let some (type, value, body) := named? proof then
    let rest := body.instantiate1 value
    -- `suffices h : P from …` leaves `P`, and `have h : P := …` shows it.
    if input.isOpen value && !input.isOpen body then
      if ← isByContrapositive goal type (body.instantiate1 (mkConst ``True.intro)) then
        let some rest ← planHole input type value | return none
        return some { rest with steps := #[input.move (.contrapose (some (← Formula.of type)))] ++ rest.steps }
      -- "It suffices to show that 0 ∉ Range f", if f is not surjective for that reason
      -- Without this, the proof would seem to go on in the middle of why that is enough.
      if let some (facts, reason) ← enoughInOneStep? input goal type body then
        let some rest ← planHole input type value | return none
        let (start, more) := joinReduce (← Formula.of type) facts reason rest.steps
        return some { rest with steps := start.map input.move ++ more }
      if let some plan ← planHole input goal rest then return some plan
      -- Why it is enough takes a proof of its own.
      let why ← showKnown input (.forallE `this type goal .default) (.lam `this type body .default)
      let some rest ← planHole input type value | return none
      return some { rest with steps := why ++ #[input.move (.reduce (← Formula.of type) {})] ++ rest.steps }
    if input.isOpen value || !(← isProof value) then return none
    let shown ← if value.isConst || isMadeUpCongruence (← getEnv) value then pure #[] else showKnown input type value
    let some rest ← planHole input goal rest | return none
    return some { rest with steps := shown ++ rest.steps }
  if let some g := input.goalAt? proof then return some { left := #[g] }
  if proof.isLambda then
    return ← lambdaBoundedTelescope proof proof.getNumHeadLambdas fun xs body => do
      withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) do
        let mut goal := goal
        for x in xs do
          let .forallE _ _ b _ ← whnf goal | return none
          goal := b.instantiate1 x
        let some rest ← planHole input goal body | return none
        let intros ← introMoves (← xs.mapM (·.fvarId!.getDecl)) goal.consumeMData.isFalse
        return some { rest with steps := intros.map input.move ++ rest.steps }
  if let (``Exists.intro, #[_, p, value, inner]) := proof.getAppFnArgs then
    if input.isOpen value then return none
    let goal' := (mkApp p value).headBeta
    -- Nobody has heard of the `r` in `∃ r, a = r + r` when the goal is that `a` is even.
    if !goal.consumeMData.isAppOf ``Exists then if let some g := input.goalAt? inner then
      if let some concept ← try resolveOverload? goal catch _ => pure none then
        return some { steps := #[input.move (.reduce (← Formula.of goal') { definition? := concept })], left := #[g] }
    let some rest ← planHole input goal' inner | return none
    return some { rest with steps := #[input.move (← witnessMove p value false)] ++ rest.steps }
  if let some parts ← partsOfProof? proof then
    let (left, known) := parts.partition fun (_, p) => input.isOpen p
    let shown ← known.flatMapM fun (a, p) => showKnown input a p
    let env ← getEnv
    let definition? := proof.getAppFn.constName?.bind fun c => findByDecl? env c.getPrefix
    let reason : Reason := if [``And.intro, ``Iff.intro].any proof.isAppOf then {} else { definition? }
    if let #[(a, p)] := left then
      let some rest ← planHole input a p | return none
      let isSaid := rest.steps[0]?.any (·.action matches .move (.reduce ..))
      let goal ← Formula.of a
      let start := if isSaid then #[] else #[input.move (.reduce goal reason)]
      return some { rest with steps := shown ++ start ++ rest.steps }
    let into := if !known.isEmpty then .others else if proof.isAppOf ``Iff.intro then .directions else .parts
    let some all ← splitInto left into reason | return none
    return some { all with steps := shown ++ all.steps }
  -- `fun ⟨x, hx⟩ => ?_`
  if let some { targets, alternatives := #[only] } ← elimination? proof then
    if targets.any input.isOpen then return none
    let types ← targets.mapM fun t => do instantiateMVars (← inferType t)
    let areFacts ← types.allM isProp
    return ← only.enter fun xs body => do
      withLCtx (← withReadableNames (← getLCtx)) (← getLocalInstances) do
        let case_ ← readCase targets only (← xs.mapM (·.fvarId!.getDecl))
        let some opening ← openTargets input.declName targets types case_ | return none
        let goal ← if areFacts then pure goal else instantiateMVars (only.goal.beta xs)
        let some rest ← planHole input goal body | return none
        return some { rest with steps := opening.map input.move ++ rest.steps }
  -- `h.elim (fun a => ?_) k`, where `h : A ∨ B`: that `B` is enough is shown, and that `A` is remains.
  if let some { targets := #[target], alternatives } ← elimination? proof then
    if input.isOpen target || !(← isProof target) then return none
    let withClaims ← alternatives.mapM fun a => do
      forallBoundedTelescope (← instantiateMVars (← inferType a.proof)) a.isHypothesis.size fun xs _ =>
        return (← mkForallFVars xs goal, a.proof)
    let (left, settled) := withClaims.partition fun (_, p) => input.isOpen p
    if settled.isEmpty then return none
    let cases ← instantiateMVars (← inferType target)
    let shown := (← showKnown input cases target) ++ (← settled.flatMapM fun (claim, p) => showKnown input claim p)
    if let #[(claim, p)] := left then
      let some rest ← planHole input claim p | return none
      let reduce := input.move (.reduce (← sayClaim input claim p) {} #[← Formula.of cases])
      return some { rest with steps := shown.push reduce ++ rest.steps }
    let some all ← splitInto left .others {} | return none
    return some { all with steps := shown ++ all.steps }
  -- `convert h`: the statement of `h` is known, and what is left is why it says the same as the goal.
  if let some inner := rewrittenProof? proof then if !input.isOpen inner then
    let claim := (← instantiateMVars (← inferType inner)).headBeta
    let known ← showKnown input claim inner
    let left ← input.goals.mapM fun g => do
      let decl ← g.getDecl
      withLCtx decl.lctx decl.localInstances do return (g, ← Formula.of (← instantiateMVars decl.type), #[])
    if let #[(g, claim, _)] := left then
      return some { steps := known.push (input.move (.reduce claim {})), left := #[g] }
    let split ← splitGoals left .enough {}
    return some { split with steps := known ++ split.steps }
  -- A theorem, applied to what is shown and what is left.
  if !proof.getAppFn.isConst && !proof.getAppFn.isFVar && !isMadeUpCongruence (← getEnv) proof.getAppFn then return none
  let mut left := #[]
  let mut open_ := #[]
  let mut outer := proof
  let mut known := #[]
  let (fn, args) := (proof.getAppFn, proof.getAppArgs)
  for a in args, isFound in ← saysNothing fn args, isFilled in ← filledByTactic fn args do
    if !input.isOpen a then
      if !isFound && !isFilled && !isRewriting proof && !a.consumeMData.isFVar && (← isProof a) then known := known.push a
      continue
    if !(← isProof a) then return none
    let claim := (← instantiateMVars (← inferType a)).headBeta
    left := left.push ((← claimOfHole? input a).getD claim, a)
    open_ := open_.push claim
    let stands ← mkFreshExprMVar claim
    outer := outer.replace fun e => if e == a then some stands else none
  if left.isEmpty then return none
  -- A part with a long proof is shown first, and then it is a fact. So are all, if there is too much in them.
  let env ← getEnv
  let (long, short) := known.partition (isUnsupportedTerm env ·)
  let mut shown := #[]
  for a in long do (shown, outer) ← showFirst a shown outer
  if isUnsupportedTerm env outer then return none
  let mut (cited, reason) ← analyzeProofTerm input.declName (← getLCtx) goal outer
  if reason.theorems.size > maxTheorems then
    for a in short do (shown, outer) ← showFirst a shown outer
    (cited, reason) ← analyzeProofTerm input.declName (← getLCtx) goal outer
  let facts := cited.filter (!open_.contains ·)
  let facts ← facts.mapM (Formula.of ·)
  if let #[(claim, a)] := left then
    -- `id` says how the claim is written.
    let (claim, a) := match a.consumeMData.getAppFnArgs with
      | (``id, #[type, a]) => (type, a)
      | _ => (claim, a)
    let claim := (← claimOfHole? input a).getD claim
    let some rest ← planHole input claim a | return none
    let (start, more) := joinReduce (← sayClaim input claim a) facts reason rest.steps
    return some { rest with steps := shown ++ start.map input.move ++ more }
  let some all ← splitInto left (if reason.isNone then .enough else .parts) reason | return none
  return some { all with steps := shown ++ all.steps }
where
  /-- Show the part `a` after what is `shown` already, and put something that stands for it in `outer`. -/
  showFirst (a : Expr) (shown : Array PlannedStep) (outer : Expr) : MetaM (Array PlannedStep × Expr) := do
    let claim := (← instantiateMVars (← inferType a)).headBeta
    let stands ← mkFreshExprMVar claim
    return (shown ++ (← showKnown input claim a), outer.replace fun e => if e == a then some stands else none)
  /-- `have h : P := value; body`, with the variable for `h` loose in the body. -/
  named? : Expr → Option (Expr × Expr × Expr)
    | .letE _ type value body _ | .app (.lam _ type body _) value => some (type, value, body)
    | _ => none
  /-- Several parts are left, and each has one goal in it, perhaps with some steps before it. -/
  splitInto (parts : Array (Expr × Expr)) (into : Parts) (reason : Reason) : MetaM (Option HolePlan) := do
    let mut found : Array (MVarId × Formula × Array PlannedStep) := #[]
    for (claim, p) in parts do
      let some { steps, left := #[g] } ← planHole input claim p | return none
      unless steps.all (·.action matches .move _) && steps.all (·.children.isEmpty) do return none
      found := found.push (g, ← sayClaim input claim p, steps)
    -- The goals come in this order.
    let inOrder := input.goals.filterMap fun g => found.find? (·.1 == g)
    if inOrder.size != found.size then return none
    return some (← splitGoals inOrder into reason)
  splitGoals (inOrder : Array (MVarId × Formula × Array PlannedStep)) (into : Parts) (reason : Reason) : MetaM HolePlan := do
    let before ← getLCtx
    let branches ← inOrder.mapM fun (g, claim, steps) => do
      let onlyIntroduces := steps.all (·.action matches .move (.introduce _) | .move (.suppose _))
      if !onlyIntroduces then
        let moves := steps.filterMap fun s => match s.action with | .move m => some m | _ => none
        return { goal := claim, moves, introSpan := input.span : Branch }
      let decl ← g.getDecl
      let new := newlyIntroducedDeclsPlan before decl.lctx
      withLCtx (← withLCtx decl.lctx decl.localInstances (withReadableNames decl.lctx)) decl.localInstances do
        let new ← new.mapM (·.fvarId.getDecl)
        return { goal := claim, intro := ← buildIntroItems new, introSpan := input.span
                 introNames := (new.filter (!·.type.isSort)).map (·.userName.eraseMacroScopes) : Branch }
    let split := input.move (.split (inOrder.map (·.2.1)) into reason)
    return { steps := #[{ split with branches }], left := inOrder.map (·.1) }

/-- What a step does whose proof leaves `goals`, or nothing if there are no words for it. -/
def planHoles (declName : Name) (span : RpcSpan) (goals : Array MVarId) (goal proof : Expr) :
    MetaM (Option (Array PlannedStep)) := do
  if goals.isEmpty then return none
  for g in goals do if !(← isProp (← g.getDecl).type) then return none
  let mctx ← getMCtx
  let holes := (proof.collectMVars {}).result.foldl (init := {}) fun (holes : Std.HashMap MVarId MVarId) m =>
    let goal := (mctx.dAssignment.find? m).elim m (·.mvarIdPending)
    if goals.contains goal then holes.insert m goal else holes
  let some plan ← planHole { declName, span, goals, holes } goal proof | return none
  -- A step that seems to do nothing is one that was not understood.
  if plan.steps.isEmpty || plan.left.size != goals.size || !goals.all plan.left.contains then return none
  return some plan.steps

end Distill.Informalize
