import Distill.English.Automation
import Distill.English.Openings

/-!
# Clauses about the goal

What the moves do that show, reduce, split, apply or leave out a goal. Cases, objects that exist, contradiction and
induction have files of their own.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Whether this only says what type of object something is, as in "since d * e is an integer". Lean knows
that, and it is an error if it is another type. -/
def onlySaysType (claim : Syntax) : TacticM Bool := withMainContext do
  let p := mainReading claim
  let .saysOf subjects predicate := Claim.of p | return false
  let .noun described false := Predicate.of predicate | return false
  -- A noun that nobody knows says nothing, and has to be an error.
  if (described.find? (·.isOfKind dcUnknown)).isSome then return false
  let some d ← observing? (introduced #[mkIdent `x] described) | return false
  let some type := d.type? | return false
  unless d.conditions.isEmpty do return false
  for subject in subjects do
    if subject.isOfKind dsThe then return false
    discard <| Term.withoutErrToSorry <| Tactic.elabTermEnsuringType (saysKind type ⟨subject⟩) (mkSort .zero)
  return true

/-- A claim, with the facts and the reason that the sentence gives for it. -/
def claimWithReason (facts : Array Syntax) (claim : Syntax) (reason : SaidReason)
    (prefixReason : ResolvedReason) : TacticM Unit := do
  let base ← match reason.given? with
    | some given => match ← resolveReasonOpt (mkNullNode #[given]) with
      | .none => pure prefixReason
      | r => pure r
    | none => pure prefixReason
  let (reason, extraFacts, followUps) ← inspectParens reason.notes base
  let facts ← if (← getGoals).isEmpty then pure facts else facts.filterM fun f => return !(← onlySaysType f)
  elabForwardStep (facts ++ extraFacts) claim reason (allowPostClose := true)
  followUps.forM elabClause

private def reduceTo (ref : Syntax) (move : Move Syntax SaidReason) (prefixReason : ResolvedReason) : TacticM Unit := do
  let .reduce goalStx reason facts := move | throwUnsupportedSyntax
  let (effReason, extraFacts, followUps) ← inspectParens reason.notes prefixReason
  withMainContext do
    let newGoalType ← elabDistillProp goalStx
    let newGoalWhnf ← whnf newGoalType
    let resolvedExtra ← ((← chooseFacts facts) ++ extraFacts).mapM resolveCitedFact
    let g ← getMainGoal
    let target ← g.getType
    let targetWhnf ← whnf target
    let mut splitDirectly := false
    let isSplitTarget := targetWhnf.isAppOfArity ``Eq 3 || targetWhnf.isAppOfArity ``Iff 2
    if newGoalWhnf.isAppOfArity ``And 2 && isSplitTarget then
      let (pTy, qTy) := (newGoalWhnf.appFn!.appArg!, newGoalWhnf.appArg!)
      let savedExt ← saveState
      let sgs? ←
        if targetWhnf.isAppOfArity ``Eq 3 then applyRegisteredExt g
        else try
          let sgs ← g.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
          recordSplitSubgoals sgs; recordMove `split; pure (some sgs)
        catch _ => pure none
      match sgs? with
      | some [g1, g2] =>
        let ok1 ← g1.withContext (isDefEq (← g1.getType) pTy)
        let ok2 ← g2.withContext (isDefEq (← g2.getType) qTy)
        if ok1 && ok2 then
          replaceMainGoal [← g1.replaceTargetDefEq pTy, ← g2.replaceTargetDefEq qTy]
          splitDirectly := true
        else undo savedExt
      | _ => undo savedExt
    if !splitDirectly then
      let goalId ←
        if ← isDefEq target newGoalType then
          -- The parts of what is taken apart below are then the ones that the sentence names.
          if newGoalType.isAppOfArity ``And 2 && (← instantiateMVars target) != (← instantiateMVars newGoalType) then
            recordLeanTactic s!"show {← ppExprOneLine newGoalType}"
          g.replaceTargetDefEq newGoalType
        else
          let hName ← mkFreshHypName "h"
          let implTy := mkForall hName .default newGoalType target
          let implMVar ← mkFreshExprSyntheticOpaqueMVar implTy
          let (hFVar, bodyMVar) ← implMVar.mvarId!.intro1P
          let savedG ← getGoals; setGoals [bodyMVar]
          let recProof ← try
            let rp ← bodyMVar.withContext do
              let hFact : ResolvedFact := {
                stx := ref, prop := newGoalType, pf := mkFVar hFVar, fvarIds := #[hFVar]
              }
              let res ← withOptions (distill.usesAllCited.set · true) <| proveClaimWithAudit target (#[hFact] ++ resolvedExtra) effReason
              -- It stands around the steps below it, and not in a step that is made shorter when somebody reads it.
              let lean ← match res.recordedLean with
                | .inr tactics => .inr <$> leaner target tactics
                | term => pure term
              bodyMVar.assign res.pf; pure lean
            setGoals savedG; pure rp
          catch e => setGoals savedG; throw e
          let pf ← instantiateMVars implMVar
          let ngStr ← ppExprOneLine newGoalType
          let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalType
          g.assign (mkApp pf newGoal)
          let written := match recProof with | .inl t => s!"by exact ({t})" | .inr tac => byBlock tac
          recordMove `reduce [("name", toString hName), ("type", ngStr), ("proof", written)]
          pure newGoal.mvarId!
      if newGoalType.isAppOfArity ``And 2 then
        let sgs ← goalId.apply (← mkConstWithFreshMVarLevels ``And.intro)
        recordSplitSubgoals sgs; replaceMainGoal sgs; recordMove `split
        -- "… Therefore, P and Q."
        modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push goalId }
      else replaceMainGoal [goalId]
  followUps.forM elabClause

@[distill_clause Move.reduce]
def elabReduce : ClauseElab := onMove reduceTo

/-- If the goal is `A = B` or `P ↔ Q`, and `claim` is one of the two things that this means, or both of
them, split it and go to that part. Returns whether that is so. -/
private def proveOneSide (claim : Expr) : TacticM Bool := do
  let g ← getMainGoal
  let target ← g.withContext do whnfR (← instantiateMVars (← g.getType))
  unless target.isAppOfArity ``Eq 3 || target.isAppOfArity ``Iff 2 do return false
  let saved ← saveState
  let isPart (g : MVarId) (p : Expr) := g.withContext do withReducible (isDefEq (← g.getType) p)
  try
    let before := (← getGoals).length
    splitGoalExtOrIff
    let parts := (← getGoals).take ((← getGoals).length + 1 - before)
    for g in parts, i in [0:parts.length] do
      if ← isPart g claim then
        goToGoal i
        return true
    if let (some (p, q), [g, g']) := (claim.and?, parts) then
      if (← isPart g p) && (← isPart g' q) then return true
      if (← isPart g q) && (← isPart g' p) then
        goToGoal 1
        return true
  catch _ => pure ()
  undo saved
  return false

/-- "We show that f is bijective", where the goal is that there is a bijection: `f` is one. -/
private def isSomethingOfThis (claim : Expr) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let goal ← whnf (← g.getType)
  unless goal.isAppOfArity ``Exists 2 do return false
  let x ← mkFreshExprMVar goal.appFn!.appArg!
  let body := (mkApp goal.appArg! x).headBeta
  -- "f is surjective" can also be one of the things that are asked of `f`.
  unless ← (ConnTree.ofVisible ``And body).leaves.anyM fun part => withReducible (isDefEq part claim) do return false
  let x ← instantiateMVars x
  if x.hasExprMVar then return false
  let rest ← mkFreshExprSyntheticOpaqueMVar body
  g.assign (mkApp4 (mkConst ``Exists.intro goal.getAppFn.constLevels!) goal.appFn!.appArg! goal.appArg! x rest)
  modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
  replaceMainGoal [rest.mvarId!]
  recordLeanTactic s!"refine Exists.intro ({← ppExprOneLine x}) ?_"
  goToPartWhere fun g => g.withContext do withReducible (isDefEq (← g.getType) claim)

/-- Whether the last thing that the writer said is "if P, then G", where `G` is the goal. -/
private def endsWithCase : TacticM Bool := withMainContext do
  let some h := (← getGoalTracking).lastClaim? | return false
  let some d := (← getLCtx).lastDecl | return false
  let some (_, Q) := (← instantiateMVars d.type).consumeMData.arrow? | return false
  return d.fvarId == h && (← withReducible (isDefEq Q (← getMainTarget)))

/-- Name the goal, moving to it if it is not the first. -/
@[distill_clause Move.prove]
def elabProve : ClauseElab := onMove fun c move prefixReason => do
  let .prove goalStx reason := move | throwUnsupportedSyntax
  withMainContext do
    let pTy ← elabDistillProp goalStx
    let goals ← getGoals
    if goals.isEmpty then
      logWarningAt c "The proof is complete before this sentence."
      return ()
    let mut matched := false
    -- What comes before can have shown the last goal in cases.
    if ← endsWithCase then finishKnownGoal
    let goals ← getGoals
    if goals.isEmpty then return ← logWarningAt c "The proof is complete before this sentence."
    for i in [:goals.length] do
      let isThis ← goals[i]!.withContext do
        let goal ← goals[i]!.getType
        return (← isDefEq goal pTy) || (← goalWithinClaim? pTy goal).isSome
      if isThis then
        setGoals (goals[i]! :: (goals.take i ++ goals.drop (i + 1)))
        matched := true
        break
    -- "First we show that A ⊆ B", when the goal is `A = B`
    if !matched then matched ← proveOneSide pTy
    if !matched then
      matched ← goToPartWhere fun g => g.withContext do withReducible (isDefEq (← g.getType) pTy)
    if !matched then matched ← isSomethingOfThis pTy
    -- "R is symmetric" is a law of "R is an equivalence relation", which Lean writes out.
    if !matched then
      matched ← goToPartWhere fun g => g.withContext do isDefEq (← g.getType) pTy
    -- "We show that 0 is not in the image of f", where `f` is not surjective for that reason
    if !matched && goals.length == 1 && !pTy.hasSorry then
      let saved ← saveState
      let messages ← Core.getMessageLog
      Core.resetMessageLog
      let goal := goals[0]!
      let isEnough ← try
          reduceTo c (.reduce goalStx reason) prefixReason
          -- What is shown has to be of use for the goal.
          let pf := (← instantiateMVars (mkMVar goal)).headBeta
          pure ((← Core.getMessageLog).toList.isEmpty && (← getGoals).any fun g => (pf.find? (· == .mvar g)).isSome)
        catch _ => pure false
      unless isEnough do undo saved
      Core.setMessageLog messages
      matched := isEnough
      -- "We claim that P. … This proves the claim. Hence Q."
      if isEnough then modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push goal }
    if !matched then
      let said ← goals[0]!.withContext (inWords pTy)
      let left ← if goals.length > 1 then pure "none of what is left to show"
        else goals[0]!.withContext do return s!"not what is left to show: {← inWords (← goals[0]!.getType)}"
      throwErrorAt c m!"That {said} is {left}. To show it on the way there, put its steps under this sentence, with two more spaces before each (Tab)"

@[distill_clause Move.split]
def elabSplit : ClauseElab := onMove fun c move _ => do
  let .split _ into _ := move | throwUnsupportedSyntax
  introLeadingBindersAndArrows
  if into == .directions then introForDirections
  withMainContext do
    let g ← getMainGoal
    let before := (← getGoals).length
    let tgtWhnf ← whnf (← g.getType)
    if into == .directions &&
       !(tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2) then
      let tgtPp ← ppExpr tgtWhnf
      throwErrorAt c (
        m!"'both directions' requires an '↔' or equality goal, not '{tgtPp}' " ++
        m!"(use 'We prove both parts.' for a conjunction)"
      )
    if tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2 then splitGoalExtOrIff
    else if tgtWhnf.isAppOfArity ``And 2 then
      replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels ``And.intro))
      recordMove `split
    else
      -- "It suffices to show that A ⊆ B and B ⊆ C. We prove both parts." says twice that there are several.
      let gt ← getGoalTracking
      let isSplit := before > 1 && gt.pendingSubgoals.any (·.1 == g) && gt.firstPart? != some g
      unless (← splitIntoParts) || (← splitIntoParts (unfolds := true)) || isSplit do
        throwError "'{← ppExpr (← instantiateMVars (← g.getType))}' has no parts to show one by one"
      let after ← getGoals
      let count := if after.head? == some g then before else after.length + 1 - before
      if count != 2 && ((c.reprint.getD "").splitOn "both").length != 1 then throwErrorAt c m!"There are {count} parts to show, and not two"
    let first ← getMainGoal
    modifyGoalTracking fun gt => { gt with firstPart? := some first }

@[distill_clause Move.apply]
def elabApply : ClauseElab := onMove fun c move prefixReason => do
  let .apply objects claim reason := move | throwUnsupportedSyntax
  let (effReason, extraFacts, followUps) ← inspectParens reason.notes prefixReason
  withMainContext do
    let _ ← syncGoalTrackingDecl
    let lctx ← getLCtx
    let mut lemFv? : Option FVarId :=
      (← getGoalTracking).localLemmas.reverse.find? (lctx.find? · |>.isSome)
    if lemFv?.isNone then
      for d in lctx.decls.toList.reverse.filterMap id do
        if !d.isImplementationDetail && (← isProp d.type) && (← whnf d.type).isForall then
          lemFv? := some d.fvarId; break
    let some lemFv := lemFv? | throwErrorAt c "no local lemma in scope to apply"
    let mut instExpr := mkFVar lemFv
    for aStx in objects do instExpr := mkApp instExpr (← Tactic.elabTerm aStx none)
    let instTy ← instantiateMVars (← inferType instExpr)
    let claimType ← elabDistillProp claim
    let extraResolved ← extraFacts.mapM resolveCitedFact
    let lemFact : ResolvedFact := {
      stx := c, prop := instTy, pf := instExpr, fvarIds := #[lemFv]
    }
    let res ← proveClaimWithAudit claimType (#[lemFact] ++ extraResolved) effReason
    applyOrAssertClaim claimType res
  followUps.forM elabClause

@[distill_clause Move.done]
def elabDone : ClauseElab := fun c _ => do
  if (← getGoals).isEmpty then
    -- "This completes the proof" is how a proof ends.
    unless hasWord c ["completes", "finishes", "concludes", "proves", "proved", "proven"] do
      logWarningAt c "The proof is complete before this sentence."
  else
    let saved ← saveState
    try evalTactic (← `(tactic| assumption)); recordLeanTactic "assumption"
    catch _ =>
      undo saved
      try evalTactic (← `(tactic| rfl)); recordLeanTactic "rfl"
      catch _ =>
        undo saved
        -- "x ∈ A ∩ C. So we are done.", for `x ∈ A ∩ (B ∪ C)`: what the last claim is good for is found out at the end of the proof.
        let isLast := (← (← getMainGoal).getDecl).lctx.lastDecl.map (·.fvarId)
        unless isLast.isSome && isLast == (← getGoalTracking).lastClaim? do
          withMainContext do throwErrorAt c "it is left to show that {← inWords (← getMainTarget)}, and nothing above says so"

@[distill_clause Move.omit]
def elabOmit : ClauseElab := fun c _ => do
  logWarningAt c "This proof is omitted."
  evalTactic (← `(tactic| sorry)); recordLeanTactic "sorry"

end Distill.English
