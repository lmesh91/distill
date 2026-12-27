import Distill.English.Automation
import Distill.English.Splitting

/-!
# Claims

A claim is proved from the facts and the reason that the sentence gives. Then it closes the goal, or the part of
it that it says, or becomes a fact. After the goal is closed it can still say again what was shown.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

def resolveReasonOpt (reasonOpt : Syntax) : TacticM ResolvedReason := do
  if reasonOpt.isNone then return .none
  let r := reasonOpt[0]
  if r.isOfKind ``drBy then resolveReasonPhrase r (phraseNodeToString r[3]) (!r[2].isNone)
  else return .none

/-- If the parts of `claim` are the next goals, each of these with its proof from `pf`, a proof of `claim`,
and how Lean writes the part: "P and Q" after "It suffices to show that P and Q". -/
private partial def closesNextGoals? (claim pf : Expr) : TacticM (Option (Array (MVarId × Expr × String))) := do
  let some (found, _) ← go claim pf "" (← getGoals) | return none
  return if found.size > 1 then some found else none
where
  go (claim pf : Expr) (part : String) : List MVarId →
      TacticM (Option (Array (MVarId × Expr × String) × List MVarId))
    | [] => return none
    | goals@(g :: rest) => do
      let isThis ← g.withContext do
        let lctx ← getLCtx
        return (exprFVarIds pf).toList.all lctx.contains && (← withReducible (isDefEq (← g.getType) claim))
      if isThis then return some (#[(g, pf, part)], rest)
      let some (left, right) := claim.and? | return none
      let some (found, goals) ← go left (← mkAppM ``And.left #[pf]) (part ++ ".1") goals | return none
      let some (more, goals) ← go right (← mkAppM ``And.right #[pf]) (part ++ ".2") goals | return none
      return some (found ++ more, goals)

/-- After "Take n = 2", the part `2 = 2` of the goal is not left to show, but the sentence can still say
all of it. If the goal is a part of `claim` and the other parts are such equalities, this is how Lean
writes that part of a proof of `claim`. -/
partial def goalWithinClaim? (claim goal : Expr) : MetaM (Option String) := do
  let some (left, right) := (← instantiateMVars claim).and? | return none
  for (part, other, path) in [(left, right, ".1"), (right, left, ".2")] do
    if !(← holdsByItself other) then continue
    if ← withReducible (isDefEq part goal) then return some path
    if let some more ← goalWithinClaim? part goal then return some (path ++ more)
  return none
where
  holdsByItself (e : Expr) : MetaM Bool := do
    if let some (p, q) := e.and? then return (← holdsByItself p) && (← holdsByItself q)
    let some (_, a, b) := e.eq? | return false
    withReducible (isDefEq a b)

/-- A proof of `claim`, for `exact …`. If it takes several lines, it is stated first, and this is its name. -/
private def nameLongProof (claim : Expr) (said : String) : Sum String String → TacticM String
  | .inl term => return s!"({term} : {said})"
  | .inr tactics => do
    unless tactics.contains '\n' do return s!"({byBlock tactics} : {said})"
    let name ← mkPropHypName claim
    recordMove `claim [("name", toString name), ("type", said), ("proof", byBlock tactics)]
    return toString name

/-- `claim` is known to what is said from here on, though the goal is closed. See `afterClosed?`. -/
private def keepAfterClosed (g : MVarId) (claim pf : Expr) : TacticM Unit := do
  let next ← g.withContext do
    let next ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
    let (_, next) ← (← next.mvarId!.assert (← mkPropHypName claim) claim pf).intro1P
    return next
  modifyGoalTracking fun gt => { gt with afterClosed? := some next }

/-- Read `prop` as one more claim behind a goal that was closed in other words. If it can be read there and does not follow, that is an
error. -/
private def claimAfterClosed (prop : Syntax) (reason : ResolvedReason) : TacticM Bool := do
  let some g := (← getGoalTracking).afterClosed? | return false
  if ((← getMCtx).findDecl? g).isNone then return false
  let goals ← getGoals
  let saved ← saveState
  let claim? ← g.withContext do
    try
      setGoals [g]
      let claim ← elabDistillProp prop
      if claim.hasSorry || claim.hasExprMVar then pure none else pure (some claim)
    catch _ => pure none
  let some claim := claim? | saved.restore; return false
  g.withContext do
    let res ← proveClaimWithAudit claim #[] reason
    keepAfterClosed g claim res.pf
  setGoals goals
  return true

partial def applyOrAssertClaim (claimType : Expr) (res : JustificationResult) : TacticM Unit := do
  let g ← getMainGoal
  if ← isDefEq claimType (← g.getType) then
    let isSame := (← instantiateMVars claimType).consumeMData == (← instantiateMVars (← g.getType)).consumeMData
    modifyGoalTracking fun gt => { gt with closedInOtherWords := !isSame }
    -- The tactics were found for the claim, and the goal can be what a definition calls it.
    let isCalledSo ← pure isSame <||> withoutModifyingState (withReducible (isDefEq claimType (← g.getType)))
    let claim ← ppExprOneLine claimType
    g.assign res.pf
    replaceMainGoal []
    recordGoalClosed g
    unless isSame do keepAfterClosed g claimType res.pf
    match res.recordedLean with
    | .inl t => recordMove `exact [("proof", t)]
    | .inr tac =>
      unless isCalledSo do recordLeanTactic s!"show {claim}"
      recordLeanTactic tac
  else if let some path ← goalWithinClaim? claimType (← g.getType) then
    let part ← (path.splitOn ".").foldlM (init := res.pf) fun pf side => match side with
      | "1" => mkAppM ``And.left #[pf]
      | "2" => mkAppM ``And.right #[pf]
      | _ => return pf
    let said ← ppExprOneLine claimType
    let found ← nameLongProof claimType said res.recordedLean
    applyOrAssertClaim (← g.getType) { res with pf := part, recordedLean := .inl (found ++ path) }
  else if let some closed ← closesNextGoals? claimType res.pf then
    let said ← ppExprOneLine claimType
    let goals ← getGoals
    for (g, pf, part) in closed do
      g.assign pf
      let found ← nameLongProof claimType said res.recordedLean
      recordLeanTactic s!"exact {found}{part}"
    setGoals (goals.drop closed.size)
    closed.forM (recordGoalClosed ·.1)
  else
    let hypName ← mkPropHypName claimType
    let tyStr ← ppExprOneLine claimType
    let g1 ← g.assert hypName claimType res.pf
    let (h, g2) ← g1.intro1P
    replaceMainGoal [g2]
    modifyGoalTracking fun gt => { gt with lastClaim? := some h }
    let found := match res.recordedLean with | .inl t => t | .inr tac => byBlock tac
    recordMove `claim [("name", toString hypName), ("type", tyStr), ("proof", found)]

private def verifyPostCloseRestatement (propStx : Syntax) (reason : ResolvedReason) :
    TacticM Unit := do
  let term ← distillPropToTerm propStx
  let claimType ← instantiateMVars (← Tactic.elabTermEnsuringType term (mkSort Level.zero))
  -- "By induction, n < 2^n for every n" says what the whole proof was about.
  let gt ← getGoalTracking
  for g in gt.rootGoal?.toArray ++ gt.generalGoals do
    if ((← getMCtx).findDecl? g).isSome && (← g.isAssigned) then
      if ← withReducible (isDefEq claimType (← instantiateMVars (← g.getType))) then return
  let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
  let savedGoals ← getGoals
  setGoals [mvar.mvarId!]
  try
    let _ ← proveClaimWithAudit claimType #[] reason
    setGoals savedGoals
  catch _ =>
    setGoals [mvar.mvarId!]
    try
      let closeOne (g0 : MVarId) : TacticM Unit := do
        let g0 ← dsimpGoalWithRegistry g0
        let t0 ← g0.withContext (whnf (← g0.getType))
        let mut gU ← g0.replaceTargetDefEq t0
        if t0.isForall then
          let (_, g1) ← gU.intro1
          let t1 ← g1.withContext (whnf (← g1.getType))
          if t1.isArrow then gU := (← g1.intro1).2 else gU := g1
        setGoals [gU]
        evalTactic (← `(tactic|
          first | assumption | rfl
                | (left; assumption) | (right; assumption)
                | (constructor <;> assumption)))
      let cur ← getMainGoal
      if (← cur.withContext (whnf (← cur.getType))).isAppOfArity ``Eq 3 then
        match ← applyRegisteredExt cur with
        | some sgs => for sg in sgs do closeOne sg; setGoals []
        | none => closeOne cur
      else closeOne cur
      let pf ← instantiateMVars mvar
      if pf.hasExprMVar || pf.hasSorry then throwError "unverified"
      setGoals savedGoals
    catch _ =>
      setGoals savedGoals
      throwErrorAt propStx "the proof is complete before this, and '{← ppExpr claimType}' does not follow from it in one step"

/-- Whether `claim` says what the goal said before its objects and assumptions were introduced. -/
private def isGeneralGoal (claim : Expr) : TacticM Bool := do
  let goals ← getGoals
  let [current] := goals | return false
  for g in (← getGoalTracking).generalGoals do
    if g == current || ((← getMCtx).findDecl? g).isNone || !(← g.isAssigned) then continue
    unless (← getMVars (← instantiateMVars (.mvar g))).contains current do continue
    let said ← instantiateMVars (← g.getType)
    if (collectFVars {} said).fvarIds.all (← getLCtx).contains then
      if ← withReducible (isDefEq claim said) then return true
  return false

partial def elabForwardStep (factStxs : Array Syntax) (propStx : Syntax)
    (reason : ResolvedReason) (allowPostClose : Bool := false) : TacticM Unit := do
  let tryVerifyInLastClosed : TacticM Bool := do
    if !allowPostClose then return false
    let some closedG ← (return (← getGoalTracking).lastClosedGoal?) | return false
    let savedCoreMsgs := (← getThe Core.State).messages
    let ok ← closedG.withContext do
      try
        let term ← distillPropToTerm propStx
        let claim ← instantiateMVars (← Tactic.elabTermEnsuringType term (mkSort Level.zero))
        if ← isDefEq claim (← closedG.getType) then return true
        let m ← mkFreshExprSyntheticOpaqueMVar claim
        let savedG ← getGoals; setGoals [m.mvarId!]
        let ok ← try
          replaceMainGoal [← dsimpGoalWithRegistry m.mvarId!]
          evalTactic (← `(tactic|
            first | assumption | rfl | (constructor <;> assumption)))
          pure true
        catch _ => pure false
        setGoals savedG; return ok
      catch _ => return false
    modifyThe Core.State fun st => { st with messages := savedCoreMsgs }
    return ← pure ok <||> claimAfterClosed propStx reason
  if (← getGoals).isEmpty then
    if allowPostClose && factStxs.isEmpty then
      if ← tryVerifyInLastClosed then
        unless (← getGoalTracking).closedInOtherWords do
          logWarningAt propStx "The proof is complete before this sentence, which only says it again."
        return ()
      if ← restatesGeneralGoal propStx then return ()
      let parts := extractFactList propStx
      if parts.size > 1 then
        for part in parts do elabForwardStep #[] part reason allowPostClose
        return ()
      verifyPostCloseRestatement propStx reason
      return ()
    else throwError "no goals to be solved"
  introLeadingAmbientBinders
  if !factStxs.isEmpty then introLeadingPropArrows
  withMainContext do
    let savedMsgs := (← getThe Core.State).messages
    let (resolvedFacts, claimType) ←
      try
        let rf ← (← chooseFacts factStxs).mapM resolveCitedFact
        let ct ← elabDistillProp propStx
        let curMsgs := (← getThe Core.State).messages
        if curMsgs.toList.length > savedMsgs.toList.length &&
           curMsgs.hasErrors && factStxs.isEmpty then
          if ← tryVerifyInLastClosed then
            modifyThe Core.State fun st => { st with messages := savedMsgs }
            return ()
        pure (rf, ct)
      catch e =>
        if factStxs.isEmpty then
          if ← tryVerifyInLastClosed then
            modifyThe Core.State fun st => { st with messages := savedMsgs }
            return ()
        throw e
    if allowPostClose && factStxs.isEmpty && (← matchesClosedSubgoal claimType) then return ()
    -- "So f is surjective", when `∃ x, f x = z` for any `z` is what is left of that.
    if ← isGeneralGoal claimType then
      let goal ← instantiateMVars (← getMainTarget)
      return ← applyOrAssertClaim goal (← proveClaimWithAudit goal resolvedFacts .none)
    let saved ← saveState
    let res ← try proveClaimWithAudit claimType resolvedFacts reason catch e =>
      -- "Hence A = B", when both inclusions are shown and another part of the proof is left.
      undo saved
      if allowPostClose && factStxs.isEmpty then if ← restatesGeneralGoal propStx then return ()
      throw e
    applyOrAssertClaim claimType res

end Distill.English
