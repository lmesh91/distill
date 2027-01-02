import Distill.English.Automation
import Distill.English.Solutions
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

/-- After "Let a = 1, b = 2, and c = 2": what is left to show can say more than the claim, or say it in another order: "a, b, and c are positive, and P" for `0 < a ∧ 0 < b ∧ 0 < c ∧ P`. If each of
its parts is a part of the claim, is known, or is a calculation with numbers that the author has given, nothing is left. Returns the proof, and its Lean for a claim
with the name `name`. A goal with nothing of the claim in it is not what the author speaks of. -/
private partial def showsAllParts? (claim pf goal : Expr) (name : String) : TacticM (Option (Expr × String)) := do
  let goal ← instantiateMVars goal
  unless goal.consumeMData.isAppOfArity ``And 2 do return none
  let said ← parts (← instantiateMVars claim) pf name
  let known ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)
  let values := (← getLCtx).decls.toArray.filterMap id |>.filter fun d => d.isLet && !d.isImplementationDetail
  let isUsed ← IO.mkRef false
  let rec go (e : Expr) : TacticM (Option (Expr × String)) := do
    if let some (p, q) := e.and? then
      let some (first, one) ← go p | return none
      let some (second, two) ← go q | return none
      let two := if q.and?.isSome && two.startsWith "⟨" then ((two.drop 1).dropEnd 1).toString else two
      return some (← mkAppM ``And.intro #[first, second], s!"⟨{one}, {two}⟩")
    for (type, pf, lean) in said do
      if ← withReducible (isDefEq type e) then
        isUsed.set true
        return some (pf, lean)
    for d in known.reverse do
      if ← withReducible (isDefEq d.type e) then return some (d.toExpr, toString d.userName)
    -- Only a calculation is left out, and no statement about anything else than the values.
    if (e.find? fun e => e.isForall || e.isAppOf ``Exists).isSome then return none
    unless (collectFVars {} e).fvarIds.all fun x => values.any (·.fvarId == x) do return none
    let names := (values.filter fun d => e.containsFVar d.fvarId).toList.map (toString ·.userName)
    let byNumbers := if names.isEmpty then ["omega"] else
      let these := s!"dsimp only [{", ".intercalate names}]"
      ["omega", s!"({these}; omega)", s!"({these}; decide)"]
    for lean in byNumbers do
      let new ← mkFreshExprSyntheticOpaqueMVar e
      if ← closes new.mvarId! lean then
        let lean := if lean.startsWith "(" then ((lean.drop 1).dropEnd 1).toString else lean
        return some (← instantiateMVars new, s!"by {lean}")
    return none
  unless values.any fun d => goal.containsFVar d.fvarId do return none
  let saved ← saveState
  if let some found ← go goal then if ← isUsed.get then return some found
  restoreState saved
  return none
where
  parts (type pf : Expr) (lean : String) : MetaM (Array (Expr × Expr × String)) := do
    let some (p, q) := type.and? | return #[(type, pf, lean)]
    return (← parts p (← mkAppM ``And.left #[pf]) (lean ++ ".1")) ++ (← parts q (← mkAppM ``And.right #[pf]) (lean ++ ".2"))

/-- `claim` is known to what is said from here on, though the goal is closed. See `afterClosed?`. -/
private def keepAfterClosed (g : MVarId) (claim pf : Expr) : TacticM Unit := do
  let next ← g.withContext do
    let next ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
    let (_, next) ← (← next.mvarId!.assert (← mkPropHypName claim) claim pf).intro1P
    return next
  modifyGoalTracking fun gt => { gt with afterClosed? := some next }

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
    -- `exact by omega` is `omega`.
    let found := match res.recordedLean with
      | .inl t => if t.startsWith "by " && !t.contains '\n' then Sum.inr (t.drop 3).toString else Sum.inl t
      | found => found
    match found with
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
    g2.withContext do
      if let some (pf, lean) ← showsAllParts? claimType (.fvar h) (← g2.getType) (toString hypName) then
        g2.assign pf
        replaceMainGoal []
        recordGoalClosed g2
        modifyGoalTracking fun gt => { gt with closedInOtherWords := true }
        recordMove `exact [("proof", lean)]

/-- Whether `claim` says of all objects what `g` says of those that the statement introduced, with the same names and no other assumptions than it has -/
private def isAboutAll (claim : Expr) (g : MVarId) : TacticM Bool := g.withContext do
  let mut claim := (← instantiateMVars claim).consumeMData
  unless claim.isForall do return false
  let mut free := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  -- An assumption of the statement that the claim leaves out would make it say more than what was shown.
  let mut left ← free.filterM fun d => isProp d.type
  while claim.isForall do
    let some d := free.find? (·.userName == claim.bindingName!) <|> left.find? (·.type == claim.bindingDomain!) | return false
    unless ← withReducible (isDefEq d.type claim.bindingDomain!) do return false
    free := free.filter (·.fvarId != d.fvarId)
    left := left.filter (·.fvarId != d.fvarId)
    claim := (claim.bindingBody!.instantiate1 d.toExpr).consumeMData
  return left.isEmpty && (← withReducible (isDefEq claim (← instantiateMVars (← g.getType))))

/-- "Hence there is no solution when n ≥ 2", at the end: it follows from what the whole proof has shown. Nothing of it is recorded, since the proof has ended. -/
private def followsFromWhole (propStx : Syntax) (reason : ResolvedReason) : TacticM Bool := do
  unless reason matches .none do return false
  let some root := (← getGoalTracking).rootGoal? | return false
  if ((← getMCtx).findDecl? root).isNone || !(← root.isAssigned) then return false
  let saved ← saveState
  try
    root.withContext do
      let claim ← instantiateMVars (← Term.withoutErrToSorry <| Tactic.elabTermEnsuringType (← distillPropToTerm propStx) (mkSort .zero))
      let here ← mkFreshExprSyntheticOpaqueMVar claim
      let (_, g) ← (← here.mvarId!.assert (← mkFreshHypName "shown") (← instantiateMVars (← root.getType)) (.mvar root)).intro1P
      let (_, g) ← g.intros
      -- "There is no solution": suppose that there is one.
      let g ← if (← instantiateMVars (← g.getType)).consumeMData.isAppOf ``Not then pure (← g.intro1).2 else pure g
      let g ← g.withContext do forward g (← instantiateMVars (← root.getType)) (.mvar root)
      modifyGoalTracking fun gt => { gt with suppressTacticRecording := true }
      setGoals [g]
      withMainContext do discard <| proveClaimWithAudit (← getMainTarget) #[] .none
    -- What the sentence says is still there for the reader.
    let messages ← Core.getMessageLog
    saved.restore
    Core.setMessageLog messages
    discard <| root.withContext do Tactic.elabTermEnsuringType (← distillPropToTerm propStx) (mkSort .zero)
    return true
  catch _ =>
    undo saved
    return false
where
  /-- With `Q`, if the theorem says "P if and only if Q" or "if P, then Q", and `P` is known -/
  forward (g : MVarId) (type pf : Expr) : TacticM MVarId := do
    let ways ← match type.iff? with
      | some (P, Q) => do pure [(P, Q, ← mkAppM ``Iff.mp #[pf]), (Q, P, ← mkAppM ``Iff.mpr #[pf])]
      | none => pure <| match type.arrow? with
        | some (P, Q) => [(P, Q, pf)]
        | none => []
    for (P, Q, use) in ways do
      let some h ← (← getLCtx).findDeclRevM? fun d => do
          return if !d.isImplementationDetail && (← withReducible (isDefEq d.type P)) then some d.toExpr else none
        | continue
      return (← (← g.assert (← mkFreshHypName) Q (mkApp use h)).intro1P).2
    return g

private def verifyPostCloseRestatement (propStx : Syntax) (reason : ResolvedReason) :
    TacticM Unit := do
  if ← followsFromWhole propStx reason then return
  let term ← distillPropToTerm propStx
  let claimType ← instantiateMVars (← Tactic.elabTermEnsuringType term (mkSort Level.zero))
  if claimType.hasSorry then
    -- "For a solution here, …" is a reason of its own. That `x` is not known any more is because the proof is complete.
    try discard <| Term.withoutErrToSorry <| Tactic.elabTermEnsuringType term (mkSort Level.zero) catch e =>
      unless (← e.toMessageData.toString).startsWith "nothing above says what" do throw e
    throwErrorAt propStx "the proof is complete before this sentence"
  -- "By induction, n < 2^n for every n" says what the whole proof was about.
  let gt ← getGoalTracking
  for g in gt.rootGoal?.toArray ++ gt.generalGoals do
    if ((← getMCtx).findDecl? g).isSome && (← g.isAssigned) && (← isKnownHere g) then
      if ← withReducible (isDefEq claimType (← instantiateMVars (← g.getType))) then return
      -- "By induction, 2^n > n for all n", after a statement that begins with "Let n be a natural number."
      if ← isAboutAll claimType g then return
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
  let isConclusion ← IO.mkRef false
  let tryVerifyInLastClosed : TacticM Bool := do
    if !allowPostClose then return false
    let some closedG ← (return (← getGoalTracking).lastClosedGoal?) | return false
    let savedCoreMsgs := (← getThe Core.State).messages
    let ok ← closedG.withContext do
      try
        let term ← distillPropToTerm propStx
        let claim ← instantiateMVars (← Tactic.elabTermEnsuringType term (mkSort Level.zero))
        -- What was known there is not known any more. The goal itself can be said again: "Therefore, in both cases, x ∈ A."
        let claim ← instantiateMVars claim
        let isLast ← isDefEq claim (← closedG.getType)
        if ← pure isLast <&&> isKnownHere closedG then return true
        if ← wasShown claim then
          -- "Hence A = B" after both parts says more than the last of them.
          isConclusion.set !isLast
          return true
        if (← getGoalTracking).isPartOver || !(← isKnownHere closedG) then return false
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
    return ok
  if (← getGoals).isEmpty then
    if allowPostClose && factStxs.isEmpty then
      if ← tryVerifyInLastClosed then
        unless (← getGoalTracking).closedInOtherWords || (← isConclusion.get) do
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
  -- What is done can be said again, about objects that only that part of the proof knew.
  let isSaidAgain : TacticM Bool := do
    if ← tryVerifyInLastClosed then return true
    return allowPostClose && (← restatesGeneralGoal propStx)
  introLeadingAmbientBinders
  if !factStxs.isEmpty then introLeadingPropArrows
  withMainContext do
    let savedMsgs := (← getThe Core.State).messages
    let (resolvedFacts, claimType) ←
      try
        let rf ← (← chooseFacts factStxs).mapM resolveCitedFact
        let ct ← elabDistillProp propStx
        noteClaim ct
        let curMsgs := (← getThe Core.State).messages
        if curMsgs.toList.length > savedMsgs.toList.length &&
           curMsgs.hasErrors && factStxs.isEmpty then
          if ← isSaidAgain then
            modifyThe Core.State fun st => { st with messages := savedMsgs }
            return ()
        pure (rf, ct)
      catch e =>
        if factStxs.isEmpty then
          if ← isSaidAgain then
            modifyThe Core.State fun st => { st with messages := savedMsgs }
            return ()
        throw e
    if allowPostClose && factStxs.isEmpty && (← matchesClosedSubgoal claimType) then return ()
    unless ← isOfAllCases claimType do throwErrorAt propStx "nothing has shown '{← ppExpr claimType}' in every case. It is only shown in the last one"
    -- "So f is surjective", when `∃ x, f x = z` for any `z` is what is left of that.
    if ← isGeneralGoal claimType then
      let goal ← instantiateMVars (← getMainTarget)
      return ← applyOrAssertClaim goal (← proveClaimWithAudit goal resolvedFacts .none)
    let saved ← saveState
    let goal ← getMainGoal
    modifyGoalTracking fun gt => { gt with goalOfClaim? := some goal }
    -- "(x, y, z) is a solution" says several things, and each has its own reason.
    if factStxs.isEmpty && reason matches .none && (propStx.find? (·.isOfKind ``solutionTerm)).isSome then
      if let some (pf, lean) ← bySolution claimType then
        return ← applyOrAssertClaim claimType { pf, usedFVars := exprFVarIds pf, usedDefs := #[], recordedLean := .inl lean }
    let res ← try withOptions (distill.numberFacts.set · "free") (proveClaimWithAudit claimType resolvedFacts reason) catch e =>
      -- "Hence A = B", when both inclusions are shown and another part of the proof is left.
      undo saved
      if allowPostClose && factStxs.isEmpty then if ← restatesGeneralGoal propStx then return ()
      throw e
    applyOrAssertClaim claimType res

end Distill.English
