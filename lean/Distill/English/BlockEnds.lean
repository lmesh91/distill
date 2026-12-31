import Distill.English.Automation
import Distill.English.Claims
import Distill.English.KnownGoals
import Distill.English.Recovery

/-!
# The end of a block or case

Finishing a block whose steps showed the goal one part at a time or in other words, and the warning for one that
is not finished.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- What is still to be shown, for the author. -/
def formatRemainingGoals (prefixMsg : String) (remGoals : List MVarId) (openCases : Std.HashSet MVarId := {}) : MetaM MessageData := do
  if let [g] := remGoals then if ← g.withContext do return (← whnfR (← instantiateMVars (← g.getType))).isConstOf ``False then
    return m!"{prefixMsg}: a contradiction is still to be found."
  -- After "Case 1: a and b are odd", what is left is often not about "Case 2: a and b are even", but about everything else.
  let whereNot (g : MVarId) : MetaM String := g.withContext do
    if !openCases.contains g then return ""
    let last := (← getLCtx).decls.toList.reverse.filterMap id |>.filter (!·.isImplementationDetail)
    let refuted ← (last.takeWhile (·.type.isAppOf ``Not)).mapM fun d => do inWords d.type.appArg!
    if refuted.isEmpty then return ""
    return s!", if it is not the case that {" or that ".intercalate refuted.reverse}"
  let parts ← remGoals.mapM fun rem => return (← rem.withContext do inWords (← rem.getType)) ++ (← whereNot rem)
  match parts with
  | [remStr] => return m!"{prefixMsg}: it is left to show that {remStr}."
  | _ => return m!"{prefixMsg}: {parts.length} things are left to show ({"; ".intercalate parts})."

/-- Admit every open goal of an unfinished block. A block that contains a failed step already
reports that error; otherwise warn at `ref`. The `sorry` keeps the declaration from ever being
reported as verified. -/
def admitUnfinishedGoals (ref : Syntax) (prefixMsg : String) (errorsBefore : Nat) :
    TacticM Unit := do
  -- The other case of "Suppose that n is even" never came.
  let supposed := (← getGoalTracking).supposedCases
  let (missing, others) := (← getGoals).partition fun g => supposed.any (·.1 == g)
  for g in missing do
    let some (_, item, message) := supposed.find? (·.1 == g) | continue
    logStepErrorAt item message
    g.admit
  setGoals others
  let remGoals := others
  if remGoals.isEmpty then return
  -- If the statement is not understood, that has been said, and nobody knows what is left to show.
  let isUnderstood ← remGoals.allM fun g => return !(← instantiateMVars (← g.getType)).hasSorry
  if isUnderstood && (← getGoalTracking).stepErrors == errorsBefore then
    logWarningAt ref (← formatRemainingGoals prefixMsg remGoals (← getGoalTracking).caseBranchGoals)
  for rem in remGoals do rem.admit
  setGoals []

/-- A proof of `P ∧ Q` from hypotheses that say `P` and `Q`, of a structure from ones that say each of its laws, or of `P ∨ Q` from one that says one of them.
Returns the Lean for it, and what each hypothesis says. -/
private partial def fromParts? (claim : Expr) (before : LocalContext) : MetaM (Option (Expr × String × Array Expr)) := do
  let claim := (← instantiateMVars claim).consumeMData
  if let .app (.app (.const ``Or _) p) q := claim then
    if let some (h, name, said) ← part? p true then return some (mkApp3 (mkConst ``Or.inl) p q h, s!"(.inl {name})", said)
    if let some (h, name, said) ← part? q true then return some (mkApp3 (mkConst ``Or.inr) p q h, s!"(.inr {name})", said)
    return none
  if let some (make, fields) ← partsOfClaim? claim then
    let shown ← fields.mapM law?
    unless shown.all (·.isSome) do return none
    let shown := shown.filterMap id
    return some (mkAppN make (shown.map (·.1)), s!"⟨{", ".intercalate (shown.map (·.2.1)).toList}⟩", shown.map (·.2.2))
  -- `x ∈ A ∩ B` is "x ∈ A and x ∈ B", in the words that every author uses for it.
  let claim ← if claim.isAppOf ``Membership.mem then
      let shown ← whnf claim
      pure (if shown.isAppOfArity ``And 2 then shown else claim)
    else pure claim
  let_expr And p q := claim | return none
  let some (hp, pName, ps) ← part? p | return none
  let some (hq, qName, qs) ← part? q | return none
  return some (mkApp4 (mkConst ``And.intro) p q hp hq, s!"⟨{pName}, {qName}⟩", ps ++ qs)
where
  /-- "R is an equivalence relation" asks for `R x y → R y x`, and what has been shown is perhaps called "R is symmetric". -/
  law? (field : Expr) : MetaM (Option (Expr × String × Expr)) := do
    for decl in (← getLCtx).decls.toList.reverse.filterMap id do
      if decl.isImplementationDetail || !(← isProp decl.type) then continue
      if ← isDefEq decl.type field then
        return some (mkFVar decl.fvarId, ← writtenForField field (toString decl.userName.eraseMacroScopes), decl.type)
    return none
  part? (p : Expr) (isNew := false) : MetaM (Option (Expr × String × Array Expr)) := do
    for decl in (← getLCtx).decls.toList.reverse.filterMap id do
      -- For "P or Q", the steps have to say which one holds.
      if decl.isImplementationDetail || (isNew && before.contains decl.fvarId) then continue
      if ← withReducibleAndInstances (isDefEq decl.type p) then
        return some (mkFVar decl.fvarId, toString decl.userName.eraseMacroScopes, #[p])
    fromParts? p before

/-- Whether one goal is left, and the last thing that the writer said is a claim. A proof that only says what is
supposed has not finished, also if the rest is easy. -/
def endsWithClaim : TacticM Bool := do
  let [g] ← getGoals | return false
  let some h := (← getGoalTracking).lastClaim? | return false
  return (← g.getDecl).lctx.lastDecl.any (·.fvarId == h)

/-- "Then x ∈ A ∩ B" shows `x ∈ (A ∩ B) ∪ (A ∩ C)`, and "Then b + c = a(k + m)" that `b + c = a j` for some `j`: the end of a proof does not say again what
follows from its last claim by logic alone. -/
private def finishByLogic (headerRef : Syntax) : TacticM Unit := do
  let [g] ← getGoals | return ()
  g.withContext do
    let some last := (← getGoalTracking).lastClaim? | return ()
    let some d := (← getLCtx).find? last | return ()
    let target ← instantiateMVars (← g.getType)
    if target.hasSorry then return ()
    let shown ← (← Formula.of d.type).asClaim
    -- Only from that claim: what else would be needed for it is a step that somebody has to write.
    let fact := (d.toExpr, toString d.userName)
    let some found ← (do
      if let some (found, _) ← Logic.follows? (← sides target) #[fact] then return some found
      if (← instantiateMVars d.type).isForall then forWhatIsKnown? d target else return none) | return ()
    unless found.pf.containsFVar last do return ()
    g.assign (← mkExpectedTypeHint found.pf target)
    setGoals []
    let lean := if found.lean.startsWith ".in" then s!"Or{found.lean}" else found.lean
    withRef headerRef do
      recordLeanTactic s!"exact {lean}" (place := .last)
      recordImplicitDetail .detail (say "This holds because {part}." [("part", shown)]) s!"exact {lean}"
where
  /-- "Hence if not Q, then not P", where not Q has been supposed -/
  forWhatIsKnown? (claim : LocalDecl) (target : Expr) : MetaM (Option Logic.Proof) := do
    let (xs, _, conclusion) ← forallMetaTelescope (← instantiateMVars claim.type)
    unless ← isDefEq conclusion target do return none
    -- What has been known all along is not a step towards the end when it is said again.
    if ← (← getLCtx).anyM fun h => return !h.isImplementationDetail && h.index < claim.index && (← withReducible (isDefEq h.type claim.type)) then
      return none
    let mut lean := toString claim.userName
    for x in xs do
      if ← isProp (← inferType x) then
        let some known ← (← getLCtx).findDeclRevM? fun h => do
            return if !h.isImplementationDetail && (← withReducible (isDefEq h.type (← inferType x))) then some h else none
          | return none
        unless ← isDefEq x known.toExpr do return none
        lean := s!"{lean} {known.userName}"
      else
        let text ← ppExprOneLine (← instantiateMVars x)
        lean := lean ++ (if text.contains ' ' then s!" ({text})" else s!" {text}")
    let pf ← instantiateMVars (mkAppN claim.toExpr xs)
    return if pf.hasExprMVar then none else some { pf, lean }
  sides (e : Expr) : MetaM Expr := do
    let shown ← whnf e
    return if shown.isAppOfArity ``Or 2 then shown else e

/-- To show `P and Q` it is enough to show each of them, and to show `P or Q` one of them, without
repeating the whole at the end. When the steps of a block did that, finish it, and record how. -/
def finishFromParts (headerRef : Syntax) (before : LocalContext) : TacticM Unit := do
  let [g] ← getGoals | return ()
  g.withContext do
    let some (pf, term, parts) ← fromParts? (← g.getType) before | if ← endsWithClaim then finishByLogic headerRef else return ()
    let shown ← parts.mapM fun part => do (← Formula.of part).asClaim
    g.assign pf
    setGoals []
    let parts := listPhrases shown.toList
    let summary := if shown.size == 1 then say "This holds because {part}." [("part", parts)]
      else say "This was shown one part at a time: {parts}." [("parts", parts)]
    withRef headerRef do
      recordLeanTactic s!"exact {term}" (place := .last)
      recordImplicitDetail .detail summary s!"exact {term}"

/-- At the end of a proof that `A = B`, or that P if and only if Q: when the last two claims say one direction each, the
whole is left to the reader. Both have to be used, and nothing else is. -/
def settleBothDirections (ref : Syntax) (before : LocalContext) : TacticM Unit := do
  let [g] ← getGoals | return ()
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    unless target.eq?.isSome || target.iff?.isSome do return ()
    let facts := (← getLCtx).decls.toArray.reverse.filterMap id |>.filter fun d => !d.isImplementationDetail
    let some second := facts[0]? | return ()
    -- "If x ∈ A, then P, so x ∈ B. Conversely, if x ∈ B, then Q, so x ∈ A.": what is in between only leads to the last claim of a sentence.
    for first in facts.extract 1 6 do
      if (← getGoals).isEmpty then return ()
      if [first, second].any fun d => before.contains d.fvarId then return ()
      unless (← isProp first.type) && (← isProp second.type) do return ()
      settle ref g target first second
where
  settle (ref : Syntax) (g : MVarId) (target : Expr) (first second : LocalDecl) : TacticM Unit := g.withContext do
    let saved ← saveState
    let messages ← Core.getMessageLog
    try
      let cited := #[first, second].map fun d => ({ stx := ref, prop := d.type, pf := d.toExpr, fvarIds := #[d.fvarId] } : ResolvedFact)
      let found ← proveClaimWithAudit target cited .none
      -- Nobody has cited these, so nobody may be told that they are not needed.
      if (← Core.getMessageLog).toList.length > messages.toList.length then throwError "one of them is not needed"
      let others := (← getLCtx).decls.toArray.filterMap id |>.filter fun d => !d.isImplementationDetail && d.fvarId != first.fvarId && d.fvarId != second.fvarId
      unless found.usedFVars.contains first.fvarId && found.usedFVars.contains second.fvarId do throwError "one of them says nothing"
      for d in others do if (← isProp d.type) && found.usedFVars.contains d.fvarId then throwError "this needs more"
      let shown ← #[first, second].mapM fun d => do (← Formula.of d.type).asClaim
      let claim ← (← Formula.of target).asClaim
      withRef ref do
        applyOrAssertClaim target found
        recordImplicitDetail .detail (say "Since {parts}, {claim}." [("parts", listPhrases shown.toList), ("claim", claim)]) "-- both directions"
    catch _ =>
      saved.restore (restoreInfo := true)
      Core.setMessageLog messages

/-- At the end of a proof: "so a * b is odd", when it is to be shown that `a * b` is not even. The last claim says
the same as the goal in other words, if each follows from the other in a routine step. -/
def settleInOtherWords (ref : Syntax) : TacticM Unit := do
  let [g] ← getGoals | return ()
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some d := (← getLCtx).lastDecl | return ()
    let claim ← instantiateMVars d.type
    if !(← endsWithClaim) || target.hasSorry || claim.hasSorry then return ()
    -- For "P or Q", the steps have to say which one holds: "x ∈ A, and x ∈ B or x ∈ C" is where a proof of `x ∈ (A ∩ B) ∪ (A ∩ C)` begins.
    let isOr (e : Expr) := return (← whnf e).isAppOfArity ``Or 2
    if (← isOr target) && !(← isOr claim) then return ()
    let saved ← saveState
    let messages ← Core.getMessageLog
    try
      if ← isEnough claim target then
        let found ← proveClaimWithAudit target #[{ stx := ref, prop := claim, pf := d.toExpr, fvarIds := #[d.fvarId] }] .none
        let shown ← (← Formula.of target).asClaim
        return ← withRef ref do
          applyOrAssertClaim target found
          recordImplicitDetail .detail (say "So {claim}." [("claim", shown)]) "-- arithmetic"
      -- Two sentences about different objects do not say the same, and somebody who types a proof has such a last sentence most of the time.
      let objects (e : Expr) : MetaM (Array FVarId) := (collectFVars {} e).fvarIds.filterM fun x => return !(← isProp (← x.getType))
      let (about, aboutGoal) := (← objects claim, ← objects target)
      unless target.isConstOf ``False || (about.all aboutGoal.contains && aboutGoal.all about.contains) do throwError "about something else"
      -- Without the other facts, both ways.
      let follows (given claim : Expr) : TacticM Unit := do
        let goal ← mkFreshExprSyntheticOpaqueMVar (mkForall (← mkFreshHypName) .default given claim)
        let mut (_, g) ← goal.mvarId!.intro1P
        for h in (← getLCtx).decls.toArray.reverse.filterMap id do
          if !h.isImplementationDetail && (← isProp h.type) then g ← g.tryClear h.fvarId
        if (← withRef ref (routine? g)).isNone then throwError "not the same"
      let before ← saveState
      follows target claim
      follows claim target
      undo before
      let found ← proveClaimWithAudit target #[{ stx := ref, prop := claim, pf := d.toExpr, fvarIds := #[d.fvarId] }] .none
      let shown ← (← Formula.of target).asClaim
      withRef ref do
        applyOrAssertClaim target found
        recordImplicitDetail .detail (say "This says that {claim}." [("claim", shown)]) "-- in other words"
    catch _ =>
      undo saved
      Core.setMessageLog messages

where
  /-- "Then g n = 3", where `g n ≥ 3` is to be shown: both relate numbers, and arithmetic needs nothing else. -/
  isEnough (claim target : Expr) : TacticM Bool := do
    let relates (e : Expr) : Bool := match e.consumeMData.getAppFnArgs with
      | (``Eq, #[T, _, _]) | (``LE.le, #[T, _, _, _]) | (``LT.lt, #[T, _, _, _]) | (``GE.ge, #[T, _, _, _])
      | (``GT.gt, #[T, _, _, _]) => T.isConstOf ``Nat || T.isConstOf ``Int
      | _ => false
    unless relates claim && relates target do return false
    let saved ← saveState
    let goal ← mkFreshExprSyntheticOpaqueMVar (mkForall `h .default claim target)
    let mut (_, g) ← goal.mvarId!.intro1P
    for h in (← getLCtx).decls.toArray.reverse.filterMap id do
      if !h.isImplementationDetail && (← isProp h.type) then g ← g.tryClear h.fvarId
    let goals ← getGoals
    let isEnough ← try
        setGoals [g]
        withEnableInfoTree false <| withoutRecover <| evalTactic (← `(tactic| omega))
        pure true
      catch _ => pure false
    undo saved
    setGoals goals
    return isEnough

/-- At the end of a case whose steps are not indented: finish it from its parts, or say that it is not finished. -/
def leaveFlatCase : TacticM Unit := do
  let some (ref, count, before) := (← getGoalTracking).flatCase? | return ()
  modifyGoalTracking fun gt => { gt with flatCase? := none }
  if (← getGoals).length < count then return ()
  let some g := (← getGoals).head? | return ()
  let others := (← getGoals).drop 1
  setGoals [g]
  finishFromParts ref before
  if ← endsWithClaim then withRef ref finishKnownGoal
  settleInOtherWords ref
  let left ← getGoals
  setGoals (others ++ left)
  unless left.isEmpty do
    modifyGoalTracking fun gt => { gt with leftCases := gt.leftCases ++ left.toArray.map (·, ref) }
    unless others.isEmpty do recordLeanTactic "rotate_left" .above

/-- "By Lemma 3, P or Q. Suppose that P. This is a contradiction." shows Q: a case that nobody has begun is done if what it supposes is the goal. -/
def settleOpenCases (ref : Syntax) : TacticM Unit := do
  let goals ← getGoals
  let mut left := []
  for g in goals do
    if (← getGoalTracking).caseBranchGoals.contains g then
      setGoals [g]
      withRef ref finishKnownGoal
      if (← getGoals).isEmpty then continue
    left := left ++ [g]
  setGoals left

/-- Report the cases that nothing has finished. -/
def admitLeftCases : TacticM Unit := do
  for (g, ref) in (← getGoalTracking).leftCases do
    let goals ← getGoals
    unless goals.contains g do continue
    setGoals [g]
    admitUnfinishedGoals ref "This case is not finished" (errorsBefore := 0)
    setGoals (goals.filter (· != g))

end Distill.English
