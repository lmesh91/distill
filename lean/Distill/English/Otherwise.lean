import Distill.English.BlockEnds

/-!
# Otherwise

"If P, then …. Otherwise, …." The second sentence, and those after it, are about the case where `P` is false. What
the first one says has to finish its own case. After several such sentences, "otherwise" is what none of them is about,
and after "Case 1" it is the case that is left.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Remember that a sentence says "if P, then Q", in case "otherwise" comes next. -/
def rememberConditional (ref : Syntax) (lastBefore? : Option FVarId) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let st ← getGoalTracking
  let some h := st.lastClaim? | return
  if lastBefore? == some h then return
  let isConditional ← withMainContext do
    let some d := (← getLCtx).find? h | return false
    let some (P, _) := (← instantiateMVars d.type).consumeMData.arrow? | return false
    isProp P
  if isConditional then
    modifyGoalTracking fun gt => { gt with conditionals := gt.conditionals.push (h, gt.currentStepIdx, ref) }

/-- Go on with the case where `P` holds. The other case is left for "otherwise" or "if not P". Returns the name of
the fact that `P` holds. -/
def openCaseWhere (P : Expr) : TacticM Name := withMainContext do
  let (base, isNegative) := match ← negated? P with
    | some R => (R, true)
    | none => (P, false)
  let g ← getMainGoal
  let others := (← getGoals).tail
  let name ← mkPropHypName base
  let goal ← g.getType
  let yes ← mkFreshExprSyntheticOpaqueMVar (mkForall name .default base goal)
  let no ← mkFreshExprSyntheticOpaqueMVar (mkForall name .default (mkNot base) goal)
  g.assign (← mkAppM ``Classical.byCases #[yes, no])
  let (_, gYes) ← yes.mvarId!.intro1P
  let (_, gNo) ← no.mvarId!.intro1P
  recordLeanTactic s!"by_cases {name} : {← ppExprOneLine base}"
  setGoals (gYes :: gNo :: others)
  modifyGoalTracking fun gt => { gt with caseBranchGoals := (gt.caseBranchGoals.insert gYes).insert gNo }
  if isNegative then goToGoal 1
  let fact ← (← Formula.of P).asClaim
  recordImplicitDetail .split (say "Here we consider the case where {fact}." [("fact", fact)]) s!"-- {name}"
  let count := (← getGoals).length
  let known ← withMainContext getLCtx
  let sentence ← getRef
  modifyGoalTracking fun gt => { gt with flatCase? := some (sentence, count, known), lastClaim? := none }
  return name

/-- The sentences "if P, then Q" right before this one. -/
private def conditionalsBefore : TacticM (Array (FVarId × Syntax)) := withMainContext do
  let st ← getGoalTracking
  let lctx ← getLCtx
  let mut step := st.currentStepIdx
  let mut found := #[]
  for (h, s, ref) in st.conditionals.reverse do
    unless s + 1 == step && lctx.contains h do break
    step := s
    found := found.push (h, ref)
  return found.reverse

/-- Finish the case `P` of the main goal with the fact `h : P → Q`, or leave it, and go on where `P` is false. -/
private def leaveCaseOf (h : FVarId) (ref : Syntax) : TacticM Unit := withMainContext do
  let some (P, _) := (← instantiateMVars (← h.getType)).consumeMData.arrow? | return
  let before := (← getGoals).tail
  let name ← withRef ref (openCaseWhere P)
  modifyGoalTracking fun gt => { gt with flatCase? := none }
  let inCase ← getMainGoal
  let some rest := (← getGoals).tail.find? (!before.contains ·) | return
  let some p := (← inCase.getDecl).lctx.findFromUserName? name |>.map (·.fvarId) | return
  inCase.withContext do
    let pf := mkApp (mkFVar h) (mkFVar p)
    let claim ← instantiateMVars (← inferType pf)
    let some hName := (← getLCtx).find? h |>.map (·.userName) | return
    let others := (← getGoals).tail
    setGoals [inCase]
    -- What the sentence says has to be the goal, or say the same.
    applyOrAssertClaim claim { pf, usedFVars := exprFVarIds pf, usedDefs := #[], recordedLean := .inl s!"{hName} {name}" }
    unless (← getGoals).isEmpty do withRef ref finishKnownGoal
    unless (← getGoals).isEmpty do settleInOtherWords ref
    let left ← getGoals
    setGoals (others ++ left)
    unless left.isEmpty do
      recordLeanTactic "rotate_left"
      modifyGoalTracking fun gt => { gt with leftCases := gt.leftCases ++ left.toArray.map (·, ref) }
  let goals ← getGoals
  if let some i := goals.idxOf? rest then goToGoal i

/-- Go to the case that "otherwise" is about. -/
def openOtherwise (ref : Syntax) : TacticM Unit := do
  leaveFlatCase
  if (← getGoals).isEmpty then
    throwErrorAt ref "there is no other case: nothing is left to show"
  let before ← withMainContext getLCtx
  let conditionals ← conditionalsBefore
  if conditionals.isEmpty then
    let st ← getGoalTracking
    let goals ← getGoals
    let left := goals.filter fun g => st.caseBranchGoals.contains g && !st.leftCases.any (·.1 == g)
    let [g] := left | throwErrorAt ref "it is not clear what the other case is. Say what is supposed in it"
    goToGoal (goals.idxOf g)
  else
    for (h, ref) in conditionals do leaveCaseOf h ref
    modifyGoalTracking fun gt => { gt with conditionals := #[] }
    withMainContext do
      for d in ← getLCtx do
        if before.contains d.fvarId || d.isImplementationDetail then continue
        let fact ← (← Formula.of d.type).asClaim
        recordImplicitDetail .split (say "Here we consider the case where {fact}." [("fact", fact)]) s!"-- {d.userName}"
  let count := (← getGoals).length
  let known ← withMainContext getLCtx
  let sentence ← getRef
  modifyGoalTracking fun gt => { gt with flatCase? := some (sentence, count, known), lastClaim? := none }

end Distill.English
