import Distill.English.PropElab
import Distill.English.ProofState

/-!
# Keeping track of the goals of a proof

What a step has to know about the steps before it: which goals are open or have been closed, and which
statements were shown on the way. "Therefore A = B" can come after both of its parts, and is then about a goal
that is closed.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

def withCleanLCtx (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  let mut used : Std.HashSet String := {}
  for d in lctx.decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail then
      let raw := d.userName.toString
      if d.userName.hasMacroScopes || raw.contains '✝' || used.contains raw then
        let b := (d.userName.eraseMacroScopes.toString.replace "✝" "").trimAscii.toString
        let b := if b.isEmpty then "x" else b
        let mut cand := b; let mut i := 1
        while used.contains cand do cand := s!"{b}{i}"; i := i + 1
        used := used.insert cand; lctx := lctx.setUserName d.fvarId (Name.mkSimple cand)
      else used := used.insert raw
  withLCtx lctx (← getLocalInstances) k

def syncGoalTrackingDecl : TacticM Bool := do
  let curDecl? ← Term.getDeclName?
  let st ← getGoalTracking
  let mctx ← getMCtx
  let rootValid := st.rootGoal?.map (fun g => (mctx.findDecl? g).isSome) |>.getD false
  let lastValid := st.lastClosedGoal?.map (fun g => (mctx.findDecl? g).isSome) |>.getD true
  if curDecl? != st.declName? || !rootValid || !lastValid then
    -- A goal that was closed on trial is not there any more. The theorem is still the same.
    let isSame := curDecl? == st.declName? && rootValid
    let first? := (← getGoals).head?
    setGoalTracking { declName? := curDecl?, rootGoal? := if isSame then st.rootGoal? else first?
                      smallest := if isSame then st.smallest else [], refuting := if isSame then st.refuting else #[] }
    return true
  return false

def recordLocalLemma (fv : FVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl
  modifyGoalTracking fun st =>
    if st.localLemmas.contains fv then st else { st with localLemmas := st.localLemmas.push fv }

def recordSplitSubgoals (sgs : List MVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl
  let mut arr := (← getGoalTracking).pendingSubgoals
  for sg in sgs do arr := arr.push (sg, ← sg.withContext (instantiateMVars (← sg.getType)))
  modifyGoalTracking fun st => { st with pendingSubgoals := arr }

/-- Whether `g` is what is left of `whole`. What a tactic has introduced stands between them as a delayed assignment. -/
private partial def isLeftOf (g whole : MVarId) : MetaM Bool := do
  if g == whole then return true
  if let some later ← getDelayedMVarAssignment? whole then return ← isLeftOf g later.mvarIdPending
  let some value ← getExprMVarAssignment? whole | return false
  (Expr.collectMVars {} (← instantiateMVars value)).result.anyM fun inner => if inner == whole then return false else isLeftOf g inner

/-- The step of an induction that `g` is what is left of, if nobody is known to have begun it -/
private def stepAhead? (g : MVarId) : TacticM (Option (MVarId × Array FVarId)) := do
  (← getGoalTracking).stepsAhead.findM? fun (step, _) => isLeftOf g step

/-- Somebody has begun this step. -/
def noteBegun (step : MVarId) : TacticM Unit :=
  modifyGoalTracking fun gt => { gt with stepsAhead := gt.stepsAhead.filter (·.1 != step) }

/-- Somebody has begun the step that `g` is what is left of. -/
def beginStep (g : MVarId) : TacticM Unit := do
  if let some (step, _) ← stepAhead? g then noteBegun step

/-- The step of an induction that `g` is what is left of, if nothing in the proof has been about it. It is enough to look at what there is now: a fact about its objects, or something
else to show, means that somebody has begun it, in whatever way. "1 = 1" and two cases that have nothing to do with it are no beginning. -/
def stepNotBegun? (g : MVarId) : TacticM (Option MVarId) := do
  let some (step, objects) ← stepAhead? g | return none
  let some before := (← getMCtx).findDecl? step | return none
  let now ← g.getDecl
  withoutModifyingState <| g.withContext do
    let goal ← instantiateMVars now.type
    let whole ← instantiateMVars before.type
    -- What the goal supposes by itself is introduced without anybody saying so.
    -- A contradiction can have nothing to do with the step, either.
    let mut given? := if goal.consumeMData.isFalse then some #[] else none
    for n in [0 : whole.getForallArity + 1] do
      let (xs, _, body) ← forallMetaBoundedTelescope whole n
      if ← withReducible (isDefEq body goal) then
        given? := some (← xs.mapM fun x => do instantiateMVars (← inferType x))
        break
    let some given := given? | return none
    -- "Suppose for contradiction that 1 = 2" has the opposite of the goal behind it, which the sentence does not say.
    let mut known := given.push (mkNot whole)
    if let some opposite ← negated? whole then known := known.push opposite
    for d in before.lctx do known := known.push (← instantiateMVars d.type)
    for d in now.lctx do
      if d.isImplementationDetail || before.lctx.contains d.fvarId then continue
      let type ← instantiateMVars d.type
      if objects.any type.containsFVar && !known.contains type then return none
    return some step

/-- Whether nobody has begun what is to be shown now. If nothing is left to show, there is no step to begin. -/
def isStepNotBegun : TacticM Bool := do
  let some g := (← getUnsolvedGoals).head? | return false
  return (← stepNotBegun? g).isSome

def recordGoalClosed (g : MVarId) : TacticM Unit := do
  let _ ← syncGoalTrackingDecl
  let st ← getGoalTracking
  let mut stillPending : Array (MVarId × Expr) := #[]
  let mut closed := st.closedSubgoalTypes
  for (sg, ty) in st.pendingSubgoals do
    if ← sg.isAssigned then closed := closed.push (sg, ty)
    else stillPending := stillPending.push (sg, ty)
  setGoalTracking {
    st with
    lastClosedGoal? := some g
    afterClosed? := none
    isPartOver := false
    pendingSubgoals := stillPending
    closedSubgoalTypes := closed
  }

def matchesClosedSubgoal (claimType : Expr) : TacticM Bool := do
  let _ ← syncGoalTrackingDecl
  let mctx ← getMCtx
  for (sg, ty) in (← getGoalTracking).closedSubgoalTypes.reverse do
    if (mctx.findDecl? sg).isSome && (← sg.isAssigned) then
      if (← try isDefEq claimType ty catch _ => pure false) then return true
  return false

/-- Whether `propStx` says what a goal said before its objects were introduced, and that goal is proved. -/
def restatesGeneralGoal (propStx : Syntax) : TacticM Bool := do
  for g in (← getGoalTracking).generalGoals.reverse do
    if ((← getMCtx).findDecl? g).isNone then continue
    let pf ← instantiateMVars (.mvar g)
    if pf.hasExprMVar || pf.hasSorry then continue
    let isIt ← g.withContext <| withoutModifyingState do
      try
        let claim ← Term.withoutErrToSorry <|
          Tactic.elabTermEnsuringType (← distillPropToTerm propStx) (mkSort Level.zero)
        -- "x ∈ A implies x ∈ C" is what `A ⊆ C` means.
        isDefEq (← instantiateMVars claim) (← g.getType)
      catch _ => return false
    if isIt then return true
  return false

end Distill.English
