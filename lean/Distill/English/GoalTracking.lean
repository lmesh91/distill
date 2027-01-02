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

/-- Whether all that `g` supposes is known where the writer is now. What was shown in one case is not known in the next one. Before anybody has begun that, the writer
is still in the part that is finished. -/
private def isKnownHere (g : MVarId) : TacticM Bool := do
  let gt ← getGoalTracking
  let goals ← getUnsolvedGoals
  let some supposed := (← getMCtx).findDecl? g | return false
  let isFresh := goals.head?.all fun next => gt.awaitedCases.contains next || gt.pendingSubgoals.any (·.1 == next)
  let places := goals.head?.toArray ++ if goals.isEmpty || (isFresh && !gt.isPartOver) then gt.lastClosedGoal?.toArray else #[]
  places.anyM fun place => do
    let some known := (← getMCtx).findDecl? place | return false
    let types ← known.lctx.foldlM (init := #[]) fun types d => return types.push (← instantiateMVars d.type)
    supposed.lctx.allM fun d => do
      if d.isImplementationDetail || known.lctx.contains d.fvarId then return true
      unless ← g.withContext (isProp d.type) do return true
      return types.contains (← instantiateMVars d.type)

/-- Whether `propStx` says what a goal said before its objects were introduced, and that goal is proved. -/
def restatesGeneralGoal (propStx : Syntax) : TacticM Bool := do
  for g in (← getGoalTracking).generalGoals.reverse do
    if ((← getMCtx).findDecl? g).isNone then continue
    let pf ← instantiateMVars (.mvar g)
    if pf.hasExprMVar || pf.hasSorry || !(← isKnownHere g) then continue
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
