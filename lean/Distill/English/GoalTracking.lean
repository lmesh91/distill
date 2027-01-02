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
                      smallest := if isSame then st.smallest else [], refuting := if isSame then st.refuting else #[]
                      -- These are about the sentence that is being read, and it may be the first one.
                      above := st.above, blocks := st.blocks, blockCount := st.blockCount, blockOf := st.blockOf, lastCase := st.lastCase, ahead? := st.ahead?
                      casesOver := st.casesOver, isAboutAllCases := st.isAboutAllCases }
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
    aboveClosed := if st.above.contains g then st.above else st.above.push g
    blockOf := st.blockOf.insertIfNew g (st.blocks.back?.getD 0)
    hasClosed := true
    afterClosed? := none
    isPartOver := false
    pendingSubgoals := stillPending
    closedSubgoalTypes := closed
  }

/-- Whether `g` is one of several cases or parts. -/
private def isPart (gt : GoalTrackingState) (g : MVarId) : Bool :=
  gt.awaitedCases.contains g || gt.caseBranchGoals.contains g || gt.pendingSubgoals.any (·.1 == g)

private def numberOf? (g : MVarId) : MetaM (Option Nat) := return ((← getMCtx).findDecl? g).map (·.index)

/-- What is read here stands in an indented block. What the block supposes is gone after it. -/
def inBlock (run : TacticM Unit) : TacticM Unit := do
  let outer ← getGoalTracking
  let goal? := (← getUnsolvedGoals).head?
  let isCase := goal?.any (isPart outer)
  modifyGoalTracking fun gt => { gt with blocks := gt.blocks.push (gt.blockCount + 1), blockCount := gt.blockCount + 1 }
  try run finally
    -- "Case 1: P" can be what divides the goal into cases. Then something of it is left, and it is no case itself.
    let over ← match goal? with
      | some g => pure (if isCase && (← getMVars (← instantiateMVars (.mvar g))).isEmpty then #[g] else #[])
      | none => pure #[]
    modifyGoalTracking fun gt => { gt with blocks := outer.blocks, casesOver := gt.casesOver ++ over }

/-- Whether everything that `g` supposes is known at `place`. -/
private def isKnownAt (g place : MVarId) : TacticM Bool := do
  if g == place then return true
  let (some supposed, some known) := ((← getMCtx).findDecl? g, (← getMCtx).findDecl? place) | return false
  let types ← known.lctx.foldlM (init := #[]) fun types d => return types.push (← instantiateMVars d.type)
  supposed.lctx.allM fun d => do
    if d.isImplementationDetail || known.lctx.contains d.fvarId then return true
    unless ← g.withContext (try isProp d.type catch _ => return true) do return true
    return types.contains (← instantiateMVars d.type)

/-- Remember which goals this sentence is a part of the proof of, before anything is done with it. -/
def noteAbove (isAboutAllCases : Bool) : TacticM Unit := do
  let decl? ← Term.getDeclName?
  -- The first sentence of a proof
  modifyGoalTracking fun gt => if gt.declName? == decl? || !gt.blocks.isEmpty then { gt with isAboutAllCases } else
    { gt with isAboutAllCases, above := #[], aboveClosed := #[], blockOf := {}, lastCase := 0, ahead? := none, casesOver := #[], hasClosed := false }
  -- The last sentence can have finished its goal in a way that did not say so.
  let last ← getGoalTracking
  if let some g := last.above.back? then
    if last.declName? == decl? && !last.hasClosed && (← g.isAssigned) then
      if (← getMVars (← instantiateMVars (.mvar g))).isEmpty then modifyGoalTracking fun gt => { gt with aboveClosed := gt.above, hasClosed := true }
  let some next := (← getUnsolvedGoals).head? | return ()
  let gt ← getGoalTracking
  -- What the proof is about is only noted after its first objects are introduced, so there may be nothing yet.
  let isSame := gt.declName? == decl?
  let mut above := #[]
  if isSame then for g in gt.rootGoal?.toArray ++ gt.above ++ gt.generalGoals ++ gt.divided do
    if above.contains g || g == next || ((← getMCtx).findDecl? g).isNone || !(← g.isAssigned) then continue
    if (← getMVars (← instantiateMVars (.mvar g))).contains next then above := above.push g
  let number? ← numberOf? next
  -- What is left after a part was closed was there before that part, and what a claim is added to is made anew.
  let before? ← match gt.above.back? with | some g => numberOf? g | none => pure none
  let isNext := gt.hasClosed && (number?.bind fun n => before?.map fun (m : Nat) => decide (n < m)) == some true
  -- One of several parts supposes nothing new, and a case does.
  -- The base case and the step of an induction are not what "both cases" are.
  let isInductive := gt.inductionGoals.any (·.1 == next)
  let isCase ← pure ((isPart gt next || isNext) && !isInductive) <&&> match above.back? with | some whole => not <$> isKnownAt next whole | none => pure true
  modifyGoalTracking fun gt => { gt with
    above := above.push next, lastCase := if isCase then number?.getD gt.lastCase else gt.lastCase
    -- Goals that one sentence has made and left again are seen here for the first time, and are of this block, too.
    blockOf := (above.push next).foldl (·.insertIfNew · (gt.blocks.back?.getD 0)) gt.blockOf
    hasClosed := false, ahead? := if gt.hasClosed then some (next, gt.awaitedCases.contains next) else gt.ahead? }

/-- The goals that the writer is still inside of, if the last part is finished: those that it was a part of, without those of a block that is over. "In both cases"
is only about what was there before the cases. -/
private def goalsAround : TacticM (Array MVarId) := do
  let gt ← getGoalTracking
  gt.aboveClosed.filterM fun g => do
    let some n ← numberOf? g | return false
    if gt.isAboutAllCases && n ≥ gt.lastCase && gt.lastCase > 0 then return false
    let block := gt.blockOf.getD g 0
    return (block == 0 || gt.blocks.contains block) && !gt.casesOver.contains g

/-- Whether all that `g` supposes is known where the writer is now. Every sentence that is accepted because something has been shown before, and not with a proof of its
own, has to ask this: what one case has shown is not known in the next one, and not after all of them. In a part of the proof that goes on, its goal says what is known, and
otherwise the goals do that the finished part belongs to. -/
def isKnownHere (g : MVarId) : TacticM Bool := do
  if let some next := (← getUnsolvedGoals).head? then
    if ← isKnownAt g next then return true
    -- Before anybody has begun the next part, a sentence can still be about the last one.
    let gt ← getGoalTracking
    unless gt.ahead?.any fun (g, wasAwaited) => g == next && gt.awaitedCases.contains g == wasAwaited do return false
  (← goalsAround).anyM (isKnownAt g)

/-- Whether a goal that says `claim` was shown, and all that it supposes is known here -/
def wasShown (claim : Expr) : TacticM Bool := do
  let gt ← getGoalTracking
  for g in gt.aboveClosed ++ gt.generalGoals ++ gt.closedSubgoalTypes.map (·.1) do
    let some d := (← getMCtx).findDecl? g | continue
    unless (← g.isAssigned) && (collectFVars {} claim).fvarIds.all d.lctx.contains do continue
    let isIt ← g.withContext <| withoutModifyingState do try withReducible (isDefEq claim d.type) catch _ => return false
    if isIt && (← isKnownHere g) then
      let shown ← instantiateMVars (.mvar g)
      if !shown.hasExprMVar && !shown.hasSorry then return true
  return false

/-- The goal that is left in the last case, and the goals from before the cases, if this sentence is about all cases and the last one is not finished yet. After "n = 1 or
n = 2", if neither follows from what is known here, "both cases" are these two. -/
def openLastCase? : TacticM (Option (MVarId × Array MVarId)) := do
  let gt ← getGoalTracking
  unless gt.isAboutAllCases && gt.lastCase > 0 do return none
  let some next := (← getUnsolvedGoals).head? | return none
  unless (← numberOf? next).any (gt.lastCase ≤ ·) do return none
  let isDivided ← next.withContext do
    let some d ← (← getLCtx).findDeclRevM? fun d => do return if d.isImplementationDetail || !(← isProp d.type) then none else some d | return true
    let sides := (ConnTree.ofVisible ``Or (← whnfR (← instantiateMVars d.type))).leaves
    -- "Suppose now that n = 1. Recall that 1 = n or n = 2.": the writer is in one of the two already, in whatever words.
    let isKnown (side : Expr) : TacticM Bool := withoutModifyingState do
      setGoals [(← mkFreshExprSyntheticOpaqueMVar side).mvarId!]
      try
        withCurrHeartbeats <| evalTactic (← `(tactic| first | assumption | omega | (simp_all <;> done)))
        return (← getGoals).isEmpty
      catch _ => return false
    return sides.size < 2 || (← sides.anyM isKnown)
  unless isDivided do return none
  -- "It suffices to show that Q" in the last case makes a goal, too, and that one is only for this case.
  return some (next, ← gt.above.filterM fun g => return (← numberOf? g).any (· < gt.lastCase))

private def isOneOfGoals (claim : Expr) (goals : Array MVarId) : TacticM Bool :=
  goals.anyM fun g => g.withContext <| withoutModifyingState do try isDefEq claim (← g.getType) catch _ => return false

/-- "In both cases, P" in the last case, which is not finished yet: P has to be what all cases are for, since nothing else is known of the others. -/
def isOfAllCases (claim : Expr) : TacticM Bool := do
  let some (_, goals) ← openLastCase? | return true
  isOneOfGoals claim goals

/-- Read a sentence, with the steps under it. In the last case, one about all cases can only say that what all of them are for is shown, in whatever way it says that: an
object that is chosen "in both cases", or a contradiction, is there in this case alone. Every such sentence goes through here, and returns whether that is so. -/
def isAboutItsCases (run : TacticM Unit) : TacticM Bool := do
  let last? ← openLastCase?
  run
  let some (g, goals) := last? | return true
  let isShown ← g.isAssigned <&&> do return (← getMVars (← instantiateMVars (.mvar g))).isEmpty
  return isShown && (← isOneOfGoals (← instantiateMVars (← g.getType)) goals)

def onlyLastCase : MessageData := "only the last case is open here, so this says nothing about the others. Say it in each case, or say what all cases are for"

def matchesClosedSubgoal (claimType : Expr) : TacticM Bool := do
  let _ ← syncGoalTrackingDecl
  let mctx ← getMCtx
  for (sg, ty) in (← getGoalTracking).closedSubgoalTypes.reverse do
    if (mctx.findDecl? sg).isSome && (← sg.isAssigned) then
      if (← try isDefEq claimType ty catch _ => pure false) && (← isKnownHere sg) then return true
  return false

/-- Whether `propStx` says what a goal said before its objects were introduced, or before it was divided into cases, and that goal is proved. It is read where that
goal is, since the last part that was proved need not know the same objects. -/
def restatesGeneralGoal (propStx : Syntax) : TacticM Bool := do
  let gt ← getGoalTracking
  for g in gt.generalGoals.reverse ++ gt.aboveClosed.reverse do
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
    if isIt then
      -- What the sentence says is still there for the reader.
      discard <| g.withContext do Tactic.elabTermEnsuringType (← distillPropToTerm propStx) (mkSort Level.zero)
      return true
  return false

end Distill.English
