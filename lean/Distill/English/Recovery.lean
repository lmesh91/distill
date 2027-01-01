import Distill.English.Introductions

/-!
# Going on after a mistake

After a step that fails, its claim or its objects are admitted, so that the steps after it report only their own
mistakes. A proof with such a step is never shown as verified.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private def isCleanExpr (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  return !e.hasSorry && !e.hasExprMVar && !e.getUsedConstants.contains ``sorryAx

private partial def admitHypInRecovery (ty : Expr) (baseName : String := "hadm")
    (splitAnd : Bool := false) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  if !(← g.withContext (isCleanExpr ty)) then return ()
  let tyW ← g.withContext (whnf ty)
  if splitAnd && tyW.isAppOfArity ``And 2 then
    admitHypInRecovery tyW.appFn!.appArg! baseName true
    admitHypInRecovery tyW.appArg! baseName true
    return ()
  let hypName ← g.withContext (mkFreshHypName baseName)
  let tyStr ← g.withContext (ppExprOneLine ty)
  let g1 ← g.assert hypName ty (← g.withContext (mkSorry ty true))
  let (fv, g2) ← g1.intro1P
  let stepNum := (← getGoalTracking).currentStepIdx
  modifyGoalTracking fun gt => { gt with admittedFVars := gt.admittedFVars.insert fv stepNum }
  replaceMainGoal [g2]
  recordLeanTactic s!"have {hypName} : {tyStr} := by sorry -- admitted after error"

private def admitIntroVarInRecovery (xId : Ident) (setTerm? : Option (TSyntax `term))
    (tyStx? : Option Syntax) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let g ← getMainGoal
  if !(← g.withContext do return (← getLCtx).findFromUserName? xId.getId |>.isSome) then
    let varTy? : Option Expr ← g.withContext do
      if let some st := setTerm? then
        try
          let stTy ← whnf (← inferType (← Tactic.elabTerm st none))
          if let some elemTy ← membershipElemType? stTy then return some elemTy
        catch _ => pure ()
      if let some ts := tyStx? then
        try return some (← Tactic.elabTerm ts none) catch _ => pure ()
      for d in (← getLCtx).decls.toList.reverse.filterMap id do
        if !d.isImplementationDetail then
          let dt ← whnf d.type
          if let some elemTy ← membershipElemType? dt then return some elemTy
          if dt.isSort then return some (mkFVar d.fvarId)
      return none
    if let some varTy := varTy? then
      let tyStr ← g.withContext (ppExprOneLine varTy)
      let g1 ← g.assert xId.getId varTy (← g.withContext (mkSorry varTy true))
      let (fv, g2) ← g1.intro1P
      let stepNum := (← getGoalTracking).currentStepIdx
      modifyGoalTracking fun gt => { gt with admittedFVars := gt.admittedFVars.insert fv stepNum }
      replaceMainGoal [g2]
      recordLeanTactic s!"have {xId.getId} : {tyStr} := by sorry -- admitted after error"
  if let some st := setTerm? then
    let memTerm ← `($xId ∈ $st)
    let memTy ← (← getMainGoal).withContext do
      Tactic.elabTermEnsuringType memTerm (mkSort Level.zero)
    admitHypInRecovery memTy s!"h{xId.getId}"

def recoverAfterSentenceError (body : Syntax) : TacticM Unit := do
  if (← getGoals).isEmpty then return ()
  let saved ← saveState
  let msgsBefore := (← getThe Core.State).messages.toList.length
  try
    let clause := mainClause body
    let env ← getEnv
    if let some propStx := claimOf? env clause then
      let claimType ← elabDistillProp propStx
      if (← getThe Core.State).messages.toList.length > msgsBefore then
        restoreState saved
        return ()
      if !(← (← getMainGoal).withContext (isCleanExpr claimType)) then restoreState saved; return ()
      let g ← getMainGoal
      let target ← g.withContext g.getType
      if ← g.withContext (isDefEq claimType target) then
        g.assign (← g.withContext (mkSorry target true))
        setGoals (← getGoals).tail!
        recordLeanTactic "sorry -- admitted after error"
      else admitHypInRecovery claimType
      return ()
    let some (.introduce items) := readMove? env (clauseOf env clause) | return ()
    for item in ← introductions items do
      match item with
      | .described .. => pure ()
      | .member fact =>
        if let `($x:ident ∈ $set) := fact then admitIntroVarInRecovery x (some set) none
      | .object x type? => admitIntroVarInRecovery ⟨x⟩ none type?
      | .fact fact =>
        introLeadingAmbientBinders
        admitHypInRecovery (← elabDistillProp fact) "hadm" (splitAnd := true)
  catch _ => restoreState saved

/-- Report an error in one step and remember it, so the enclosing block does not also warn that
it is unfinished. -/
def logStepErrorAt (ref : Syntax) (msg : MessageData) : TacticM Unit := do
  logErrorAt ref msg
  modifyGoalTracking fun gt => { gt with stepErrors := gt.stepErrors + 1 }

end Distill.English
