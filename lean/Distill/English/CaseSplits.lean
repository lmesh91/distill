import Lean
import Distill.English.Syntax
import Distill.English.PropElab
import Distill.English.Automation
import Distill.English.Construct
import Distill.English.Tactics

/-!
# Distill English Case Splits Construct Module (Phase 10)

Self-contained proof construct module for English case analysis:
- `We consider two cases.` (framing header sentence)
- `Case P holds.` / `Case ¬P holds.` with indented branch proofs

Elaborates to `Classical.byCases` with each branch's hypothesis in scope,
recording `by_cases h : P` + `· ...` (or `case neg => ...`) on the opening branch
and `· ...` on subsequent branches so per-child Lean capture and Lean-view
compilation work identically to `We show that P.`.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core Distill.English

scoped syntax (name := dscConsiderTwoCases) &"We" &"consider" &"two" &"cases" : distill_clause
scoped syntax (name := dscCaseHolds) &"Case" distill_prop : distill_clause

/-- Framing clause `We consider two cases.` Ensures leading binders are introduced and
an open goal exists before the following `Case P holds.` / `Case ¬P holds.` sections. -/
@[distill_clause dscConsiderTwoCases]
def elabConsiderTwoCases : ClauseElab := fun stx _reason => do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  if (← getGoals).isEmpty then
    logWarningAt stx "This step has no effect because all goals are already closed."
    return ()
  withRef stx (recordLeanTactic "-- case split")

/-- If `p` is a negation (`¬Q`, `a ≠ b`, `x ∉ A`, or any alias unfolding to `Q → False`),
return `some Q`. -/
private def unwrapNegProp? (p : Expr) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.isAppOfArity ``Not 1 then
    return some p.appArg!
  if p.isAppOfArity ``Ne 3 then
    let eqConst := mkConst ``Eq p.getAppFn.constLevels!
    return some (mkApp3 eqConst p.appFn!.appFn!.appArg! p.appFn!.appArg! p.appArg!)
  let pw ← whnf p
  if pw.isArrow && (← whnf pw.bindingBody!).isConstOf ``False then
    return some pw.bindingDomain!
  return none

/-- Find an open `distill_case_branch` goal whose local context contains a hypothesis
matching `pTy` (or matching `Q` when `pTy` is `¬¬Q`, returning `some fvarId` to bridge). -/
private def findGoalWithHyp? (goals : List MVarId) (pTy : Expr) :
    TacticM (Option (Nat × Option FVarId)) := do
  for i in [:goals.length] do
    let g := goals[i]!
    if (← g.getTag) != `distill_case_branch then continue
    let found ← g.withContext do
      let lctx ← getLCtx
      let doubleNegInner? ← match ← unwrapNegProp? pTy with
        | some inner => unwrapNegProp? inner
        | none => pure none
      let mut bridge? : Option FVarId := none
      for decl in lctx do
        if !decl.isImplementationDetail then
          if ← try withoutModifyingState (isDefEq decl.type pTy) catch _ => pure false then
            return some none
          if bridge?.isNone then
            if let some q := doubleNegInner? then
              if ← try withoutModifyingState (isDefEq decl.type q) catch _ => pure false then
                bridge? := some decl.fvarId
      return bridge?.map some
    if let some bridge? := found then return some (i, bridge?)
  return none

/-- Run `childTacs` inside `focused`, logging an error and closing leftovers with `sorry`
if the branch does not finish its goal. -/
private def runCaseBranch (headerRef : Syntax) (pTy : Expr) (focused : MVarId)
    (childTacs : Array Syntax) : TacticM Unit := do
  setGoals [focused]
  for child in childTacs do
    evalTactic child
  if !(← getGoals).isEmpty then
    let pStr ← focused.withContext (ppExprOneLine pTy)
    logErrorAt headerRef m!"case '{pStr}' does not finish proving the goal"
    for rem in (← getGoals) do
      rem.assign (← rem.withContext (mkSorry (← rem.getType) true))
      withRef headerRef (recordLeanTactic "sorry -- incomplete case")
  else
    recordGoalClosed focused

/-- Indented section elaborator for `Case P holds.` / `Case ¬P holds.`.
If an open goal already has a hypothesis matching `P`, focuses and proves that branch.
Otherwise splits the main goal with `Classical.byCases`, proves the matching branch
using the indented children, and leaves the sibling branch open for the next `Case`. -/
@[distill_indented_section dscCaseHolds]
def elabCaseHoldsSection : IndentedBlockElab := fun headerRef childTacs => do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let some clause := (extractHeaderClauses headerRef[0]).find? (·.isOfKind ``dscCaseHolds) | return ()
  let propStx := clause[1]
  let pTy ← try (← getMainGoal).withContext (elabDistillProp propStx) catch e =>
    logErrorAt headerRef e.toMessageData; return ()
  let goals ← getGoals
  if goals.isEmpty then
    logWarningAt headerRef "This case has no effect because all goals are already closed."
    return ()
  match ← findGoalWithHyp? goals pTy with
  | some (idx, bridge?) =>
    let mut focused := goals[idx]!
    let rest := goals.take idx ++ goals.drop (idx + 1)
    if let some fv := bridge? then
      let (hName, fName, pStr, focused') ← focused.withContext do
        let d ← fv.getDecl
        let hNm ← mkPropHypName pTy "h"
        let pS ← ppExprOneLine pTy
        let notInner := mkApp (mkConst ``Not) d.type
        let pf := mkLambda `h_not .default notInner (mkApp (mkBVar 0) (mkFVar fv))
        let g1 ← focused.assert hNm pTy pf
        let (_, g2) ← g1.intro1P
        return (hNm, d.userName.eraseMacroScopes, pS, g2)
      focused := focused'
      withRef headerRef (recordLeanTactic s!"have {hName} : {pStr} := fun h_not => h_not {fName}")
    runCaseBranch headerRef pTy focused childTacs
    setGoals rest
    withRef headerRef (recordSectionWrapper .cdot)
  | none =>
    let g0 :: rest := goals | return ()
    let goalTy ← g0.getType
    -- If the opening case is a negation `¬Q` (including `a ≠ b`, `x ∉ A`, or aliases),
    -- split on `Q` and pair the opening block with the negative branch.
    let (baseProp, negFirst) ← g0.withContext do
      match ← unwrapNegProp? pTy with
      | some q => return (q, true)
      | none => return (← instantiateMVars pTy, false)
    let hName ← g0.withContext (mkPropHypName baseProp "h")
    let pStr ← g0.withContext (ppExprOneLine baseProp)
    let notBase := mkApp (mkConst ``Not) baseProp
    let posTy := mkForall hName .default baseProp goalTy
    let negTy := mkForall hName .default notBase goalTy
    let mPos ← g0.withContext (mkFreshExprSyntheticOpaqueMVar posTy)
    let mNeg ← g0.withContext (mkFreshExprSyntheticOpaqueMVar negTy)
    let pf ← g0.withContext (mkAppM ``Classical.byCases #[mPos, mNeg])
    g0.assign pf
    let (_, gPos) ← mPos.mvarId!.intro1P
    let (_, gNeg) ← mNeg.mvarId!.intro1P
    let (focused, sibling) := if negFirst then (gNeg, gPos) else (gPos, gNeg)
    sibling.setTag `distill_case_branch
    runCaseBranch headerRef pTy focused childTacs
    setGoals (sibling :: rest)
    withRef headerRef (recordSectionWrapper (.byCasesBranch (toString hName) pStr negFirst))

end Distill.English
