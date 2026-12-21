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
recording `by_cases h : P` + `· ...` on the opening branch and `· ...` on
subsequent branches so per-child Lean capture and Lean-view compilation work
identically to `We show that P.`.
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

/-- Find an open goal whose local context already contains a proposition hypothesis
definitionally equal to `pTy` (e.g., the second branch `¬P` after `Classical.byCases`). -/
private def findGoalWithHyp? (goals : List MVarId) (pTy : Expr) : TacticM (Option Nat) := do
  for i in [:goals.length] do
    let g := goals[i]!
    if (← g.getTag) != `distill_case_branch then continue
    let found ← g.withContext do
      let lctx ← getLCtx
      let mut hit := false
      for decl in lctx do
        if !decl.isImplementationDetail then
          if ← try withoutModifyingState (isDefEq decl.type pTy) catch _ => pure false then
            hit := true
            break
      return hit
    if found then return some i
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
Otherwise splits the main goal with `Classical.byCases (p := P)`, proves the `P` branch
using the indented children, and leaves the `¬P` branch open for the next `Case` section. -/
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
  | some idx =>
    let focused := goals[idx]!
    let rest := goals.take idx ++ goals.drop (idx + 1)
    runCaseBranch headerRef pTy focused childTacs
    setGoals rest
    withRef headerRef (recordSectionWrapper .cdot)
  | none =>
    let g0 :: rest := goals | return ()
    let goalTy ← g0.getType
    let hName ← g0.withContext (mkPropHypName pTy "h")
    let pStr ← g0.withContext (ppExprOneLine pTy)
    let notP := mkApp (mkConst ``Not) pTy
    let posTy := mkForall hName .default pTy goalTy
    let negTy := mkForall hName .default notP goalTy
    let mPos ← g0.withContext (mkFreshExprSyntheticOpaqueMVar posTy)
    let mNeg ← g0.withContext (mkFreshExprSyntheticOpaqueMVar negTy)
    let pf ← g0.withContext (mkAppM ``Classical.byCases #[mPos, mNeg])
    g0.assign pf
    let (_, gPos) ← mPos.mvarId!.intro1P
    let (_, gNeg) ← mNeg.mvarId!.intro1P
    gNeg.setTag `distill_case_branch
    runCaseBranch headerRef pTy gPos childTacs
    setGoals (gNeg :: rest)
    withRef headerRef (recordSectionWrapper (.byCasesBranch (toString hName) pStr))

end Distill.English
