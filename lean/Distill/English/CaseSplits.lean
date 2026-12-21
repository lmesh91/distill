import Lean
import Distill.English.Syntax
import Distill.English.PropElab
import Distill.English.Automation
import Distill.English.Construct
import Distill.English.Tactics

/-!
# Distill English Case Splits Construct Module (Phase 10 + Follow-up Items 1–2)

Self-contained proof construct module for English case analysis:
- `We consider two cases.` (excluded-middle framing header)
- `Since P ∨ Q, we consider two cases.` (disjunction-elimination header)
- `Case P holds.` / `Case Q holds.` / `Case ¬P holds.` with indented branch proofs

Excluded-middle splits elaborate to `Classical.byCases`; disjunction splits
elaborate to `Or.elim` on the cited local hypothesis (recording `rcases h with hL | hR`).
Branches are paired by proposition rather than position.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core Distill.English

scoped syntax (name := dscConsiderTwoCases) &"We" &"consider" &"two" &"cases" : distill_clause
scoped syntax (name := dscSinceConsiderTwoCases) (priority := high)
  (&"Since " <|> &"Because " <|> &"As ") distill_prop ", "
  (&"we " <|> &"We ") &"consider" &"two" &"cases" : distill_clause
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

/-- Disjunction case-split clause `Since P ∨ Q, we consider two cases.`.
Locates a local hypothesis matching `P ∨ Q`, eliminates it via `Or.elim` into two
proposition-tagged branch goals (`P` and `Q`), and records `rcases h with hL | hR`. -/
@[distill_clause dscSinceConsiderTwoCases]
def elabSinceConsiderTwoCases : ClauseElab := fun stx _reason => do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let goals ← getGoals
  let g0 :: rest := goals | do
    logWarningAt stx "This step has no effect because all goals are already closed."
    return ()
  let propStx := stx[1]
  let disjTy ← g0.withContext (elabDistillProp propStx)
  let (pTy, qTy, hExpr, hNameStr) ← g0.withContext do
    let dInst ← instantiateMVars disjTy
    let orApp ←
      if dInst.isAppOfArity ``Or 2 then pure dInst
      else
        let dw ← whnf dInst
        if dw.isAppOfArity ``Or 2 then pure dw
        else
          let dStr ← ppExprOneLine dInst
          throwError "cannot split into cases on '{dStr}': expected a disjunction (P ∨ Q)"
    let pTy := orApp.appFn!.appArg!
    let qTy := orApp.appArg!
    let lctx ← getLCtx
    let mut found? : Option (Expr × String) := none
    for decl in lctx do
      if !decl.isImplementationDetail then
        if ← try withoutModifyingState (isDefEq decl.type dInst) catch _ => pure false then
          found? := some (mkFVar decl.fvarId, toString decl.userName.eraseMacroScopes)
          break
    match found? with
    | some (e, nm) => return (pTy, qTy, e, nm)
    | none =>
      let dStr ← ppExprOneLine dInst
      throwError "cannot split into cases on '{dStr}': no hypothesis matches '{dStr}' in context"
  let goalTy ← g0.getType
  let hLName ← g0.withContext (mkPropHypName pTy "h")
  let hRName ← g0.withContext (mkPropHypName qTy "h" #[hLName])
  let leftTy := mkForall hLName .default pTy goalTy
  let rightTy := mkForall hRName .default qTy goalTy
  let mLeft ← g0.withContext (mkFreshExprSyntheticOpaqueMVar leftTy)
  let mRight ← g0.withContext (mkFreshExprSyntheticOpaqueMVar rightTy)
  let pf ← g0.withContext (mkAppM ``Or.elim #[hExpr, mLeft, mRight])
  g0.assign pf
  let (_, gLeft) ← mLeft.mvarId!.intro1P
  let (_, gRight) ← mRight.mvarId!.intro1P
  modifyGoalTracking fun st =>
    { st with caseBranchGoals := (st.caseBranchGoals.insert gLeft).insert gRight }
  setGoals (gLeft :: gRight :: rest)
  withRef stx (recordLeanTactic s!"rcases {hNameStr} with {hLName} | {hRName}")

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
  if pw.isArrow then
    if (← whnf pw.bindingBody!).isConstOf ``False then
      return some pw.bindingDomain!
  return none

/-- Find an open tracked case-branch goal whose local context contains a hypothesis
matching `pTy` (or matching `Q` when `pTy` is `¬¬Q`, returning `some fvarId` to bridge). -/
private def findGoalWithHyp? (goals : List MVarId) (pTy : Expr) :
    TacticM (Option (Nat × Option FVarId)) := do
  let branchGoals := (← getGoalTracking).caseBranchGoals
  for i in [:goals.length] do
    let g := goals[i]!
    if !branchGoals.contains g then continue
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
private def runCaseBranch (headerRef : Syntax) (focused : MVarId)
    (childTacs : Array Syntax) : TacticM Unit := do
  setGoals [focused]
  for child in childTacs do
    evalTactic child
  if !(← getGoals).isEmpty then
    let remGoals ← getGoals
    logErrorAt headerRef (← formatRemainingGoals "This case does not finish" remGoals)
    for rem in remGoals do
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
    runCaseBranch headerRef focused childTacs
    setGoals rest
    let wrap := if idx > 0 then .custom `swapped_cdot #[] else .cdot
    withRef headerRef (recordSectionWrapper wrap)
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
    modifyGoalTracking fun st =>
      { st with caseBranchGoals := st.caseBranchGoals.insert sibling }
    runCaseBranch headerRef focused childTacs
    setGoals (sibling :: rest)
    let dir := if negFirst then "neg" else "pos"
    withRef headerRef (recordSectionWrapper (.custom `by_cases_branch #[toString hName, pStr, dir]))


/-- Extract formatter for an opening `by_cases` branch (positive-first or negative-first). -/
@[distill_section_extract by_cases_branch]
def extractByCasesBranch : SectionExtractFn := fun args allLines =>
  let hypName := args[0]?.getD "h"
  let pStr := args[1]?.getD "_"
  let negFirst := args[2]? == some "neg"
  let blk :=
    if negFirst then
      let indented := allLines.map fun l => "  " ++ l.replace "\n" "\n  "
      match indented with
      | [] => "case neg => skip"
      | _ => "case neg =>\n" ++ String.intercalate "\n" indented
    else
      let bodyLines := allLines.map (·.replace "\n" "\n  ")
      match bodyLines with
      | [] => "· skip"
      | first :: more => String.intercalate "\n" (("· " ++ first) :: more.map ("  " ++ ·))
  #[s!"by_cases {hypName} : {pStr}\n{blk}"]

/-- Extract formatter for an out-of-order case branch (`rotate_left 1` + `· ...`). -/
@[distill_section_extract swapped_cdot]
def extractSwappedCdot : SectionExtractFn := fun _ allLines =>
  let bodyLines := allLines.map (·.replace "\n" "\n  ")
  let blk :=
    match bodyLines with
    | [] => "· skip"
    | first :: more => String.intercalate "\n" (("· " ++ first) :: more.map ("  " ++ ·))
  #["rotate_left 1\n" ++ blk]

/-- Lean→English renderer for excluded-middle `by_cases` splits. -/
@[distill_step_render by_cases]
def renderByCasesStep : StepRenderFn := fun inp =>
  let hasBranchHyps := inp.afterTargets.size >= 2 && inp.branchHyps.any (!·.isEmpty)
  if !inp.isTerm && hasBranchHyps && inp.afterTargets.size == 2 then
    let txt := "We consider two cases."
    some { kind := .split, english := txt, ui := #[.text txt] }
  else none

/-- Lean→English renderer for disjunction (`Or`) case splits (`rcases`/`cases`/`Or.elim`). -/
@[distill_step_render any]
def renderDisjSplitStep : StepRenderFn := fun inp =>
  inp.splitDisj?.map fun disjStr => {
    kind := .split
    english := s!"Since {disjStr}, we consider two cases."
    ui := #[.text "Since ", .math disjStr, .text ", we consider two cases."]
  }

end Distill.English
