import Lean
import Distill.Core.Connectives
import Distill.English.Syntax
import Distill.English.PropElab
import Distill.English.Automation
import Distill.English.Construct
import Distill.English.Tactics

/-!
# Distill English Case Splits

Self-contained proof construct module for English case analysis:
- `We consider two cases.` (excluded-middle framing header)
- `Since P ∨ Q, we consider two cases.` (disjunction-elimination header, up to six cases)
- `Case P holds.` / `Case Q holds.` / `Case ¬P holds.` with indented branch proofs
- `Case P and Q hold.` for a case whose hypothesis is a conjunction, giving both facts
- `Case x ∈ A and P x hold for some x.` for a case whose hypothesis says that something exists,
  giving the object and the facts about it

Excluded-middle splits elaborate to `Classical.byCases`; disjunction splits
elaborate to `Or.elim` on the cited local hypothesis (recording the matching `rcases`).
Branches are paired by proposition rather than position.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core Distill.English

scoped syntax (name := dscConsiderTwoCases) &"We" &"consider" &"two" &"cases" : distill_clause
scoped syntax (name := dscSinceConsiderCases) (priority := high)
  (&"Since " <|> &"Because " <|> &"As ") distill_prop ", " (&"we " <|> &"We ") &"consider"
  (&"two" <|> &"three" <|> &"four" <|> &"five" <|> &"six") &"cases" : distill_clause
scoped syntax (name := dscCaseHolds) &"Case" distill_prop : distill_clause
scoped syntax (name := dscCaseFactsHold) &"Case" distill_fact_list &"hold" : distill_clause
scoped syntax (name := dscCaseForSome) (priority := high)
  &"Case" distill_fact_list (&"hold")? "for" &"some" distill_var_list : distill_clause

/-- Framing clause `We consider two cases.` Ensures leading binders are introduced and
an open goal exists before the following `Case P holds.` / `Case ¬P holds.` sections. -/
@[distill_clause dscConsiderTwoCases]
def elabConsiderTwoCases : ClauseElab := fun stx _reason => do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  if (← getGoals).isEmpty then
    logWarningAt stx "This step has no effect because all goals are already closed."
    return ()
  withRef stx (recordLeanTactic "-- case split")

/-- Eliminate `h : tree.ty` in `g`, returning one goal per leaf with its hypothesis name.
Intermediate disjunction hypotheses are cleared so the context matches the recorded `rcases`. -/
private partial def elimDisjunction (g : MVarId) (h : Expr) (tree : ConnTree)
    (used : Array Name := #[]) : MetaM (Array (MVarId × Name)) := do
  let .node _ l r := tree | return #[(g, (← g.withContext h.fvarId!.getUserName))]
  let goalTy ← g.getType
  let mkBranch (side : ConnTree) (used : Array Name) : MetaM (Expr × Name) := g.withContext do
    let name ← mkPropHypName side.ty "h" used
    return (← mkFreshExprSyntheticOpaqueMVar (mkForall name .default side.ty goalTy), name)
  let intoLeaves (m : Expr) (side : ConnTree) (used : Array Name) := do
    let (fv, g') ← m.mvarId!.intro1P
    let out ← elimDisjunction g' (mkFVar fv) side used
    if side matches .leaf _ then return out
    out.mapM fun (g'', name) => return (← g''.tryClear fv, name)
  let (mLeft, _) ← mkBranch l used
  let outL ← intoLeaves mLeft l used
  let used := used ++ outL.map (·.2)
  let (mRight, _) ← mkBranch r used
  let outR ← intoLeaves mRight r used
  g.assign (mkAppN (mkConst ``Or.elim) #[l.ty, r.ty, goalTy, h, mLeft, mRight])
  return outL ++ outR

/-- Disjunction case-split clause `Since P ∨ Q, we consider two cases.` (or three, four, ...).
Eliminates a local hypothesis matching the cited disjunction into one tracked goal per case and
records the equivalent `rcases`. -/
@[distill_clause dscSinceConsiderCases]
def elabSinceConsiderCases : ClauseElab := fun stx _reason => do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let g0 :: rest := ← getGoals | do
    logWarningAt stx "This step has no effect because all goals are already closed."
    return ()
  let countWord := stx[5][0].getAtomVal.trimAscii.toString
  let some count := caseCountOfWord? countWord | throwUnsupportedSyntax
  let disjTy ← g0.withContext (elabDistillProp stx[1])
  let (tree, hyp, hypName) ← g0.withContext do
    let dStr ← ppExprOneLine disjTy
    let some tree ← ConnTree.ofProp? ``Or disjTy count
      | if (← ConnTree.ofProp? ``Or disjTy 2).isNone then
          throwError "cannot split into cases on '{dStr}': expected a disjunction (P ∨ Q)"
        throwError "'{dStr}' does not split into {countWord} cases"
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        if ← try withoutModifyingState (isDefEq decl.type disjTy) catch _ => pure false then
          return (tree, mkFVar decl.fvarId, decl.userName.eraseMacroScopes)
    throwError "cannot split into cases on '{dStr}': no hypothesis matches '{dStr}' in context"
  let branches ← elimDisjunction g0 hyp tree
  modifyGoalTracking fun st =>
    { st with caseBranchGoals := branches.foldl (·.insert ·.1) st.caseBranchGoals }
  setGoals ((branches.map (·.1)).toList ++ rest)
  let pat := tree.pattern " | " "(" ")" (branches.map (·.2))
  withRef stx (recordLeanTactic s!"rcases {hypName} with {pat}")

/-- If `p` is a negation (`¬Q`, `a ≠ b`, `x ∉ A`, or any alias unfolding to `Q → False`),
return `some Q`. -/
private def unwrapNegProp? (p : Expr) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.isAppOfArity ``Not 1 then
    return some p.appArg!
  if p.isAppOfArity ``Ne 3 then
    let eqConst := mkConst ``Eq p.getAppFn.constLevels!
    return some (mkApp3 eqConst p.appFn!.appFn!.appArg! p.appFn!.appArg! p.appArg!)
  match ← whnf p with
  | .forallE _ dom body _ =>
    if body.hasLooseBVars then return none
    return if (← whnf body).isConstOf ``False then some dom else none
  | _ => return none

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

/-- Run `childTacs` inside `focused`, admitting the goal with a warning if they do not close it. -/
private def runCaseBranch (headerRef : Syntax) (focused : MVarId)
    (childTacs : Array Syntax) : TacticM Unit := do
  setGoals [focused]
  if ← runBlockOrAdmit headerRef "This case does not finish" childTacs then
    recordGoalClosed focused

/-- Find an open case-branch goal with a hypothesis that says `facts`, for some `objects` that the
facts can mention. Returns its position, the hypothesis, and an `obtain` pattern for its parts. -/
private def findGoalWithFacts? (goals : List MVarId) (facts : Array Syntax) (objects : Array Name) :
    TacticM (Option (Nat × FVarId × String)) := do
  let branchGoals := (← getGoalTracking).caseBranchGoals
  for g in goals, i in [:goals.length] do
    if !branchGoals.contains g then continue
    let found? ← g.withContext do
      for decl in ← getLCtx do
        if decl.isImplementationDetail || !(← isProp decl.type) then continue
        let pattern? ← withoutModifyingState <| Term.withoutErrToSorry <|
          ConnTree.withExistsParts? decl.type objects facts.size fun _ tree => do
            let same ← (tree.leaves.zip facts).allM fun (part, fact) => do
              try
                isDefEq part (← Tactic.elabTermEnsuringType fact (mkSort Level.zero))
              catch _ => pure false
            if !same then return none
            let mut names := #[]
            for part in tree.leaves do names := names.push (← mkPropHypName part "h" names)
            let objects := String.join (objects.toList.map (s!"{·}, "))
            return some s!"⟨{objects}{tree.pattern ", " "⟨" "⟩" names}⟩"
        if let some pattern := pattern? then return some (decl.fvarId, pattern)
      return none
    if let some (fv, pattern) := found? then return some (i, fv, pattern)
  return none

/-- Section elaborator for a case whose hypothesis is taken apart: `Case P and Q hold.` and
`Case P and Q hold for some x.` -/
private def elabCaseWithParts (headerRef factList : Syntax) (objects : Array Name)
    (childTacs : Array Syntax) : TacticM Unit := do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let goals ← getGoals
  if goals.isEmpty then
    logWarningAt headerRef "This case has no effect because all goals are already closed."
    return ()
  let facts := extractFactList factList
  let some (idx, h, pattern) ← findGoalWithFacts? goals facts objects | do
    let strs := facts.toList.map fun f => (f.reprint.getD "").trimAscii.toString
    let forSome := if objects.isEmpty then "" else
      s!" for some {" and ".intercalate (objects.toList.map toString)}"
    throwErrorAt headerRef "no open case gives {" and ".intercalate strs}{forSome}"
  let g := goals[idx]!
  let lean := s!"obtain {pattern} := {(← g.withContext h.getUserName).eraseMacroScopes}"
  let tac ← match Parser.runParserCategory (← getEnv) `tactic lean with
    | .ok tac => pure tac
    | .error e => throwErrorAt headerRef e
  setGoals [g]
  withEnableInfoTree false <| withoutRecover <| evalTactic tac
  -- The facts can now be read where they hold, which is what hovering over them needs.
  withMainContext do
    for fact in facts do discard <| Tactic.elabTermEnsuringType fact (mkSort Level.zero)
  withRef headerRef (recordLeanTactic lean)
  runCaseBranch headerRef (← getMainGoal) childTacs
  setGoals (goals.take idx ++ goals.drop (idx + 1))
  withRef headerRef (recordSectionWrapper (if idx > 0 then .custom `swapped_cdot #[] else .cdot))

@[distill_indented_section dscCaseFactsHold]
def elabCaseFactsHoldSection : IndentedBlockElab := fun headerRef childTacs => do
  let some clause := (extractHeaderClauses headerRef[0]).find? (·.isOfKind ``dscCaseFactsHold)
    | return ()
  elabCaseWithParts headerRef clause[1] #[] childTacs

@[distill_indented_section dscCaseForSome]
def elabCaseForSomeSection : IndentedBlockElab := fun headerRef childTacs => do
  let some clause := (extractHeaderClauses headerRef[0]).find? (·.isOfKind ``dscCaseForSome)
    | return ()
  let objects := (extractVarList clause[5]).map (·.getId.eraseMacroScopes)
  elabCaseWithParts headerRef clause[1] objects childTacs

/-- Indented section elaborator for `Case P holds.` / `Case ¬P holds.`.
If an open goal already has a hypothesis matching `P`, focuses and proves that branch.
Otherwise splits the main goal with `Classical.byCases`, proves the matching branch
using the indented children, and leaves the sibling branch open for the next `Case`. -/
@[distill_indented_section dscCaseHolds]
def elabCaseHoldsSection : IndentedBlockElab := fun headerRef childTacs => do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let some clause := (extractHeaderClauses headerRef[0]).find? (·.isOfKind ``dscCaseHolds) | return ()
  let propStx := clause[1]
  let goals ← getGoals
  if goals.isEmpty then
    logWarningAt headerRef "This case has no effect because all goals are already closed."
    return ()
  let pTy ← (← getMainGoal).withContext (elabDistillProp propStx)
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
  match inp.splitDisj?, caseCountWord? inp.afterTargets.size with
  | some disjStr, some count => some {
      kind := .split
      english := s!"Since {disjStr}, we consider {count} cases."
      ui := #[.text "Since ", .math disjStr, .text s!", we consider {count} cases."]
    }
  | _, _ => none

end Distill.English
