import Distill.Core.StepRender
import Distill.English.Inductive

/-!
# Distill English Case Splits

Self-contained proof construct module for English case analysis:
- `We consider two cases.` (excluded-middle framing header)
- `Since P ∨ Q, we consider two cases.` for any number of cases. If `P ∨ Q` is not known yet, it is an
  obligation.
- `We consider the cases of n.` for an object of an inductive type, such as `n = 0` and `n = k + 1` for
  some `k`, or for a fact that can hold for different reasons.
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

/-- The hypothesis that says `type`, if there is one. -/
private def hypothesis? (type : Expr) : MetaM (Option LocalDecl) := do
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      if ← try withoutModifyingState (isDefEq decl.type type) catch _ => pure false then
        return some decl
  return none

/-- Add a fact that says which cases there are. -/
private def addFact (type pf : Expr) : TacticM (Expr × Name) := withMainContext do
  let name ← mkPropHypName type
  let (fvar, g) ← (← (← getMainGoal).assert name type pf).intro1P
  replaceMainGoal [g]
  if pf.hasSorry then markUnproved fvar
  return (mkFVar fvar, name)

/-- Split the goal into the cases of `about`. -/
private def splitInto (ref about : Syntax) (count : Option Nat) (steps : Array Syntax) :
    TacticM Unit := do
  -- An object, and what is written with a symbol, is a term already.
  let term ← try distillPropToTerm about catch _ => pure ⟨about⟩
  let e ← withMainContext do instantiateMVars (← Tactic.elabTerm term none)
  let isFact ← withMainContext do Meta.isProp e
  -- What the cases are about is known, or it has to be shown.
  let mut e := e
  let mut known? := none
  if isFact then
    if let some decl ← withMainContext (hypothesis? e) then
      if !steps.isEmpty then return ← elabStrayIndent ref steps
      known? := some (e, mkFVar decl.fvarId, decl.userName.eraseMacroScopes)
    else
      let needed : Obligation := { claim := e }
      let (pf, evidence) ← needed.prove ref steps
      let (h, name) ← addFact e pf
      needed.record s!"have {name} : {← withMainContext (ppExprOneLine e)}" evidence
      known? := some (e, h, name)
  else if !steps.isEmpty then return ← elabStrayIndent ref steps
  let split (type : Expr) : MetaM (Option ConnTree) := match count with
    | some count => ConnTree.ofProp? ``Or type count
    | none => return match ConnTree.ofVisible ``Or type with | .leaf _ => none | tree => some tree
  let mut tree? ← match known? with
    | some (type, _) => withMainContext (split type)
    | none => pure none
  if tree?.isNone then
    -- Not a disjunction, so ask the inductive type.
    let (statement, lean) ← withMainContext (casesStatement ((known?.map (·.2.1)).getD e))
    let goal ← withMainContext (mkFreshExprSyntheticOpaqueMVar statement)
    let goals ← getGoals
    setGoals [goal.mvarId!]
    runWritten ref lean
    setGoals goals
    let (h, name) ← addFact statement (← instantiateMVars goal)
    recordLeanTactic (s!"have {name} : {← withMainContext (ppExprOneLine statement)} := by\n  " ++
      lean.replace "\n" "\n  ") (if steps.isEmpty then .above else .below)
    known? := some (statement, h, name)
    tree? := some (.ofVisible ``Or statement)
  let (some (_, h, name), some tree) := (known?, tree?) | return ()
  if let some count := count then
    if tree.leaves.size != count then
      throwErrorAt ref "there are {caseCountWord tree.leaves.size} cases, not {caseCountWord count}"
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let branches ← elimDisjunction g h tree
  modifyGoalTracking fun st =>
    { st with caseBranchGoals := branches.foldl (·.insert ·.1) st.caseBranchGoals }
  setGoals ((branches.map (·.1)).toList ++ rest)
  let pattern := tree.pattern " | " "(" ")" (branches.map (·.2))
  recordLeanTactic s!"rcases {name} with {pattern}" (if steps.isEmpty then .above else .below)

/-- `We consider two cases.` only says what the `Case P holds.` after it will do. -/
private def considerCases : AskingElab := fun ref move _ steps => do
  let .cases about? count := move | throwUnsupportedSyntax
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  if (← getGoals).isEmpty then
    logWarningAt ref "This step has no effect because all goals are already closed."
  else
    -- The steps under the sentence are the cases themselves, or show that there are no others.
    let env ← getEnv
    let isCase (step : Syntax) := (readHeader? env step[0] fun
      | m@(.case ..) => some m
      | _ => none).isSome
    let (cases, steps) := if steps[0]?.any isCase then (steps, #[]) else (#[], steps)
    match about? with
    | some about => splitInto ref about count steps
    | none =>
      if !steps.isEmpty then return ← elabStrayIndent ref steps
      recordLeanTactic "-- case split" .above
    if !cases.isEmpty then runCases cases

@[distill_clause Move.cases] def elabCases := considerCases.clause
@[distill_indented_section Move.cases] def elabCasesWithSteps := considerCases.section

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
      let doubleNegInner? ← match ← negated? pTy with
        | some inner => negated? inner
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
private def elabCaseWithParts (headerRef : Syntax) (facts : Array Syntax) (objects : Array Name)
    (childTacs : Array Syntax) : TacticM Unit := do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let goals ← getGoals
  if goals.isEmpty then
    logWarningAt headerRef "This case has no effect because all goals are already closed."
    return ()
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

/-- Indented section elaborator for `Case P holds.` / `Case ¬P holds.`.
If an open goal already has a hypothesis matching `P`, focuses and proves that branch.
Otherwise splits the main goal with `Classical.byCases`, proves the matching branch
using the indented children, and leaves the sibling branch open for the next `Case`. -/
private def elabCaseHolds (headerRef propStx : Syntax) (childTacs : Array Syntax) : TacticM Unit := do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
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
      match ← negated? pTy with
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


@[distill_indented_section Move.case]
def elabCase : IndentedBlockElab := fun headerRef childTacs => do
  let some (facts, objects) := readHeader? (← getEnv) headerRef (fun
    | .case facts objects => some (facts, objects)
    | _ => none) | return ()
  match facts, objects with
  | #[fact], #[] => elabCaseHolds headerRef fact childTacs
  | _, _ => elabCaseWithParts headerRef facts objects childTacs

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

/-- `by_cases h : P` leaves two goals, one with `P` and one with `¬P`. -/
@[distill_step_render by_cases]
def renderByCasesStep : StepRenderFn := fun step => do
  if step.branches.size != 2 || step.branches.all (·.gives.facts.isEmpty) then return none
  return some { kind := .split, phrase := ← Move.say (.cases none (some 2)) }

end Distill.English
