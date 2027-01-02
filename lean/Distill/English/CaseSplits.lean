import Distill.English.Automation
import Distill.Core.StepRender
import Distill.English.Inductive
import Distill.English.Obligations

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
  let e ← withMainContext do instantiateMVars (← Tactic.elabTerm (← distillPropToTerm.distillFormulaToTerm about .claimed) none)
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
  splitDisjunction h name tree (if steps.isEmpty then .above else .below)

/-- `We consider two cases.` only says what the `Case P holds.` after it will do. -/
private def considerCases : AskingElab := fun ref move _ steps => do
  let .cases about? count := move | throwUnsupportedSyntax
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  if (← getGoals).isEmpty then
    logWarningAt ref "The proof is complete before this sentence."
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
      modifyGoalTracking fun gt => { gt with caseCount? := count }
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
  modifyGoalTracking fun gt => { gt with awaitedCases := gt.awaitedCases.erase focused }
  -- "Step:" begins it. Two cases in it do not.
  if (← getGoalTracking).stepsAhead.any (·.1 == focused) then beginStep focused
  setGoals [focused]
  if ← runBlockOrAdmit headerRef "This case is not finished" childTacs then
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
                isDefEq part (← Tactic.elabTermEnsuringType (← distillPropToTerm fact) (mkSort Level.zero))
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

/-- "Case 2" that is indented as if it were a part of "Case 1". People begin the next case while the first one is not finished, and an editor goes on with the
indentation of the line before. -/
private def beginCase (ref : Syntax) : TacticM Unit := do
  pushInfoLeaf (.ofCustomInfo { stx := ref, value := Dynamic.mk CaseHeading.mk })
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let source := (← getFileMap).source
  let map ← getFileMap
  -- The clause can begin after "Case 2:".
  let written := ref.getRange?.elim "" fun r => String.Pos.Raw.extract source (map.lineStart (map.toPosition r.start).line) r.stop
  let words := (written.splitOn " ").dropWhile (·.toLower != "case") |>.drop 1
  -- "Case 2 | n:" is about a 2, and "Case 2:" and "Case 2 (n is odd):" are numbers.
  let some number := words.head?.bind fun w => do
    let digits := (w.takeWhile Char.isDigit).toString
    let after := (w.drop digits.length).toString
    let isNumber := after.startsWith ":" || after.startsWith "." || (after.isEmpty && (words[1]?.getD "").startsWith "(")
    if isNumber then digits.toNat? else none
    | return
  let level := (← getGoalTracking).caseNumbers
  if let here :: around :: _ := level then
    if here == 0 && number > 1 && around + 1 == number then
      throwErrorAt ref "this is written as a part of Case {around}. Move it out to where \"Case {around}\" begins (Shift+Tab)"
  modifyGoalTracking fun gt => { gt with
    caseNumbers := number :: gt.caseNumbers.drop 1
    ruledOut := if number == 1 then gt.ruledOut.filter (·.level < level.length) else gt.ruledOut }

/-- "P and Q" as one sentence. -/
private def allOf (facts : Array Syntax) : Syntax :=
  if facts.size == 1 then facts[0]! else
    mkNode dpProp #[mkNode dpAnd (facts.foldl (init := #[]) fun items fact =>
      let fact := if isGrammarNode fact then fact else mkNode dpTerm #[fact, mkNullNode]
      if items.isEmpty then #[fact] else items ++ #[mkNullNode, fact])]

private def ruleOut (heading : Syntax) (fact : FVarId) (supposed : Expr) : TacticM Unit :=
  modifyGoalTracking fun gt => { gt with ruledOut := gt.ruledOut.push { fact, supposed, level := gt.caseNumbers.length, heading } }

/-- Record "Either n = 2 or n ≥ 3." for the last case, where `P` is supposed. This is what a proof by cases rests on, so it is a sentence of its own, and Lean
reads it without what the cases before have ruled out. It is about the first of the cases, and `why`, the details that say why `P` is left, are below it. -/
private def recordAllCases (P : Expr) (why : Array (InteractiveStep ⊕ DetailsOnDemand)) : TacticM Unit := withMainContext do
  let isSaid ← say?
  let below (details : Array InteractiveStep) := details.map fun d => { d with nestingDepth := d.nestingDepth + if isSaid then 1 else 0 }
  -- It is shown for who is in none of the cases before, and says so first: "Suppose that n ≠ 2. Since n ≥ 2 and n ≠ 2, n ≥ 3."
  let others ← if isSaid then (← before).mapM fun case => do (← Formula.of (← instantiateMVars (← case.fact.getType))).asClaim else pure #[]
  let said := say "Suppose that {others}." [("others", listPhrases others.toList)]
  let supposed : Array InteractiveStep := if others.isEmpty then #[] else #[{
    id := "", kind := .detail, text := said.text, leanSpans := #[], tactic? := none, sourceMode := .english, origin := .generated, folded := true,
    englishSource? := some said.source }]
  let all (details : Array InteractiveStep) := below (if details.isEmpty then #[] else supposed ++ details)
  let record (value : Dynamic) : TacticM Unit := do pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value })
  for detail in all (why.filterMap (·.getLeft?)) do record (Dynamic.mk detail)
  -- Those that are found when somebody asks go to the same place.
  for later in why.filterMap (·.getRight?) do
    record (Dynamic.mk (← DetailsOnDemand.of (do let found ← later.find; return { found with steps := all found.steps }) later.about?))
where
  before := do
    let (gt, known) := (← getGoalTracking, ← getLCtx)
    return gt.ruledOut.filter fun case => known.contains case.fact && case.level == gt.caseNumbers.length
  say? : TacticM Bool := withMainContext do
  let before ← before
  if before.isEmpty then return false
  let cases ← (before.map (·.supposed) |>.push P).mapM fun c => do (← Formula.of c).asClaim
  let listed := match cases.toList.reverse with
    | [last, first] => joinSentences [first, last] " or "
    | last :: others => joinSentences [joinSentences others.reverse ", ", last] ", or "
    | [] => {}
  let saved ← saveState
  let start ← try
      setGoals [← (← getMainGoal).tryClearMany (before.map (·.fact))]
      saveState
    finally saved.restore (restoreInfo := true)
  recordPassage .cases #[{ sentence := say "Either {cases}." [("cases", listed)] }] start (about? := before[0]?.map (·.heading))

/-- Conclude `P` from what is known in this case: after "Case 1: n is even", the other one can be "n is odd". -/
private def sayInOtherWords (P : Expr) : TacticM Bool := withMainContext do
  let saved ← saveState
  try
    let before := (← getInfoState).trees.size
    let found ← proveClaimWithAudit P #[] .none
    let trees := (← getInfoState).trees
    let detail? (tree : InfoTree) : Option (InteractiveStep ⊕ DetailsOnDemand) := match tree with
      | .node (.ofCustomInfo ci) _ => (.inl <$> ci.value.get? InteractiveStep) <|> (.inr <$> ci.value.get? DetailsOnDemand)
      | _ => none
    let new := trees.toArray.extract before
    modifyInfoState fun s => { s with trees := (trees.toArray.take before ++ new.filter (fun tree => (detail? tree).isNone)).toPArray' }
    recordAllCases P (new.filterMap detail?)
    applyOrAssertClaim P found
    pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk (CaseInOtherWords.mk (← instantiateMVars P)) })
    return true
  catch _ =>
    saved.restore
    return false

/-- Indented section elaborator for `Case P holds.` / `Case ¬P holds.`.
If an open goal already has a hypothesis matching `P`, focuses and proves that branch.
Otherwise splits the main goal with `Classical.byCases`, proves the matching branch
using the indented children, and leaves the sibling branch open for the next `Case`. -/
private def elabCaseHolds (headerRef propStx : Syntax) (childTacs : Array Syntax) : TacticM Unit := do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let goals ← getGoals
  if goals.isEmpty then
    logWarningAt headerRef "The proof is complete before this case."
    return ()
  let pTy ← (← getMainGoal).withContext (elabDistillProp propStx)
  let mut found? ← findGoalWithHyp? goals pTy
  -- "Case P" is one of the cases of a fact "P or Q", if there is one.
  if found?.isNone then
    if ← withRef headerRef (openCases pTy) then found? ← findGoalWithHyp? (← getGoals) pTy
  let goals ← getGoals
  match found? with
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
    -- What is left after the cases before this one can be said in other words.
    let branches := (← getGoalTracking).caseBranchGoals
    if let some idx := goals.findIdx? branches.contains then
      setGoals [goals[idx]!]
      if ← withRef headerRef (sayInOtherWords pTy) then
        runCaseBranch headerRef (← getMainGoal) childTacs
        setGoals (goals.take idx ++ goals.drop (idx + 1))
        return ← withRef headerRef (recordSectionWrapper (if idx > 0 then .custom `swapped_cdot #[] else .cdot))
      setGoals goals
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
    let (hPos, gPos) ← mPos.mvarId!.intro1P
    let (hNeg, gNeg) ← mNeg.mvarId!.intro1P
    let (focused, sibling, other) := if negFirst then (gNeg, gPos, hPos) else (gPos, gNeg, hNeg)
    divideGoal g0 [sibling]
    runCaseBranch headerRef focused childTacs
    setGoals (sibling :: rest)
    ruleOut headerRef other pTy
    let dir := if negFirst then "neg" else "pos"
    withRef headerRef (recordSectionWrapper (.custom `by_cases_branch #[toString hName, pStr, dir]))


/-- Section elaborator for a case whose hypothesis is taken apart: `Case P and Q hold.` and
`Case P and Q hold for some x.` -/
private def elabCaseWithParts (headerRef : Syntax) (facts : Array Syntax) (objects : Array Name)
    (childTacs : Array Syntax) : TacticM Unit := do
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  let goals ← getGoals
  if goals.isEmpty then
    logWarningAt headerRef "The proof is complete before this case."
    return ()
  let mut found? ← findGoalWithFacts? goals facts objects
  if found?.isNone && objects.isEmpty then
    let P ← (← getMainGoal).withContext (elabDistillProp (allOf facts))
    -- The case is one of a fact "P and Q, or R", or it is a case that the author makes.
    if !(← withRef headerRef (openCases P)) then return ← elabCaseHolds headerRef (allOf facts) childTacs
    found? ← findGoalWithFacts? (← getGoals) facts objects
  let goals ← getGoals
  let some (idx, h, pattern) := found? | do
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
    for fact in facts do discard <| elabDistillProp fact
    for d in ← getLCtx do
      if objects.contains d.userName then noteName headerRef d.userName d.toExpr (isNew := true)
  withRef headerRef (recordLeanTactic lean)
  runCaseBranch headerRef (← getMainGoal) childTacs
  setGoals (goals.take idx ++ goals.drop (idx + 1))
  withRef headerRef (recordSectionWrapper (if idx > 0 then .custom `swapped_cdot #[] else .cdot))

/-! ### Cases without indentation

"Case 1: n is even. Then …" goes on until the next case, or until the goal is shown. -/

@[distill_clause dcCaseNumber] def elabCaseNumber : ClauseElab := fun ref _ => do
  beginCase ref
  modifyGoalTracking fun gt => { gt with caseOpens? := some gt.currentStepIdx }

/-- Begin the case where `fact` holds. The steps after it are about this case. -/
@[distill_clause dcOpenCase] def elabOpenCase : ClauseElab := fun ref _ => do
  leaveFlatCase
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  if (← getGoals).isEmpty then
    return ← logWarningAt ref "The proof is complete before this case."
  let P ← elabDistillProp ref[1]
  let mut found? ← findGoalWithHyp? (← getGoals) P
  if found?.isNone then
    if ← openCases P then found? ← findGoalWithHyp? (← getGoals) P
  match found? with
  | some (i, none) => goToGoal i
  | _ =>
    let branches := (← getGoalTracking).caseBranchGoals
    -- After "Case 1: n is even", the other case is that `n` is not even, which can be said in other words.
    if let some i := (← getGoals).findIdx? branches.contains then
      goToGoal i
      if ← sayInOtherWords P then return ← remember (← getRef)
    let (Q, isNegative) := match ← withMainContext (negated? P) with
      | some Q => (Q, true)
      | none => (P, false)
    let g ← getMainGoal
    let h ← g.withContext (mkPropHypName Q)
    let said ← g.withContext (ppExprOneLine Q)
    let goals := (← getGoals).tail
    let ((hYes, yes), (hNo, no)) ← g.withContext do
      let goal ← g.getType
      let yes ← mkFreshExprSyntheticOpaqueMVar (mkForall h .default Q goal)
      let no ← mkFreshExprSyntheticOpaqueMVar (mkForall h .default (mkNot Q) goal)
      g.assign (← mkAppM ``Classical.byCases #[yes, no])
      return (← yes.mvarId!.intro1P, ← no.mvarId!.intro1P)
    setGoals (yes :: no :: goals)
    divideGoal g [yes, no]
    recordLeanTactic s!"by_cases {h} : {said}"
    ruleOut (← getRef) (if isNegative then hYes else hNo) P
    if isNegative then goToGoal 1
  remember (← getRef)
where
  remember (ref : Syntax) : TacticM Unit := do
    let count := (← getGoals).length
    let before ← withMainContext getLCtx
    let g ← getMainGoal
    let others := (← getGoals).tail.filter (← getGoalTracking).caseBranchGoals.contains
    modifyGoalTracking fun gt => { gt with awaitedCases := others.foldl (·.insert ·) (gt.awaitedCases.erase g) }
    modifyGoalTracking fun gt => { gt with flatCase? := some (ref, count, before), lastClaim? := none }

@[distill_clause Move.case] def elabFlatCase : ClauseElab := onMove fun ref move _ => do
  let .case facts objects := move | throwUnsupportedSyntax
  beginCase ref
  if objects.isEmpty then
    withRef ref (elabClause (mkNode ``dcOpenCase #[mkAtom "", allOf facts]))
  else
    leaveFlatCase
    let goals ← getGoals
    let some (i, h, pattern) ← findGoalWithFacts? goals facts objects
      | throwErrorAt ref "there is no case like this"
    goToGoal i
    let lean ← withMainContext do return s!"obtain {pattern} := {(← h.getUserName).eraseMacroScopes}"
    runWritten ref lean
    recordLeanTactic lean

@[distill_indented_section Move.case]
def elabCase : IndentedBlockElab := fun headerRef childTacs => do
  beginCase headerRef
  leaveFlatCase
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
