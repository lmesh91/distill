import Lean
import Distill.Core.Registry
import Distill.Core.StepRender
import Distill.Core.Document
import Distill.Core.Connectives
import Distill.Informalize.Trace

/-!
# Distill.Informalize.Plan

Typed informalizer-only step IR (`PlannedAction` / `PlannedStep`) for the supported core set
(`intro`, `exact`, `apply`, `have`, `ext`, term-mode equivalents, gaps, and opaque fallback),
derived strictly from elaborated proof terms (`Expr`) and `InfoTree` goal/context deltas.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- What a step does: a move that Distill can explain, or something that it has to show as it is. -/
inductive PlannedAction where
  | move (m : Move Formula Reason)
  /-- An English sentence, as it was written. -/
  | english (raw : String)
  /-- The steps for one of several goals. -/
  | branch (goal? : Option Formula)
  /-- A step without an explanation. -/
  | opaque (isTerm : Bool) (goal? : Option Formula)

/-- The Lean source of a step. A step that Distill worked out itself has none, so it is described
here and written when it is rendered. -/
inductive StepSource where
  | written (text : String)
  | intro (names : Array Name)
  | «have» (name : String) (claim proof : Formula)
  | exact (proof : Formula)
  | term (proof : Formula)
  | both (first second : StepSource)
  deriving Inhabited

/-- Planned intermediate step produced by `planDecl` and consumed by `renderPlannedStep`. It holds
mathematics as `Formula`s: nothing is printed until it is rendered. -/
structure PlannedStep where
  idx : Nat
  action : PlannedAction
  sourceMode : StepSourceMode
  origin : StepOrigin := .authored
  folded : Bool := false
  spans : Array RpcSpan
  source : StepSource
  primaryStep? : Option ExtractedStep := none
  generatedChildren : Array InteractiveStep := #[]
  children : Array PlannedStep := #[]
  groupedChildren : Array PlannedStep := #[]
  /-- What automation did inside the step, for a reader who opens it. -/
  trace : Array (Move Formula Reason) := #[]
  /-- The goals that a split leaves. -/
  branches : Array Branch := #[]
  admittedDeps : Array Nat := #[]
  concludes? : Option Expr := none
  isTrivialConclude : Bool := false
  isAdmitted : Bool := false

private def hasSorryExpr (e : Expr) : Bool :=
  e.hasSorry || e.getUsedConstants.contains ``sorryAx

private def mkLeanStep (idx : Nat) (action : PlannedAction) (span : RpcSpan) (source : StepSource)
    (children : Array PlannedStep := #[]) (origin : StepOrigin := .authored)
    (folded : Bool := false) (admittedDeps : Array Nat := #[])
    (concludes? : Option Expr := none) (isTrivialConclude : Bool := false)
    (isAdmitted : Bool := false) : PlannedStep :=
  { idx, action, sourceMode := .lean, origin, folded, spans := #[span], source,
    children, admittedDeps, concludes?, isTrivialConclude, isAdmitted }

private def buildIntroItems (decls : Array LocalDecl) : MetaM (Array (Intro Formula)) := do
  let mut items := #[]
  let mut object? : Option FVarId := none
  for d in decls do
    if d.type.isSort then continue
    if ← isProp d.type then
      let fact ← Formula.of d.type
      if object?.any (isMemOfFVar d.type) then items := items.pop.push (.member fact)
      else items := items.push (.fact fact)
      object? := none
    else
      items := items.push (.object (← Formula.of (mkFVar d.fvarId)))
      object? := some d.fvarId
  return items

private def mergeNatDeps (a b : Array Nat) : Array Nat :=
  let dedup := (a ++ b).foldl (init := #[]) fun acc n =>
    if acc.contains n then acc else acc.push n
  dedup.qsort (· < ·)

private def collectAdmittedDepsFor
    (admittedFVars : Std.HashMap FVarId (Array Nat)) (e : Expr) : Array Nat :=
  (Lean.collectFVars {} e).fvarIds.foldl (init := #[]) fun acc fv =>
    match admittedFVars[fv]? with
    | some ds => mergeNatDeps acc ds
    | none => acc

/-- Detect `Or.elim` / `Or.casesOn` / `Or.rec` applied to a disjunction scrutinee,
returning `(leftProp, rightProp, scrutinee, some (leftBranch, rightBranch))` when branches are
present. -/
private partial def findOrElimInfo? (e : Expr) :
    Option (Expr × Expr × Expr × Option (Expr × Expr)) :=
  let e := e.consumeMData.headBeta
  let fn := e.getAppFn
  let args := e.getAppArgs
  if (fn.isConstOf ``Or.elim || fn.isConstOf ``Or.casesOn || fn.isConstOf ``Or.rec) &&
     args.size >= 4 then
    let branches? := if args.size >= 6 then some (args[4]!, args[5]!) else none
    some (args[0]!, args[1]!, args[3]!, branches?)
  else
    match e with
    | .letE _ _ _ b _ => findOrElimInfo? b
    | _ => none

/-- The step that finishes a goal with a proof that uses `cited` and `reason`. -/
private def concludeWith (goal : Formula) (cited : Array Expr) (reason : Reason)
    (isAssumption isProjection : Bool) : MetaM PlannedAction := do
  let manner := if !reason.isNone then .plain
    else if isAssumption then .known else if isProjection then .inParticular else .plain
  return .move (.claim #[goal] (← cited.mapM (Formula.of ·)) reason manner (closes := true))

mutual

/-- Walk a compound proof term `Expr` and unfold nontrivial proof subterms into folded child steps
under a structural `We show that P.` goal step; returns `none` for simple single-sentence proofs. -/
private partial def planCompoundClose (env : Environment) (declName : Name)
    (lctxBefore : LocalContext) (span : RpcSpan) (goalType val : Expr)
    (idx : Nat := 0) (isGen : Bool := false)
    (admittedDeps : Array Nat := #[]) : MetaM (Option PlannedStep) := do
  let val ← instantiateMVars val
  if (methodOfProof? env val).isSome then return none
  let valClean := val.consumeMData
  if !valClean.isApp || isReflProof valClean then return none
  let origin := if isGen then .generated else .authored
  let trace (claim proof : Expr) : MetaM (Array (Move Formula Reason)) := do
    if (methodOfProof? env proof).isNone then return #[]
    try traceProof { declName, claim, proof } catch _ => return #[]
  let calcSteps := calcSteps goalType valClean
  if calcSteps.size ≥ 2 then
    let some chain ← calcChain declName calcSteps | return none
    -- A step that needs a proof of its own has it inside.
    let mut children := #[]
    let mut traces := #[]
    for (claim, proof) in calcSteps do
      traces := traces ++ (← trace claim proof)
      if let some inside ← planCompoundClose env declName lctxBefore span claim proof children.size true then
        children := children.push inside
      else if isOpaqueProof env proof && !isReflProof proof then
        children := children.push <| mkLeanStep children.size (.opaque true (← Formula.of claim)) span
          (.term (← Formula.of proof)) (origin := .generated)
    let step := mkLeanStep idx (.move chain) span (.exact (← Formula.of valClean)) children
      (origin := origin) (admittedDeps := admittedDeps) (concludes? := some goalType)
    return some { step with trace := traces }
  if isRewriting valClean then
    if isUnsupportedTerm env valClean then return none
    let chain ← calculation declName goalType valClean
    let #[.calculate start links] := chain | return none
    if goalType.eq?.isNone || links.size < 2 then return none
    return some <| mkLeanStep idx (.move (.calculate start links)) span (.exact (← Formula.of valClean))
      (origin := origin) (folded := isGen) (admittedDeps := admittedDeps) (concludes? := some goalType)
  let proofArgs ← collectDirectProofArgs valClean
  let steps ← proofArgs.filterM fun (a, _) => return !(← isTrivialProofArg a)
  if steps.isEmpty then return none
  -- What is left uses the claims of these steps, which stand for their proofs.
  let rest ← valClean.getAppArgs.mapM fun a => do
    match steps.find? (·.1 == a) with
    | some (_, aTy) => mkFreshExprMVar aTy
    | none => return a
  let outer := mkAppN valClean.getAppFn rest
  if isUnsupportedTerm env outer then return none
  let goal ← Formula.of goalType
  let mut children : Array PlannedStep := #[]
  let mut prevShape? : Option (Option Name × Array Name × Nat) := none
  for (a, aTy) in steps do
    let nested? ← planCompoundClose env declName lctxBefore span aTy a children.size true
    if let some nested := nested? then
      children := children.push nested
      prevShape? := none
    else if isUnsupportedTerm env a then
      let (claim, term) := (← Formula.of aTy, StepSource.term (← Formula.of a))
      -- It can be a proof of several steps, such as `fun x hx => ⟨f x, …⟩`.
      let inside ← planExprProof env declName span aTy a
      let isExplained := inside.any fun p => !(p.action matches .opaque .. | .move (.introduce _))
      children := children.push <| if isExplained then
          mkLeanStep children.size (.move (.prove claim {})) span term inside (origin := .generated)
            (concludes? := some aTy) (isAdmitted := inside.any (·.isAdmitted))
        else mkLeanStep children.size (.opaque true claim) span term (origin := .generated)
      prevShape? := none
    else
      let (cited, reason) ← analyzeProofTerm declName lctxBefore aTy a
      let shape := (reason.definition?.map (·.declName), reason.theorems.map (·.declName), cited.size)
      let isSimilar := prevShape? == some shape && !reason.isNone
      prevShape? := some shape
      let claim ← Formula.of aTy
      let action := .move <| .claim #[claim] (← cited.mapM (Formula.of ·)) reason
        (if isSimilar then .similarly else .plain) (closes := false)
      let step := mkLeanStep children.size action span (.have "_" claim (← Formula.of a))
        (origin := .generated) (folded := true) (concludes? := some aTy)
      children := children.push { step with trace := ← trace aTy a }
  let (cited, outerReason) ← analyzeProofTerm declName lctxBefore goalType outer
  let manner := if isProjectionProof valClean && outerReason.isNone then .inParticular else .plain
  let conclude := .move <| .claim #[goal] (← cited.mapM (Formula.of ·)) outerReason manner
    (closes := true)
  let source := .exact (← Formula.of valClean)
  children := children.push <| mkLeanStep children.size conclude span source
    (origin := .generated) (folded := true) (concludes? := some goalType)
  let (_, allReasons) ← analyzeProofTerm declName lctxBefore goalType valClean
  -- A preview of the reasons inside, if there are few.
  let preview := if allReasons.theorems.size ≤ 3 then allReasons.theorems else #[]
  return some <| mkLeanStep idx (.move (.prove goal { theorems := preview })) span source
    (children := children) (origin := origin)
    -- A part without an explanation is never out of sight.
    (folded := isGen && children.all (·.folded))
    (admittedDeps := admittedDeps) (concludes? := some goalType)

/-- Decompose a term-mode proof (lambdas, `have`/`let`, `sorry`, applications) into structured
`PlannedStep`s, falling back conservatively on unsupported constructs (induction, tactics) to
`.opaque`. -/
private partial def planExprProof (env : Environment) (declName : Name) (span : RpcSpan)
    (goalType proofTerm : Expr) (startIdx : Nat := 0)
    (admittedFVars : Std.HashMap FVarId (Array Nat) := {}) : MetaM (Array PlannedStep) := do
  let proofTerm ← instantiateMVars proofTerm
  let goalType ← instantiateMVars goalType
  let term := StepSource.term (← Formula.of proofTerm)
  if proofTerm.isLambda then
    return ← lambdaTelescope proofTerm fun fvars body => do
      let decls ← fvars.mapM (·.fvarId!.getDecl)
      let lctxClean ← withReadableNames (← getLCtx)
      withLCtx lctxClean (← getLocalInstances) do
        let cleanDecls := decls.map fun d => lctxClean.get! d.fvarId
        let items ← buildIntroItems cleanDecls
        let introNames := (cleanDecls.filter (!·.type.isSort)).map (·.userName.eraseMacroScopes)
        let introStep := mkLeanStep startIdx (.move (.introduce items)) span (.intro introNames)
        let mut expectedBodyTy := goalType
        for fv in fvars do
          let tyWhnf ← whnf expectedBodyTy
          if tyWhnf.isForall then
            expectedBodyTy := tyWhnf.bindingBody!.instantiate1 fv
          else
            expectedBodyTy ← inferType body
            break
        let rest ← planExprProof env declName span expectedBodyTy body (startIdx + 1) admittedFVars
        return if items.isEmpty then rest else #[introStep] ++ rest
  if let .letE n t v b _ := proofTerm then
    if !(← isProp t) then
      return ← planExprProof env declName span goalType (b.instantiate1 v) startIdx admittedFVars
    let lctxBefore ← getLCtx
    let claim ← Formula.of t
    let nm := cleanBinderName n true 0
    let vHasSorry := hasSorryExpr v
    let vDeps := collectAdmittedDepsFor admittedFVars v
    let source := StepSource.have nm claim (← Formula.of v)
    let derive (cited : Array Formula) (reason : Reason) : PlannedAction :=
      .move (.claim #[claim] cited reason .plain (closes := false))
    let vStep : PlannedStep ←
      if vHasSorry then
        let gapChild := mkLeanStep 0 (.move .omit) span (.written "sorry") (isAdmitted := true)
        pure <| mkLeanStep startIdx (derive #[] {}) span source
          (children := #[gapChild]) (concludes? := some t) (isAdmitted := true)
      else if isOpaqueProof env v then
        let opChild := mkLeanStep 0 (.opaque true claim) span (.term (← Formula.of v))
        pure <| mkLeanStep startIdx (derive #[] {}) span source
          (children := #[opChild]) (admittedDeps := vDeps) (concludes? := some t)
      else
        let (cited, reason) ← analyzeProofTerm declName lctxBefore t v
        pure <| mkLeanStep startIdx (derive (← cited.mapM (Formula.of ·)) reason) span source
          (admittedDeps := vDeps) (concludes? := some t)
    return ← withLetDecl (Name.mkSimple nm) t v fun fv => do
      let admitted' :=
        if vHasSorry then admittedFVars.insert fv.fvarId! #[startIdx + 1]
        else if !vDeps.isEmpty then admittedFVars.insert fv.fvarId! vDeps
        else admittedFVars
      let tail ←
        planExprProof env declName span goalType (b.instantiate1 fv) (startIdx + 1) admitted'
      return #[vStep] ++ tail
  if hasSorryExpr proofTerm then
    return #[mkLeanStep startIdx (.move .omit) span term (isAdmitted := true)]
  let leafDeps := collectAdmittedDepsFor admittedFVars proofTerm
  let goal ← Formula.of goalType
  if let some (aTy, bTy, _, some (fL, fR)) := findOrElimInfo? proofTerm then
    let planBranch (pTy fBr : Expr) (bIdx : Nat) : MetaM PlannedStep := do
      let kids ←
        if fBr.isLambda then
          lambdaBoundedTelescope fBr 1 fun _ body =>
            planExprProof env declName span goalType body 0 admittedFVars
        else
          withLocalDeclD `h pTy fun fv =>
            planExprProof env declName span goalType (mkApp fBr fv) 0 admittedFVars
      return mkLeanStep bIdx (.move (.case #[← Formula.of pTy] #[])) span term
        (children := kids) (admittedDeps := leafDeps) (isAdmitted := kids.any (·.isAdmitted))
    let disjunction ← Formula.of (mkApp2 (mkConst ``Or) aTy bTy)
    return #[
      mkLeanStep startIdx (.move (.cases disjunction (some 2))) span term (admittedDeps := leafDeps),
      ← planBranch aTy fL (startIdx + 1), ← planBranch bTy fR (startIdx + 2)]
  if let (``Iff.intro, #[p, q, there, back]) := proofTerm.consumeMData.getAppFnArgs then
    let direction (idx : Nat) (a b proof : Expr) : MetaM PlannedStep := do
      let goal ← mkArrow a b
      let kids ← planExprProof env declName span goal proof.consumeMData 0 admittedFVars
      return mkLeanStep idx (.branch (← Formula.of goal)) span term (children := kids)
        (admittedDeps := leafDeps) (isAdmitted := kids.any (·.isAdmitted))
    let first ← direction (startIdx + 1) p q there
    let second ← direction (startIdx + 2) q p back
    let parts := #[← Formula.of (← mkArrow p q), ← Formula.of (← mkArrow q p)]
    return #[mkLeanStep startIdx (.move (.split parts .directions {})) span term
      (admittedDeps := leafDeps), first, second]
  let comp? ←
    planCompoundClose env declName (← getLCtx) span goalType proofTerm startIdx false leafDeps
  if let some comp := comp? then
    return #[comp]
  if isOpaqueProof env proofTerm then
    return #[mkLeanStep startIdx (.opaque true goal) span term (admittedDeps := leafDeps)]
  let (cited, reason) ← analyzeProofTerm declName (← getLCtx) goalType proofTerm
  let isAssump := proofTerm.consumeMData.isFVar
  let action ← concludeWith goal cited reason isAssump (isProjectionProof proofTerm)
  return #[mkLeanStep startIdx action span term (admittedDeps := leafDeps)
    (concludes? := some goalType) (isTrivialConclude := isAssump && reason.isNone)]

end

/-- What the goal `g` asks for. -/
private def goalFormula? (mctx : MetavarContext) (g : MVarId) : Option Formula :=
  (mctx.findDecl? g).map fun md =>
    { expr := (instantiateMVarsCore mctx md.type).1, lctx := md.lctx, mctx }

/-- The goals of a split are the cases of a disjunction, each taken apart into facts and objects.
Only say so when English can say the same: the cases must be exactly the parts that
`Since ..., we consider n cases.` would produce. -/
private def casesMatchDisjunction (ctx : ContextInfo) (lctxBefore : LocalContext) (aTy bTy : Expr)
    (branches : Array Branch) : IO Bool := do
  let count := branches.size
  for branch in branches, i in [:count] do
    let { lctx, .. } := branch.goal
    let ok ← ctx.runMetaM lctx do
      let some cases ← ConnTree.ofProp? ``Or (mkApp2 (mkConst ``Or) aTy bTy) count | return false
      if branch.gives.facts.isEmpty then return count == 2
      let added := newlyIntroducedDeclsPlan lctxBefore lctx
      let facts ← added.filterM (isProp ·.type)
      let objects ← added.filterM fun d => return !(← isProp d.type)
      if facts.size != branch.gives.facts.size || objects.size != branch.gives.objects.size then
        return false
      let some case := cases.leaves[i]? | return false
      let same? ← ConnTree.withExistsParts? case (objects.map (·.userName)) facts.size
        fun vars parts => do
          for (var, object) in vars.zip objects do
            if !(← isDefEq (← inferType var) object.type) then return some false
          let vars' := objects.map (mkFVar ·.fvarId)
          return some <| ← (parts.leaves.zip facts).allM fun (part, fact) =>
            isDefEq (part.replaceFVars vars vars') fact.type
      return same? == some true
    if !ok then return false
  return count ≥ 2

/-- A step by a tactic that a library has a name for, from what it does: it proves the goal, derives
a fact, or changes the goal. -/
private def planMethodStep (declName : Name) (step : ExtractedStep) (method : Method) :
    IO (Option (PlannedAction × Option Expr)) := do
  let some proof := step.assignedExpr? | return none
  let goal :: rest := step.goalsBefore | return none
  let some before := step.mctxBefore.findDecl? goal | return none
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let type ← instantiateMVars before.type
    let (facts, reason) ← analyzeProofTerm declName before.lctx type proof method
    let goalsLeft ← step.goalsAfter.mapM fun (g : MVarId) => do instantiateMVars (← g.getType)
    let facts ← (facts.filter (!goalsLeft.contains ·)).mapM (Formula.of ·)
    if step.goalsAfter.length == rest.length then
      return some (.move (.claim #[← Formula.of type] facts reason .plain (closes := true)), type)
    let after? : Option MetavarDecl := step.goalsAfter.head?.bind (step.mctxAfter.findDecl? ·)
    let some after := after? | return none
    if step.goalsAfter.length != rest.length + 1 then return none
    let newType ← instantiateMVars after.type
    let added : Array LocalDecl := newlyIntroducedDeclsPlan before.lctx after.lctx
    withLCtx after.lctx after.localInstances do
      if added.isEmpty then
        if newType == type then return none
        return some (.move (.reduce (← Formula.of newType) (← changedGoalReason type newType) facts), none)
      if newType != type || !(← added.allM (isProp <| LocalDecl.type ·)) then return none
      let claims ← added.mapM (Formula.of <| LocalDecl.type ·)
      return some (.move (.claim claims facts { method? := method } .plain (closes := false)),
        added.back?.map LocalDecl.type)
where
  changedGoalReason (type newType : Expr) : MetaM Reason := do
    if !method.unfolds then return { method? := method }
    let definition? ← unfoldedConcept? (← mkFreshExprMVar newType) type newType.getUsedConstants
    return { definition?, method? := if definition?.isSome then none else method }

/-- Whether a proof puts a statement together from its parts, and leaves all of them to be shown. -/
private def leavesParts (env : Environment) (proof : Expr) : Bool := Id.run do
  let proof := proof.consumeMData
  let some (.ctorInfo info) := proof.getAppFn.constName?.bind env.find? | return false
  let isProp := (env.find? info.induct).any (resultSort? ·.type == some .zero)
  let parts := proof.getAppArgs.extract info.numParams proof.getAppNumArgs
  return isProp && isStructure env info.induct && parts.size ≥ 2 && parts.all (·.consumeMData.isMVar)

/-- What a step by automation did, if that says more than the step itself. -/
private def traceStep (declName : Name) (step : ExtractedStep) (planned : PlannedStep) :
    IO (Array (Move Formula Reason)) := do
  if planned.sourceMode == .english || !planned.children.isEmpty then return #[]
  if !(planned.action matches .move (.claim ..) | .move (.reduce ..)) then return #[]
  let some proof := step.assignedExpr? | return #[]
  let some before := step.goalsBefore.head?.bind step.mctxBefore.findDecl? | return #[]
  ({ step.ctx with mctx := step.mctxAfter }).runMetaM before.lctx do
    let proof ← instantiateMVars proof
    let made := extractHaveProof? proof
    let proof := made.getD proof
    let claim ← instantiateMVars (← if made.isSome then inferType proof else pure before.type)
    let proof := if isTacticProof proof then proof else markMethod step.stxKind proof
    traceProof { declName, claim, proof }

mutual

/-- Plan a step, or show it as it is if that fails: one step must not hide the others. -/
private partial def planStep (declName : Name) (step : ExtractedStep) : IO (Array PlannedStep) := do
  try
    let steps ← planKnownStep declName step
    let #[one] := steps | return steps
    if !one.trace.isEmpty then return steps
    return #[{ one with trace := ← try traceStep declName step one catch _ => pure #[] }]
  catch _ =>
    let goal? := step.goalsBefore.head?.bind (goalFormula? step.mctxBefore)
    return #[{
      idx := step.idx, action := .opaque false goal?, sourceMode := step.sourceMode
      spans := #[step.span], source := .written step.rawSource, primaryStep? := some step
      admittedDeps := step.admittedDeps, isAdmitted := step.hasSorry }]

/-- Classify one atomic `ExtractedStep` into zero or more `PlannedStep`s based on its goal
delta, introduced local declarations, and elaborated proof term. -/
private partial def planKnownStep (declName : Name) (step : ExtractedStep) : IO (Array PlannedStep) := do
  let raw := step.rawSource.trimAscii.toString
  let mkStep (action : PlannedAction) (children : Array PlannedStep := #[])
      (sourceMode : StepSourceMode := .lean)
      (generatedChildren : Array InteractiveStep := step.generatedChildren)
      (concludes? : Option Expr := none)
      (isTrivialConclude : Bool := false) (branches : Array Branch := #[]) : PlannedStep :=
    let isGap :=
      match action with
      | .move .omit => true
      | _ => false
    let isAdm := step.hasSorry || children.any (·.isAdmitted) || isGap
    {
      idx := step.idx
      action
      sourceMode
      spans := #[step.span]
      source := .written raw
      primaryStep? := some step
      generatedChildren
      children
      branches
      admittedDeps := step.admittedDeps
      concludes?
      isTrivialConclude
      isAdmitted := isAdm
    }
  let ciBefore : ContextInfo := { step.ctx with mctx := step.mctxBefore }
  let ciAfter : ContextInfo := { step.ctx with mctx := step.mctxAfter }
  let env := step.ctx.env
  let goalBefore? := step.goalsBefore.head?.bind fun g => step.mctxBefore.findDecl? g
  let target? := step.goalsBefore.head?.bind (goalFormula? step.mctxBefore)
  let goalAfter? := step.goalsAfter.head?.bind fun g => step.mctxAfter.findDecl? g
  let lctxBefore := goalBefore?.map (·.lctx) |>.getD {}
  let lctxAfter := goalAfter?.map (·.lctx) |>.getD lctxBefore
  let planKids : IO (Array PlannedStep) :=
    step.children.foldlM (init := #[]) fun acc c => return acc ++ (← planStep declName c)
  if step.sourceMode == .english then
    let act :=
      if step.hasSorry && (raw == "Proof omitted." || raw == "proof omitted.") then .move .omit
      else .english raw
    return #[mkStep act (children := ← planKids) (sourceMode := .english)]
  if !step.children.isEmpty && isBranchContainerKind step.stxKind then
    return #[mkStep (.branch target?) (children := ← planKids)]
  if step.hasSorry && step.children.isEmpty then
    return #[mkStep (.move .omit)]
  let mkOpaque := do
    let mut branches : Array Branch := #[]
    if step.goalsAfter.length ≥ step.goalsBefore.length then
      let numNew := max 1 (step.goalsAfter.length - (step.goalsBefore.length - 1))
      for g in step.goalsAfter.take numNew do
        let some goal := goalFormula? step.mctxAfter g | continue
        let mut gives : CaseFacts := {}
        if numNew ≥ 2 then
          let added := newlyIntroducedDeclsPlan lctxBefore goal.lctx
          gives ← try
            ciAfter.runMetaM goal.lctx do
              let (facts, objects) ← added.foldlM (init := (#[], #[])) fun (facts, objects) d => do
                if ← isProp d.type then return (facts.push (← Formula.of d.type), objects)
                return (facts, if hasMadeUpName d then objects else objects.push d.userName)
              return { facts := withoutRepeats facts, objects }
          catch _ => pure {}
        branches := branches.push { goal, gives }
    if let some (aTy, bTy, _, _) := step.assignedExpr?.bind findOrElimInfo? then
      if ← try casesMatchDisjunction ciAfter lctxBefore aTy bTy branches catch _ => pure false then
        let (disjunction, a, b) ← ciAfter.runMetaM lctxBefore do
          return (← Formula.of (mkApp2 (mkConst ``Or) aTy bTy), ← Formula.of aTy, ← Formula.of bTy)
        if branches.all (·.gives.facts.isEmpty) then
          branches := branches.zipWith (fun br f => { br with gives.facts := #[f] }) #[a, b]
        return #[mkStep (.move (.cases disjunction (some branches.size))) (branches := branches)]
    return #[mkStep (.opaque false target?) (branches := branches)]
  -- An instance such as `Decidable p` is not proved, although there can be proofs in it.
  if step.goalsBefore == [termGoal] then
    if let some goal := goalBefore? then
      if !(← ciBefore.runMetaM lctxBefore (isProp goal.type)) then return #[]
  if let some method := methodExplaining? env step.stxKind then
    match ← planMethodStep declName step method with
    | some (action, concludes?) => return #[mkStep action (concludes? := concludes?)]
    | none => return ← mkOpaque
  -- Goal closed (`exact` / term proof)
  if step.goalsAfter.length < step.goalsBefore.length || step.goalsAfter.isEmpty then
    if !step.hasTermInfo then return ← mkOpaque
    let some val := step.assignedExpr? | return ← mkOpaque
    let valClean := val.consumeMData
    let planViaExpr : IO (Array PlannedStep) :=
      match goalBefore? with
      | some md =>
        try ciAfter.runMetaM lctxBefore <|
          planExprProof env declName step.span md.type valClean step.idx
        catch _ => pure #[]
      | none => pure #[]
    let hasCases := (findOrElimInfo? valClean).any (·.2.2.2.isSome)
    if hasCases || valClean.isAppOfArity ``Iff.intro 4 then
      let dec ← planViaExpr
      if !dec.isEmpty then
        return dec.mapIdx fun i ps =>
          if i == 0 then { ps with primaryStep? := some step, source := .written raw } else ps
    if valClean.isLambda then
      let dec ← planViaExpr
      if !dec.isEmpty then
        return dec.mapIdx fun i ps =>
          if i == dec.size - 1 then
            { ps with
              primaryStep? := some step
              source := if dec.size == 1 then .written raw else ps.source }
          else ps
    if let some md := goalBefore? then
      let comp? ←
        try
          ciAfter.runMetaM lctxBefore do
            let ty ← instantiateMVars md.type
            planCompoundClose env declName lctxBefore step.span ty val
              step.idx false step.admittedDeps
        catch _ => pure none
      if let some comp := comp? then
        return #[{
          comp with
          primaryStep? := some step
          source := .written raw
          generatedChildren := step.generatedChildren
        }]
    if isOpaqueProof env val then return ← mkOpaque
    let (mdType, action, isTrivial) ←
      ciAfter.runMetaM lctxBefore do
        let mdType ← instantiateMVars (goalBefore?.map (·.type) |>.getD (mkSort Level.zero))
        let (cited, reason) ←
          analyzeProofTerm declName lctxBefore mdType val
        let restates ←
          if cited.size == 1 && reason.isNone then
            try isDefEq cited[0]! mdType catch _ => pure false
          else pure false
        let isAssumption := val.consumeMData.isFVar || restates
        let reason := if isAssumption then { reason with definition? := none } else reason
        let action ← concludeWith (← Formula.of mdType) cited reason isAssumption
          (isProjectionProof val)
        return (mdType, action, isAssumption && reason.isNone)
    return #[mkStep action (concludes? := if goalBefore?.isSome then some mdType else none)
      (isTrivialConclude := isTrivial)]
  let leanExt? ← match step.assignedExpr?, goalBefore? with
    | some val, some md =>
      try ciAfter.runMetaM lctxBefore (extTheoremUsed? md.type val) catch _ => pure none
    | _, _ => pure none
  let byExtensionality (ext : Name) : Reason :=
    { theorems := #[{ declName := ext, name := .named <|
        (findByDecl? env ext).map (·.phrase) |>.getD "extensionality" }] }
  -- Goal split (`ext` / `apply`)
  if step.goalsAfter.length > step.goalsBefore.length then
    let ext? := step.usedConstants.find? (isExtLemma env) <|> leanExt?
    let splits := step.assignedExpr?.any (leavesParts env)
    if ext?.isNone && !splits then
      if step.hasNestedTactic || !step.hasTermInfo then return ← mkOpaque
      let some val := step.assignedExpr? | return ← mkOpaque
      if isUnsupportedTerm env val then return ← mkOpaque
    let (bad, allSub, parts) ← ciAfter.runMetaM lctxAfter do
      let mut bad := false
      let mut allSub := !step.goalsAfter.isEmpty
      let mut parts : Array Formula := #[]
      for g in step.goalsAfter do
        if let some md := step.mctxAfter.findDecl? g then
          let (isBad, isSub, part) ← withLCtx md.lctx md.localInstances do
            let ty ← instantiateMVars md.type
            if !(← try isProp ty catch _ => pure false) || ty.hasMVar then
              return (true, false, default)
            let added := newlyIntroducedDeclsPlan lctxBefore md.lctx
            if !added.isEmpty && ext?.isSome then
              if added.size == 2 &&
                 added[1]!.type.isAppOfArity ``Membership.mem 5 &&
                 ty.isAppOfArity ``Membership.mem 5 then
                let lhs := added[1]!.type.appFn!.appArg!
                let rhs := ty.appFn!.appArg!
                let sub? ←
                  try some <$> mkAppM ``HasSubset.Subset #[lhs, rhs] catch _ => pure none
                if let some sub := sub? then
                  return (false, isSubsetExpr sub, ← Formula.of sub)
              let closedTy ← mkForallFVars (added.map fun d => mkFVar d.fvarId) ty
              return (false, isSubsetExpr closedTy, ← Formula.of closedTy)
            return (false, isSubsetExpr ty, ← Formula.of ty)
          if isBad then
            bad := true
          else
            if !isSub then allSub := false
            parts := parts.push part
      return (bad, allSub, parts)
    if bad then return ← mkOpaque
    if let some ext := ext? then
      let into := if parts.size == 2 && allSub then .inclusions else .extensional
      let reason := byExtensionality ext
      -- Each goal starts with the objects that the lemma introduces.
      let branches ← step.goalsAfter.toArray.mapM fun g => do
        let goal := (goalFormula? step.mctxAfter g).getD default
        let added := newlyIntroducedDeclsPlan lctxBefore goal.lctx
        try
          ciAfter.runMetaM goal.lctx do
            let objects ← added.filterM fun d => return !d.type.isSort && !(← isProp d.type)
            let names ← withReadableNames goal.lctx
            return { goal, intro := ← buildIntroItems added
                     introNames := objects.map (names.get! ·.fvarId |>.userName), introSpan := step.span }
        catch _ => return { goal }
      let branches := branches.mapIdx fun i (b : Branch) => { b with goal := parts[i]?.getD b.goal }
      return #[mkStep (.move (.split parts into reason)) (branches := branches)]
    if splits then
      let isIff := step.assignedExpr?.any (·.consumeMData.isAppOf ``Iff.intro)
      return #[mkStep (.move (.split parts (if isIff then .directions else .parts) {}))]
    let reason ←
      match step.assignedExpr?, goalBefore? with
      | some val, some md =>
        try ciAfter.runMetaM lctxBefore do
          return { theorems := (← analyzeProofTerm declName lctxBefore md.type val).2.theorems }
        catch _ => pure {}
      | _, _ => pure {}
    return #[mkStep (.move (.split parts .parts reason))]
  -- Single-goal transition (`intro` / `have` / `apply`)
  let introduced := newlyIntroducedDeclsPlan lctxBefore lctxAfter
  if !introduced.isEmpty then
    let isPureIntro :=
      match step.assignedExpr? with
      | some val =>
        !isUnsupportedTerm env val && (extractHaveProof? val).isNone && (isPureLambdaToMVar val || isExtLambdaToMVar env val)
      | none => false
    if isPureIntro then
      let lctxClean ← ciAfter.runMetaM lctxAfter (withReadableNames lctxAfter)
      let items ← ciAfter.runMetaM lctxAfter do
        withLCtx lctxClean (← getLocalInstances) do
          buildIntroItems (introduced.map fun d => lctxClean.get! d.fvarId)
      let firstName? := (introduced.find? fun d => items.any fun
        | .object x _ => x.expr == .fvar d.fvarId
        | .member f => isMemOfFVar f.expr d.fvarId
        | .described xs _ => xs.any (·.expr == .fvar d.fvarId)
        | .fact _ => false).map fun d => toString (lctxClean.get! d.fvarId).userName
      let autoChildren ←
        if !step.generatedChildren.isEmpty then
          pure #[]
        else
          let entry? ← match goalBefore? with
            | some mdB =>
              try ciBefore.runMetaM lctxBefore (resolveOverload? mdB.type) catch _ => pure none
            | none => pure none
          match goalBefore?, entry? with
          | some mdB, some concept =>
            try
              let after ← ciBefore.runMetaM lctxBefore do
                let unfolded := match ← whnf (← instantiateMVars mdB.type), firstName? with
                  | .forallE _ d b bi, some x => .forallE (.mkSimple x) d b bi
                  | e, _ => e
                Formula.of unfolded (inWords := true)
              pure #[{
                idx := 0
                action := .move (.reduce after { definition? := concept })
                sourceMode := .english
                origin := .generated
                folded := true
                spans := #[step.span]
                source := .written s!"dsimp [{concept.declName}]"
              }]
            catch _ => pure #[]
          | _, _ => pure #[]
      return #[mkStep (.move (.introduce items)) (children := autoChildren)]
    -- `ext x` says first what is to be shown for all `x`, since the goal did not say it.
    if let (some ext, some goal) := (leanExt?, goalAfter?) then
      let (forAll, items) ← ciAfter.runMetaM lctxAfter do
        withLCtx (← withReadableNames lctxAfter) (← getLocalInstances) do
          let decls ← introduced.mapM (·.fvarId.getDecl)
          let forAll ← mkForallFVars (introduced.map (·.toExpr)) (← instantiateMVars goal.type)
          -- It is said before the objects are there.
          return ({ ← Formula.of forAll with lctx := lctxBefore }, ← buildIntroItems decls)
      let names := (introduced.filter (!·.type.isSort)).map (·.userName.eraseMacroScopes)
      return #[
        { mkStep (.move (.reduce forAll (byExtensionality ext))) (generatedChildren := #[]) with
          source := .written s!"apply {ext}" },
        { mkStep (.move (.introduce items)) with source := .intro names }]
    let haveVal? :=
      introduced.back?.bind (·.value?) <|> (step.assignedExpr?.bind extractHaveProof?)
    if haveVal?.isNone && step.children.isEmpty then
      return ← mkOpaque
    -- `rw … at h` looks for a proof by `rfl` inside, which is not worth a word.
    let isRewrite := haveVal?.any fun val => isRewriting val && !isOpaqueProof env val
    if step.children.isEmpty then
      if let some val := haveVal? then
        if isOpaqueProof env val then return ← mkOpaque
    let (claims, cited, reason) ← ciAfter.runMetaM lctxAfter do
      let claims ← (← introduced.filterM (isProp ·.type)).mapM (Formula.of ·.type)
      let primaryType := (claims.back?.map (·.expr)).getD (mkSort Level.zero)
      match haveVal? with
      | some val =>
        let (cited, reason) ←
          analyzeProofTerm declName lctxBefore primaryType val
        return (claims, ← cited.mapM (Formula.of ·), reason)
      | none =>
        return (claims, #[], {})
    let kids ← if isRewrite then pure #[] else planKids
    let some primary := claims.back? | return kids
    -- `have : P := by omega` is one step, not a step with another one inside.
    if let #[{ action := .move (.claim _ facts reason@{ method? := some _, .. } _ true), trace, .. }] := kids then
      return #[{ mkStep (.move (.claim claims facts reason .plain (closes := false)))
        (concludes? := primary.expr) with trace }]
    return #[mkStep (.move (.claim claims cited reason .plain (closes := false))) (children := kids)
      (concludes? := primary.expr)]
  let some val := step.assignedExpr? | return ← mkOpaque
  let valClean := val.consumeMData
  -- `subst` changes the facts too.
  let replacesVariable := (valClean.find? fun e => substitutions.any e.isAppOf).isSome
  if !step.hasTermInfo || step.hasNestedTactic || replacesVariable ||
     isUnsupportedTerm env valClean || !valClean.isApp then
    return ← mkOpaque
  let some goalAfter := step.goalsAfter.head?.bind (goalFormula? step.mctxAfter)
    | return ← mkOpaque
  let (facts, reason) ←
    match goalBefore? with
    | some md =>
      try ciAfter.runMetaM lctxBefore do
        let (facts, reason) ← analyzeProofTerm declName lctxBefore md.type val
        if !isRewriting val then return (#[], reason)
        return (← (facts.filter (· != goalAfter.expr)).mapM (Formula.of ·), reason)
      catch _ => pure (#[], {})
    | none => pure (#[], {})
  return #[mkStep (.move (.reduce goalAfter reason facts))]

end

/-- Merge adjacent Lean-authored `intro x` + `intro hx` pairs (where `hx : x ∈ S`) into a single
`Let x ∈ S.` introduction step while preserving the original pair in `groupedChildren`. -/
private partial def groupPlannedSteps (steps : Array PlannedStep) : Array PlannedStep := Id.run do
  let mut out : Array PlannedStep := #[]
  let mut i := 0
  while h : i < steps.size do
    let cur := { steps[i] with children := groupPlannedSteps steps[i].children }
    if h2 : i + 1 < steps.size then
      let nxt := steps[i + 1]
      match cur.action, nxt.action with
      | .move (.introduce #[.object x _]), .move (.introduce #[.fact fact]) =>
        if cur.sourceMode == .lean && nxt.sourceMode == .lean &&
            x.expr.isFVar && isMemOfFVar fact.expr x.expr.fvarId! then
          out := out.push {
            idx := out.size
            action := .move (.introduce #[.member fact])
            sourceMode := .lean
            spans := cur.spans ++ nxt.spans
            source := .both cur.source nxt.source
            primaryStep? := cur.primaryStep?
            generatedChildren := cur.generatedChildren ++ nxt.generatedChildren
            groupedChildren := #[cur, nxt]
            admittedDeps := mergeNatDeps cur.admittedDeps nxt.admittedDeps
          }
          i := i + 2
          continue
      | _, _ => pure ()
    out := out.push { cur with idx := out.size }
    i := i + 1
  return out

/-- Count the leading named and instance binders of a declaration type, stopping before trailing
universal quantifiers that belong inside the conclusion: `∀ x, …` after a hypothesis. A variable in
braces, as in `(h : 0 < x) {y : Nat}`, is not one of those. `hypotheses` are the ones before `e`. -/
partial def countExplicitBindersM (e : Expr) (hypotheses : Array Expr := #[]) : MetaM Nat := do
  match e with
  | .forallE n d b info =>
    let c := n.eraseMacroScopes
    if b.hasLooseBVar 0 || info.isInstImplicit || (!c.isAnonymous && !n.hasMacroScopes) then
      let isP ← try isProp d catch _ => pure false
      -- Objects are said before the hypotheses, so they cannot be about one.
      if !isP && !hypotheses.isEmpty && (info.isExplicit ||
        hypotheses.any fun h => d.containsFVar h.fvarId!) then return 0
      withLocalDeclD (if c.isAnonymous then `x else c) d fun fv =>
        return 1 + (← countExplicitBindersM (b.instantiate1 fv)
          (if isP && !info.isInstImplicit then hypotheses.push fv else hypotheses))
    else return 0
  | _ => return 0

/-- Propagate 1-based admitted-step dependencies through `admittedDeps` so downstream steps that
rely on a `sorry`/gap hypothesis are tagged with `verifiedGivenAdmitted`. -/
private partial def annotateAdmittedSteps
    (steps : Array PlannedStep) (admMap : Std.HashMap FVarId (Array Nat)) :
    Array PlannedStep × Std.HashMap FVarId (Array Nat) := Id.run do
  let mut curMap := admMap
  let mut out : Array PlannedStep := #[]
  let mut i := 0
  for ps in steps do
    let mut deps := ps.admittedDeps
    let (kids, kidMap) := annotateAdmittedSteps ps.children curMap
    curMap := kidMap
    if let some st := ps.primaryStep? then
      if let some assigned := st.assignedExpr? then
        deps := mergeNatDeps deps (collectAdmittedDepsFor curMap assigned)
      for k in kids do deps := mergeNatDeps deps k.admittedDeps
      let isGap :=
        match ps.action with
        | .move .omit => true
        | _ => false
      let isAdm := st.hasSorry || isGap
      let stepDeps := if isAdm then mergeNatDeps deps #[i + 1] else deps
      if !stepDeps.isEmpty then
        let lctxB :=
          (st.goalsBefore.head?.bind fun g => st.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
        let lctxA :=
          (st.goalsAfter.head?.bind fun g => st.mctxAfter.findDecl? g).map (·.lctx) |>.getD lctxB
        for nd in newlyIntroducedDeclsPlan lctxB lctxA do
          curMap := curMap.insert nd.fvarId stepDeps
    out := out.push { ps with children := kids, admittedDeps := deps }
    i := i + 1
  return (out, curMap)

/-- The goals that splits have left so far, so that a block of steps for one of them can be paired
with it regardless of nesting, reordering (`case`/`swap`), or intervening steps. -/
private abbrev PendingBranches := Std.HashMap MVarId Branch

/-- Identify the `MVarId` focused/discharged by a branch container (`·` or `case ... =>`),
optionally filtered by `pred`. -/
private def findFocusedGoal? (s : ExtractedStep) (pred : MVarId → Bool := fun _ => true)
    (allowHead : Bool := false) : Option MVarId :=
  let discharged? := s.goalsBefore.find? fun g =>
    pred g &&
    (!s.goalsAfter.contains g ||
      s.mctxAfter.eAssignment.contains g || s.mctxAfter.dAssignment.contains g)
  let firstChild? := s.children[0]?.bind fun c =>
    c.goalsBefore.head?.bind fun g => if pred g then some g else none
  let head? :=
    if allowHead then s.goalsBefore.head?.bind fun g => if pred g then some g else none
    else none
  discharged? <|> firstChild? <|> head?

/-- Recursively pair split/case subgoals with their corresponding branch containers by `MVarId`,
and merge `show P` steps with their focused `·` child block. -/
private partial def pairBranchGoals
    (steps : Array PlannedStep) (initPending : PendingBranches := {}) :
    Array PlannedStep × PendingBranches := Id.run do
  let mut out : Array PlannedStep := #[]
  let mut pending := initPending
  for ps in steps do
    let mut matched? : Option Branch := none
    match ps.action with
    | .branch _ =>
      if let some g := ps.primaryStep?.bind (findFocusedGoal? · pending.contains true) then
        matched? := pending[g]?
        pending := pending.erase g
    | _ =>
      -- Several goals that differ only in what is left to show are not cases of anything.
      if ps.branches.any fun b => !b.gives.facts.isEmpty || !b.intro.isEmpty then
        let goals := (ps.primaryStep?.map (·.goalsAfter)).getD []
        for (g, b) in goals.toArray.zip ps.branches do pending := pending.insert g b
    let (kids, pNext) := pairBranchGoals ps.children pending
    pending := pNext
    match ps.action, matched? with
    | .branch _, some b =>
      if !b.gives.facts.isEmpty then
        let restates := match (kids[0]?.map (·.action) : Option PlannedAction) with
          | some (.move (.introduce #[.fact f])) => b.gives.facts.any f.same
          | _ => false
        out := out.push { ps with
          action := .move (.case b.gives.facts b.gives.objects)
          children := if restates then kids.extract 1 kids.size else kids }
      else
        let intro : Array PlannedStep := if b.intro.isEmpty then #[] else #[{
          idx := 0, action := .move (.introduce b.intro), sourceMode := .lean, spans := #[b.introSpan]
          source := .intro b.introNames }]
        out := out.push { ps with action := .branch b.goal, children := intro ++ kids }
    | .branch goal?, none =>
      let merged? : Option PlannedStep :=
        out.back?.bind fun prev =>
          let isShow := prev.primaryStep?.map (·.stxKind == ``Lean.Parser.Tactic.show) == some true
          let goalMatches :=
            match prev.primaryStep?.bind (·.goalsAfter.head?),
                  ps.primaryStep?.bind (findFocusedGoal? ·) with
            | some g1, some g2 => g1 == g2
            | _, _ => false
          if isShow && goalMatches && !kids.isEmpty then
            some { prev with
              action := .move (.prove (goal?.getD default) {}), spans := prev.spans ++ ps.spans,
              source := .both prev.source ps.source, children := kids,
              isAdmitted := prev.isAdmitted || ps.isAdmitted,
              admittedDeps := mergeNatDeps prev.admittedDeps ps.admittedDeps }
          else none
      match merged? with
      | some merged => out := out.set! (out.size - 1) merged
      | none => out := out.push { ps with children := kids }
    | _, _ => out := out.push { ps with children := kids }
  return (out, pending)

/-- Plan all steps of an `ExtractedDecl` (tactic-mode or term-mode). -/
def planDecl (d : ExtractedDecl) : IO (Array PlannedStep) := do
  if !d.steps.isEmpty then
    let mut flatPlanned : Array PlannedStep := #[]
    for s in d.steps do
      flatPlanned := flatPlanned ++ (← planStep d.declName s)
    let (rawPlanned, _) := pairBranchGoals flatPlanned
    return (annotateAdmittedSteps (groupPlannedSteps rawPlanned) {}).1
  else if d.endsUnfinished then return #[]
  else if let some val := d.proofTerm? then
    let planned ←
      try
        d.ctx.runMetaM {} do
          let nBinders ← countExplicitBindersM d.declType
          forallBoundedTelescope d.declType (some nBinders) fun fvars bodyTy => do
            let reduced ← whnfHeadPred (mkAppN val fvars) (fun _ => pure false)
            let rec peel (e : Expr) : Nat → Expr
              | 0 => e
              | n + 1 =>
                match e with
                | .lam _ _ b _ => peel b n
                | _ => e
            let body := (peel val fvars.size).instantiateRev fvars
            let proof := if body.hasLooseBVars then reduced else body
            planExprProof d.ctx.env d.declName d.span bodyTy proof 0
      catch _ => pure #[]
    return groupPlannedSteps planned
  else return #[]

end Distill.Informalize
