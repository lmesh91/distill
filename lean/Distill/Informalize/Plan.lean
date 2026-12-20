import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Informalize.Extract

/-!
# Distill.Informalize.Plan

Stage 2 of the `Extract → Plan → Render` informalization pipeline.

Separates **mathematical reasoning structure** from surface phrasing and tactic text:
1. Classifies every Lean step purely from **goal transitions (`mctxBefore`/`mctxAfter`),
   local context deltas, and proof terms (`assignedExpr?`, `usedConstants`)** — never branching
   on raw tactic strings like `"intro"`, `"have"`, or `"ext"`.
2. Plans **term-mode proofs** (when `steps.isEmpty` and `proofTerm?` is present, or when a
   tactic closes a goal with a lambda term like `exact fun x hx => hx`) directly from the
   kernel proof term.
3. Groups adjacent low-level steps (e.g., `intro x` followed by `intro hx : x ∈ A`) into a
   single mathematical step (`Let x ∈ A.`) with expandable low-level detail (`groupedChildren`).
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- Sanitize inaccessible / hygienic binder names (`x✝`, `_✝`) in a `LocalContext` so
pretty-printed English prose never leaks daggers (`✝`). -/
def sanitizeLCtx (lctx : LocalContext) : MetaM LocalContext := do
  let mut out := lctx
  let mut used : Std.HashSet String := lctx.decls.toList.filterMap id |>.foldl (init := {}) fun acc d =>
    if !d.isImplementationDetail && !d.userName.hasMacroScopes then
      let r := toString d.userName; if !r.isEmpty && r != "_" && !r.startsWith "_" then acc.insert r else acc
    else acc
  let varPool := #["x", "y", "z", "a", "b", "c", "p", "q", "r", "u", "v", "w"]
  let mut vIdx := 0; let mut pIdx := 0
  for d in lctx.decls.toList.filterMap id do
    if d.isImplementationDetail then continue
    let raw := toString d.userName.eraseMacroScopes
    if d.userName.hasMacroScopes || raw.isEmpty || raw == "_" || raw.startsWith "_" then
      let isP ← try isProp d.type catch _ => pure false
      let mut cand := ""
      repeat
        if isP then pIdx := pIdx + 1; cand := s!"h{pIdx}"
        else cand := if vIdx < varPool.size then varPool[vIdx]! else s!"v{vIdx - varPool.size + 1}"; vIdx := vIdx + 1
        if !used.contains cand then break
      used := used.insert cand
      out := out.setUserName d.fvarId (Name.mkSimple cand)
  return out

/-- Pretty-print an `Expr` cleanly without universe, implicit, or hygienic `✝` noise. -/
def ppExprPlan (e : Expr) : MetaM String := do
  let lctxClean ← sanitizeLCtx (← getLCtx)
  withLCtx lctxClean (← getLocalInstances) do
    withOptions (fun o => o.setBool `pp.universes false |>.setBool `pp.explicit false) do
      let e ← instantiateMVars e
      let e ← Meta.transform e (pre := fun sub => do
        if sub.isApp && sub.getAppFn.isLambda then return .visit sub.headBeta
        if sub.isAppOfArity ``List.Mem 3 then
          try return .done (← mkAppM ``Membership.mem #[sub.appArg!, sub.appFn!.appArg!])
          catch _ => return .continue
        return .continue)
      return (← ppExpr e).pretty

/-- Sanitize inaccessible / anonymous binder names (e.g. `_✝`, `a✝`) into clean mathematical names. -/
def cleanBinderName (n : Name) (isPropTy : Bool) (idx : Nat := 0) : String :=
  let raw := toString n.eraseMacroScopes
  if raw.isEmpty || raw == "_" || raw.startsWith "_" || n.hasMacroScopes then
    if isPropTy then s!"h{idx + 1}" else if idx == 0 then "x" else s!"x{idx + 1}"
  else
    raw

/-- Check whether a constant name is an auto-generated Lean equation or matcher lemma
(e.g., `MyNat.add.eq_1`, `MyNat.add.eq_2`, `MyNat.add.eq_def`). -/
def isEqLemmaName (c : Name) : Bool :=
  match c with
  | .str _ tail =>
    tail == "eq_def" || tail == "eq_unfold" ||
    (tail.startsWith "eq_" && tail.length > 3 && (tail.drop 3).toString.all Char.isDigit) ||
    (tail.startsWith "_eq_" && tail.length > 4 && (tail.drop 4).toString.all Char.isDigit) ||
    (tail.startsWith "match_" && tail.length > 6 && (tail.drop 6).toString.all Char.isDigit)
  | _ => false

/-- If `c` is an auto-generated equation lemma `P.eq_2`, return its parent definition `P`. -/
def eqLemmaParent? (c : Name) : Option Name :=
  if isEqLemmaName c then
    match c with
    | .str parent _ => some parent
    | _ => none
  else none

/-- Check whether `c` is a core logic helper rather than a mathematical theorem to cite. -/
def isCoreLogicHelper (c : Name) : Bool :=
  let s := toString c
  isEqLemmaName c ||
  s.startsWith "And." || s.startsWith "Or." || s.startsWith "Eq." ||
  s.startsWith "Iff." || s.startsWith "False." || s.startsWith "True." ||
  s.startsWith "Exists." || s.startsWith "Not." || s == "rfl" || s == "id" ||
  c.isInternal || s == "of_eq_true" || s == "eq_self" || s == "propext" || s == "decide_eq_true_eq" ||
  s == "congr" || s == "congrArg" || s == "congrFun" || s == "congrFun'" || s.startsWith "_simp" ||
  s == "eq_true" || s == "eq_false" || s == "trivial" || s == "Decidable.byContradiction" || s == "Classical.byContradiction" || s.startsWith "Int.Linear." || s.startsWith "Nat.Linear." || s.startsWith "Omega."

/-- Infer the domain concept definition (via `Distill.Core.Registry`) most relevant to a
target/claim expression and its cited proof terms. -/
private partial def headConceptConsts (e : Expr) : Array Name := Id.run do
  let e := e.consumeMData
  let mut out : Array Name := #[]
  if let some c := e.getAppFn.constName? then out := out.push c
  if e.isAppOfArity ``Membership.mem 5 then
    if let some c := e.appFn!.appArg!.consumeMData.getAppFn.constName? then out := out.push c
  if e.isAppOfArity ``Not 1 then
    out := out ++ headConceptConsts e.appArg!
  return out

def inferConceptDeclPlan? (env : Environment) (targetOrClaim : Expr) (usedConsts : Array Name)
    (citedTypes : Array Expr := #[]) : Option (Name × String) := Id.run do
  let mut allConsts : Array Name := headConceptConsts targetOrClaim
  for ty in citedTypes do
    allConsts := allConsts ++ headConceptConsts ty
  allConsts := allConsts ++ usedConsts
  for c in usedConsts do
    if let some parent := eqLemmaParent? c then
      allConsts := allConsts.push parent
  for c in allConsts do
    if let some e := findByDecl? env c then
      let isTypeCtor := match env.find? c with
        | some ci =>
          let rec endsInSort : Expr → Bool
            | .sort _ => true
            | .forallE _ _ b _ => endsInSort b
            | _ => false
          endsInSort ci.type
        | none => false
      if e.kind == .definition && !isTypeCtor then
        return some (c, e.phrase)
  -- Reverse-lookup any notation/typeclass head registered via `@[distill_unfold]`
  if let .const head _ := targetOrClaim.getAppFn then
    if let some r := findDeclByUnfoldHead? env head then return some r
  for c in allConsts do
    if let some r := findDeclByUnfoldHead? env c then return some r
  return none

/-- Declarations present in `lctxAfter` that were not present in `lctxBefore`. -/
def newlyIntroducedDeclsPlan (lctxBefore lctxAfter : LocalContext) : Array LocalDecl := Id.run do
  let mut beforeIds : Std.HashSet FVarId := {}
  for d in lctxBefore.decls.toList.filterMap id do
    beforeIds := beforeIds.insert d.fvarId
  let mut added : Array LocalDecl := #[]
  for d in lctxAfter.decls.toList.filterMap id do
    if !d.isImplementationDetail && !beforeIds.contains d.fvarId then
      added := added.push d
  return added

/-- Semantic mathematical action planned from goal transitions and proof terms. -/
inductive PlannedAction where
  | englishRaw (raw : String)
  | gap
  | introduce (varNames : Array String) (propStrs : Array String) (ordered : Array (Bool × String) := #[])
  | derive (claimStrs : Array String) (citedProps : Array String) (citedThms : Array (Name × String)) (concept? : Option (Name × String)) (witnesses : Array String := #[])
  | splitGoal (subgoalStrs : Array String) (extDecl? : Option (Name × String)) (isCaseSplit : Bool) (isIff : Bool := false) (isExists : Bool := false)
  | selectBranch (side : String) (newTargetStr : String)
  | unfoldOrReduce (beforeTarget : String) (afterTarget : String) (concept? : Option (Name × String))
  | conclude (targetStr : String) (citedProps : Array String) (citedThms : Array (Name × String)) (concept? : Option (Name × String)) (isRefl : Bool) (isAssumption : Bool := false) (isProjection : Bool := false)
  | induction (varName : String)
  | rewrite (ruleName : String) (afterTarget : String)
  | branchContainer (label : String)
  | opaqueStep (raw : String) (beforeTarget : String) (afterTarget : String)

/-- A planned mathematical step, ready for rendering into UI `RichText`, canonical English,
and verified Lean source, with optional grouped low-level steps for expandable detail. -/
structure PlannedStep where
  idx : Nat
  action : PlannedAction
  sourceMode : StepSourceMode
  spans : Array RpcSpan
  rawSource : String
  primaryStep? : Option ExtractedStep := none
  implicitDetails : Array ImplicitDetail := #[]
  children : Array PlannedStep := #[]
  groupedChildren : Array PlannedStep := #[]
  admittedDeps : Array Nat := #[]

/-- Extract cited propositions, theorem reference, and concept definition from a proof term `val`
relative to `lctxBefore`. -/
private def analyzeProofTerm (env : Environment) (declName : Name) (lctxBefore : LocalContext)
    (targetOrClaim : Expr) (val : Expr) (extraConsts : Array Name := #[]) :
    MetaM (Array String × Array (Name × String) × Option (Name × String)) := do
  let val ← instantiateMVars val
  let fvSet := (Lean.collectFVars {} val).fvarSet
  let mut citedProps : Array String := #[]
  let mut citedTypes : Array Expr := #[]
  for ld in lctxBefore.decls.toList.filterMap id do
    if !ld.isImplementationDetail && fvSet.contains ld.fvarId then
      if ← isProp ld.type then
        let pStr ← ppExprPlan ld.type
        if !citedProps.contains pStr then
          citedProps := citedProps.push pStr
          citedTypes := citedTypes.push ld.type
  let mut citedThms : Array (Name × String) := #[]
  let allConsts := val.getUsedConstants ++ extraConsts
  for c in allConsts do
    if citedThms.size < 3 && c != declName && !isCoreLogicHelper c && !isAllowedAxiom c && c != ``sorryAx && !citedThms.any (·.1 == c) then
      match env.find? c with
      | some (.thmInfo _) | some (.axiomInfo _) =>
        citedThms := citedThms.push (c, (findByDecl? env c).map (·.phrase) |>.getD (toString c))
      | _ => pure ()
  let isExFalso := allConsts.any fun c => c == ``False.elim || c == ``False.rec || c == ``absurd
  let vFn := val.consumeMData.getAppFn
  let isHypApp := vFn.isFVar || ((vFn.isConstOf ``Iff.mp || vFn.isConstOf ``Iff.mpr) && val.consumeMData.getAppArgs.any (·.consumeMData.getAppFn.isFVar))
  let isTargetIntro := vFn.isConstOf ``Or.inl || vFn.isConstOf ``Or.inr || vFn.isConstOf ``And.intro || vFn.isConstOf ``Exists.intro
  let concept? := if citedThms.isEmpty && !isExFalso && !isHypApp then inferConceptDeclPlan? env targetOrClaim (if isTargetIntro then #[] else allConsts) (if isTargetIntro then #[] else citedTypes) else none
  return (citedProps, citedThms, concept?)

/-- Check whether an expression is a reflexivity proof (`Eq.refl` / `rfl`). -/
private def isReflProof (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``Eq.refl || fn.isConstOf ``rfl

/-- Check whether an expression is a direct local hypothesis assumption (`hx`). -/
private def isAssumptionProof (e : Expr) : Bool :=
  e.consumeMData.isFVar

/-- Check whether an expression is a conjunction projection (`h.left`, `h.right`, `And.left`, `And.right`). -/
private def isProjectionProof (e : Expr) : Bool :=
  let e := e.consumeMData
  let fn := e.getAppFn
  fn.isConstOf ``And.left || fn.isConstOf ``And.right ||
  match e with
  | .proj ``And _ _ => true
  | _ => false

/-- Check whether `val` is a lambda proof term (`fun ... => ...`) that introduces variables/hyps
for a goal (used for both pure term-mode proofs and `exact fun x hx => ...`). -/
partial def planExprProof (env : Environment) (declName : Name) (span : RpcSpan)
    (goalType : Expr) (proofTerm : Expr) (startIdx : Nat := 0) : MetaM (Array PlannedStep) := do
  let proofTerm ← instantiateMVars proofTerm
  let goalType ← instantiateMVars goalType
  let rawTermStr ← ppExprPlan proofTerm
  if proofTerm.hasSorry || proofTerm.getUsedConstants.contains ``sorryAx then
    return #[{ idx := startIdx, action := .gap, sourceMode := .lean, spans := #[span], rawSource := rawTermStr }]
  -- Peel leading lambdas (`fun x hx => body`) into clean `introduce` + body steps
  if proofTerm.isLambda then
    return ← lambdaTelescope proofTerm fun fvars body => do
      let mut varIdx := 0
      let mut propIdx := 0
      let mut cleanFVars : Array Expr := #[]
      let mut lctxClean ← getLCtx
      for fv in fvars do
        let ld ← fv.fvarId!.getDecl
        let isP ← isProp ld.type
        if ld.type.isSort then
          cleanFVars := cleanFVars.push fv
        else
          let nm := cleanBinderName ld.userName isP (if isP then propIdx else varIdx)
          if isP then propIdx := propIdx + 1 else varIdx := varIdx + 1
          lctxClean := lctxClean.setUserName ld.fvarId (Name.mkSimple nm)
          cleanFVars := cleanFVars.push fv
      withLCtx lctxClean (← getLocalInstances) do
        let mut varNames : Array String := #[]
        let mut propStrs : Array String := #[]
        let mut introNames : Array String := #[]
        for fv in cleanFVars do
          let ld ← fv.fvarId!.getDecl
          if ld.type.isSort then continue
          introNames := introNames.push (toString ld.userName.eraseMacroScopes)
          if ← isProp ld.type then
            propStrs := propStrs.push (← ppExprPlan ld.type)
          else
            varNames := varNames.push (toString ld.userName.eraseMacroScopes)
        let introTactic := "intro " ++ String.intercalate " " introNames.toList
        let introStep : PlannedStep := { idx := startIdx, action := .introduce varNames propStrs, sourceMode := .lean, spans := #[span], rawSource := introTactic }
        -- Compute expected body goal type from `goalType` (preserving `x ∈ B ∩ A` instead of unfolded `And`)
        let mut expectedBodyTy := goalType
        for fv in cleanFVars do
          let tyWhnf ← whnf expectedBodyTy
          if tyWhnf.isForall then
            expectedBodyTy := tyWhnf.bindingBody!.instantiate1 fv
          else
            expectedBodyTy ← inferType body
            break
        let restSteps ← planExprProof env declName span expectedBodyTy body (startIdx + 1)
        if varNames.isEmpty && propStrs.isEmpty then
          return restSteps
        else
          return #[introStep] ++ restSteps
  -- Peel `let h : P := v; body` (term-mode `have`)
  if let .letE n t v b _ := proofTerm then
    let isP ← isProp t
    let lctxBefore ← getLCtx
    let claimStr ← ppExprPlan t
    let (citedProps, citedThm?, concept?) ← analyzeProofTerm env declName lctxBefore t v
    let nm := cleanBinderName n isP 0
    return ← withLetDecl (Name.mkSimple nm) t v fun fv => do
      let body' := b.instantiate1 fv
      let bodyTy ← inferType body'
      let rest ← planExprProof env declName span bodyTy body' (startIdx + 1)
      if isP then
        let valStr ← ppExprPlan v
        let step : PlannedStep := { idx := startIdx, action := .derive #[claimStr] citedProps citedThm? concept?, sourceMode := .lean, spans := #[span], rawSource := s!"have {nm} : {claimStr} := {valStr}" }
        return #[step] ++ rest
      else
        return rest
  let ptClean := proofTerm.consumeMData
  if ptClean.isAppOfArity ``Iff.intro 4 then
    let a := ptClean.getAppArgs; let fwdTy := Expr.forallE `_ a[0]! a[1]! .default; let bwdTy := Expr.forallE `_ a[1]! a[0]! .default
    let b1 : PlannedStep := { idx := 0, action := .branchContainer (← ppExprPlan fwdTy), sourceMode := .lean, spans := #[span], rawSource := "", children := ← planExprProof env declName span fwdTy a[2]! (startIdx + 1) }
    let b2 : PlannedStep := { idx := 1, action := .branchContainer (← ppExprPlan bwdTy), sourceMode := .lean, spans := #[span], rawSource := "", children := ← planExprProof env declName span bwdTy a[3]! (startIdx + 2) }
    return #[{ idx := startIdx, action := .splitGoal #[← ppExprPlan fwdTy, ← ppExprPlan bwdTy] none false true, sourceMode := .lean, spans := #[span], rawSource := "constructor", children := #[b1, b2] }]
  let lctx ← getLCtx; let targetStr ← ppExprPlan goalType
  let (citedProps, citedThms, concept?) ← analyzeProofTerm env declName lctx goalType proofTerm
  return #[{ idx := startIdx, action := .conclude targetStr citedProps citedThms concept? (isReflProof proofTerm) (isAssumptionProof proofTerm) (isProjectionProof proofTerm), sourceMode := .lean, spans := #[span], rawSource := rawTermStr }]

/-- Plan a single `ExtractedStep` purely from its goal transition, local context delta,
and proof term assignment (zero tactic-text `startsWith` branching). -/
partial def planStep (declName : Name) (step : ExtractedStep) : IO (Array PlannedStep) := do
  let raw := step.rawSource.trimAscii.toString
  let mkStep (action : PlannedAction) (children : Array PlannedStep := #[])
      (sourceMode : StepSourceMode := .lean) (rawSource : String := raw)
      (implicitDetails : Array ImplicitDetail := step.implicitDetails) : PlannedStep := {
    idx := step.idx, action, sourceMode, spans := #[step.span], rawSource,
    primaryStep? := some step, implicitDetails, children,
    admittedDeps := step.admittedDeps
  }
  let ciBefore : ContextInfo := { step.ctx with mctx := step.mctxBefore }
  let ciAfter : ContextInfo := { step.ctx with mctx := step.mctxAfter }
  let env := step.ctx.env
  let goalBeforeDecl? := step.goalsBefore.head?.bind fun g => step.mctxBefore.findDecl? g
  let goalAfterDecl? := step.goalsAfter.head?.bind fun g => step.mctxAfter.findDecl? g
  let lctxBefore := goalBeforeDecl?.map (·.lctx) |>.getD {}
  let lctxAfter := goalAfterDecl?.map (·.lctx) |>.getD lctxBefore
  -- 1. English-authored step: detect definitional `suffices` semantically via `isDefEq`
  if step.stxKind == ``Lean.Parser.Tactic.induction then
    let words := raw.splitOn " " |>.filter (fun w => !w.isEmpty)
    let varName := words[1]?.getD "n"
    let plannedChildren ← step.children.foldlM (init := #[]) fun acc c => do
      return acc ++ (← planStep declName c)
    return #[mkStep (.induction varName) (children := plannedChildren)]
  if (step.stxKind == ``Lean.Parser.Tactic.cases || step.stxKind == ``Lean.Parser.Tactic.match) && !step.children.isEmpty then
    let plannedChildren ← step.children.foldlM (init := #[]) fun acc c => do
      return acc ++ (← planStep declName c)
    return #[mkStep (.splitGoal #[] none true) (children := plannedChildren)]
  if step.stxKind == ``Lean.Parser.Tactic.rwSeq then
    let afterTarget ← match step.goalsAfter.head? with
      | some gA => match step.mctxAfter.findDecl? gA with
        | some mdA => try step.ctx.runMetaM mdA.lctx (ppExprPlan mdA.type) catch _ => pure ""
        | none => pure ""
      | none => pure ""
    let inner := match raw.splitOn "[" with
      | _ :: rest :: _ => ((rest.splitOn "]").headD "").trimAscii.toString
      | _ => raw
    let cleanRule := (if inner.startsWith "←" then (inner.drop 1).toString else if inner.startsWith "<-" then (inner.drop 2).toString else inner).trimAscii.toString
    let isLocalHyp := lctxBefore.decls.toList.filterMap id |>.any fun ld => !ld.isImplementationDetail && toString ld.userName.eraseMacroScopes == cleanRule
    if cleanRule == "ih" then return #[mkStep (.rewrite "the inductive hypothesis" afterTarget)]
    if isLocalHyp || (cleanRule.splitOn ",").length > 1 || (cleanRule.splitOn " ").length > 1 then
      return #[mkStep (.unfoldOrReduce "" afterTarget none)]
    let ruleName := (findByDecl? env cleanRule.toName).map (·.phrase) |>.getD (if cleanRule.isEmpty then "the equality" else cleanRule)
    return #[mkStep (.rewrite ruleName afterTarget)]
  if step.sourceMode == .english then
    return #[mkStep (.englishRaw raw) (sourceMode := .english)]
  -- 2. Branch container (`·`, `case`)
  if !step.children.isEmpty && isBranchContainerKind step.stxKind then
    let plannedChildren ← step.children.foldlM (init := #[]) fun acc c => do
      return acc ++ (← planStep declName c)
    let label ← match goalBeforeDecl? with
      | some md =>
        try ciBefore.runMetaM lctxBefore (ppExprPlan md.type)
        catch _ => pure ""
      | none => pure ""
    return #[mkStep (.branchContainer label) (children := plannedChildren)]
  -- 3. Sorry / Gap
  if step.hasSorry then
    return #[mkStep (.gap)]
  let closedMainGoal := step.goalsAfter.length < step.goalsBefore.length
  let splitMainGoal := step.goalsAfter.length > step.goalsBefore.length
  -- 4. Goal closed by this step
  if closedMainGoal || step.goalsAfter.isEmpty then
    -- If the proof term is a lambda (`exact fun x hx => ...`), decompose it semantically!
    if let some val := step.assignedExpr? then
      let valClean := val.consumeMData
      if valClean.isLambda then
        if let some md := goalBeforeDecl? then
          let decomposed ←
            try ciBefore.runMetaM lctxBefore (planExprProof env declName step.span md.type valClean step.idx)
            catch _ => pure #[]
          if !decomposed.isEmpty then
            -- Preserve `primaryStep?` on the final step so Lean source conversion works cleanly
            let lastIdx := decomposed.size - 1
            return decomposed.mapIdx fun i ps =>
              if i == lastIdx then { ps with primaryStep? := some step, rawSource := if decomposed.size == 1 then raw else ps.rawSource }
              else ps
    let (targetStr, citedProps, citedThms, concept?, isRefl, isAssump, isProj) ← ciAfter.runMetaM lctxBefore do
      let mdType ← instantiateMVars (goalBeforeDecl?.map (·.type) |>.getD (mkSort Level.zero))
      let tStr ← if goalBeforeDecl?.isSome then ppExprPlan mdType else pure ""
      match step.assignedExpr? with
      | some val =>
        let (cProps, cThms, conc?) ← analyzeProofTerm env declName lctxBefore mdType val step.usedConstants
        let assump := isAssumptionProof val || (cProps == #[tStr] && cThms.isEmpty && conc?.isNone)
        return (tStr, cProps, cThms, if assump then none else conc?, isReflProof val, assump, isProjectionProof val)
      | none => return (tStr, #[], #[], inferConceptDeclPlan? env mdType step.usedConstants, false, false, false)
    return #[mkStep (.conclude targetStr citedProps citedThms concept? isRefl isAssump isProj)]
  -- 5. Goal split into multiple subgoals (`Set.ext`, `And.intro`, `Iff.intro`, `cases h` on `Or`)
  if splitMainGoal then
    let isCaseSplit := raw.startsWith "rcases " || raw.startsWith "cases " || raw.startsWith "by_cases " || raw.startsWith "match " || step.usedConstants.any fun c =>
      c == ``Or.rec || c == ``Or.casesOn || c == ``Or.elim || c == ``dite || c == ``Classical.em || (toString c).endsWith ".casesOn"
    let (isIff, isExists) ← match goalBeforeDecl? with
      | some md => try ciBefore.runMetaM lctxBefore (do let w ← whnf md.type; pure (w.isAppOfArity ``Iff 2, w.isAppOfArity ``Exists 2)) catch _ => pure (false, false)
      | none => pure (false, false)
    let extDecl? : Option (Name × String) := Id.run do
      let extSet := getDistillExtLemmas env
      for c in step.usedConstants do
        if extSet.contains c then
          return some (c, (findByDecl? env c).map (·.phrase) |>.getD "extensionality")
      return none
    let subgoalStrs ← ciAfter.runMetaM lctxAfter do
      let mut arr : Array String := #[]
      for g in step.goalsAfter do
        if let some md := step.mctxAfter.findDecl? g then
          let s ← withLCtx md.lctx md.localInstances do
            if isCaseSplit then
              let ps ← (newlyIntroducedDeclsPlan lctxBefore md.lctx).filterMapM fun d => do if ← isProp d.type then return some (← ppExprPlan d.type) else return none
              if !ps.isEmpty then return String.intercalate ", " ps.toList
            ppExprPlan md.type
          arr := arr.push s
      return arr
    return #[mkStep (.splitGoal subgoalStrs extDecl? isCaseSplit isIff isExists)]
  -- 6. Single-goal transition (`goalsAfter.length == goalsBefore.length`)
  let introduced := newlyIntroducedDeclsPlan lctxBefore lctxAfter
  let targetUnchanged ←
    match goalBeforeDecl?, goalAfterDecl? with
    | some mdB, some mdA =>
      try ciAfter.runMetaM lctxAfter (isDefEq mdB.type mdA.type)
      catch _ => pure false
    | _, _ => pure false
  -- 6a. New declarations added to local context
  if !introduced.isEmpty then
    -- Distinguish `intro` (goal target shrank from ∀/→/⊆, or assignedExpr starts with `.lam`)
    -- from forward derivation / destructuring (`have`, `cases hx` on `And`, where target stays unchanged).
    let isCasesOrRec := step.stxKind == ``Lean.Parser.Tactic.cases || raw.startsWith "cases " || raw.startsWith "rcases " ||
      step.usedConstants.any (fun c => (toString c).endsWith ".casesOn" || (toString c).endsWith ".rec")
    let goalIsForall ← match goalBeforeDecl? with
      | some md => try ciBefore.runMetaM lctxBefore (do pure (← whnf md.type).isForall) catch _ => pure false
      | none => pure false
    let isDeriveTac := raw.startsWith "have " || raw.startsWith "obtain " || raw.startsWith "let "
    let isIntroLike := !isCasesOrRec && !isDeriveTac && (goalIsForall || step.usedConstants.contains ``funext || (step.assignedExpr?.map (·.consumeMData.isLambda) |>.getD false))
    if isIntroLike then
      let (varNames, propStrs, ordered) ← ciAfter.runMetaM lctxAfter do
        let mut lctxClean := lctxAfter
        let mut vIdx := 0; let mut pIdx := 0
        for d in introduced do
          let isP ← isProp d.type
          let nm := cleanBinderName d.userName isP (if isP then pIdx else vIdx)
          if isP then pIdx := pIdx + 1 else vIdx := vIdx + 1
          lctxClean := lctxClean.setUserName d.fvarId (Name.mkSimple nm)
        withLCtx lctxClean (← getLocalInstances) do
          let mut vNames : Array String := #[]; let mut pStrs : Array String := #[]; let mut ord : Array (Bool × String) := #[]
          for d in introduced do
            let ld := lctxClean.get! d.fvarId
            if ← isProp ld.type then
              let ps ← ppExprPlan ld.type
              pStrs := pStrs.push ps; ord := ord.push (true, ps)
            else
              let vn := toString ld.userName.eraseMacroScopes
              vNames := vNames.push vn; ord := ord.push (false, vn)
          return (vNames, pStrs, ord)
      let autoDetails : Array ImplicitDetail ←
        if step.implicitDetails.isEmpty then
          match goalBeforeDecl? with
          | some mdB =>
            match mdB.type.getAppFn.constName? with
            | some head =>
              let reg? :=
                (findByDecl? env head).map (fun e => (e.declName, e.phrase))
                <|> findDeclByUnfoldHead? env head
              match reg? with
              | some (declNm, phrase) =>
                try
                  let summary ← ciBefore.runMetaM lctxBefore do
                    let w ← whnf mdB.type
                    if w.isForall && !w.isArrow then
                      let vName := Name.mkSimple (varNames[0]?.getD (toString w.bindingName!.eraseMacroScopes))
                      withLocalDeclD vName w.bindingDomain! fun fv => do
                        let bodyW ← whnf (w.bindingBody!.instantiate1 fv)
                        if bodyW.isArrow then
                          pure s!"By the definition of {phrase}, it suffices to show that if {← ppExprPlan bodyW.bindingDomain!}, {← ppExprPlan bodyW.bindingBody!}."
                        else
                          pure s!"By the definition of {phrase}, it suffices to show that {← ppExprPlan w}."
                    else
                      pure s!"By the definition of {phrase}, it suffices to show that {← ppExprPlan w}."
                  pure #[{ kind := "unfold", summary, leanTactic := s!"dsimp [{declNm}]" }]
                catch _ => pure #[]
              | none => pure #[]
            | none => pure #[]
          | none => pure #[]
        else pure step.implicitDetails
      return #[mkStep (.introduce varNames propStrs ordered) (implicitDetails := autoDetails)]
    else
      -- Forward derivation (`have`) or hypothesis destructuring (`obtain ⟨x, hx⟩`, `rcases`, `cases hx` on `And`)
      let prevNames : Std.HashSet Name := lctxBefore.decls.toList.filterMap id |>.foldl (init := {}) fun acc d =>
        if !d.isImplementationDetail then acc.insert d.userName.eraseMacroScopes else acc
      let (claimStrs, witnesses, citedProps, citedThms, concept?) ← ciAfter.runMetaM lctxAfter do
        let mut claims : Array String := #[]; let mut wits : Array String := #[]; let mut primaryType : Expr := mkSort Level.zero
        for d in introduced do
          if ← isProp d.type then
            if prevNames.contains d.userName.eraseMacroScopes then continue
            claims := claims.push (← ppExprPlan d.type); primaryType := d.type
          else if !d.type.isSort then wits := wits.push (cleanBinderName d.userName false wits.size)
        match introduced.back?.bind (·.value?) <|> step.assignedExpr? with
        | some val => let (cProps, cThms, conc?) ← analyzeProofTerm env declName lctxBefore primaryType val step.usedConstants; return (claims, wits, cProps, cThms, conc?)
        | none => return (claims, wits, #[], #[], inferConceptDeclPlan? env primaryType step.usedConstants)
      let plannedChildren ← step.children.foldlM (init := #[]) fun acc c => return acc ++ (← planStep declName c)
      if claimStrs.isEmpty && witnesses.isEmpty then return plannedChildren
      return #[mkStep (.derive claimStrs citedProps citedThms concept? witnesses) (children := plannedChildren)]
  -- 6b. No new declarations: check `Or.inl`/`Or.inr` branch selection, definitional unfold, or opaque step
  let beforeStr ← match goalBeforeDecl? with
    | some md => try ciBefore.runMetaM lctxBefore (ppExprPlan md.type) catch _ => pure ""
    | none => pure ""
  let afterStr ← match goalAfterDecl? with
    | some md => try ciAfter.runMetaM lctxAfter (ppExprPlan md.type) catch _ => pure ""
    | none => pure ""
  if let some val := step.assignedExpr? then
    let fn := val.consumeMData.getAppFn
    if fn.isConstOf ``Or.inl then
      return #[mkStep (.selectBranch "left" afterStr)]
    if fn.isConstOf ``Or.inr then
      return #[mkStep (.selectBranch "right" afterStr)]
  if targetUnchanged then
    let conc? := goalBeforeDecl?.bind fun md => inferConceptDeclPlan? env md.type step.usedConstants
    return #[mkStep (.unfoldOrReduce beforeStr afterStr conc?)]
  return #[mkStep (.opaqueStep raw beforeStr afterStr)]

/-- Group adjacent low-level Lean steps into higher-level mathematical steps with expandable
detail (e.g., `intro x` followed by `intro hx` where `hx : x ∈ A` merges into `Let x ∈ A.`
with the two original steps preserved in `groupedChildren`). -/
partial def groupPlannedSteps (steps : Array PlannedStep) : Array PlannedStep := Id.run do
  let mut out : Array PlannedStep := #[]
  let mut i := 0
  while h : i < steps.size do
    let cur := steps[i]
    let cur := { cur with children := groupPlannedSteps cur.children }
    if h2 : i + 1 < steps.size then
      let nxt := steps[i + 1]
      match cur.action, nxt.action with
      | .introduce vs1 #[] _, .introduce #[] ps2 _ =>
        if cur.sourceMode == .lean && nxt.sourceMode == .lean then
          let merged : PlannedStep := {
            idx := out.size
            action := .introduce vs1 ps2
            sourceMode := .lean
            spans := cur.spans ++ nxt.spans
            rawSource := s!"{cur.rawSource}\n{nxt.rawSource}"
            primaryStep? := cur.primaryStep?
            implicitDetails := cur.implicitDetails ++ nxt.implicitDetails
            groupedChildren := #[cur, nxt]
            admittedDeps := (cur.admittedDeps ++ nxt.admittedDeps).foldl (init := #[]) (fun a n => if a.contains n then a else a.push n) |>.qsort (· < ·)
          }
          out := out.push merged
          i := i + 2
          continue
      | _, _ => pure ()
    out := out.push { cur with idx := out.size }
    i := i + 1
  return out

/-- Plan all steps of an `ExtractedDecl`, handling both tactic-mode and pure term-mode proofs. -/
def planDecl (d : ExtractedDecl) : IO (Array PlannedStep) := do
  if !d.steps.isEmpty then
    let mut rawPlanned : Array PlannedStep := #[]
    for s in d.steps do
      rawPlanned := rawPlanned ++ (← planStep d.declName s)
    return groupPlannedSteps rawPlanned
  else if let some val := d.proofTerm? then
    let planned ←
      try
        d.ctx.runMetaM {} do
          -- Peel only explicit/dependent leading binders (matching `renderLeanHeader`) before planning the proof body
          let rec countExplicitBinders : Expr → Nat
            | .forallE n _ b _ =>
              let c := n.eraseMacroScopes; if b.hasLooseBVar 0 || (!c.isAnonymous && !n.hasMacroScopes) then 1 + countExplicitBinders b else 0
            | _ => 0
          let maxBinders := countExplicitBinders d.declType
          forallBoundedTelescope d.declType (some maxBinders) fun declFVars bodyType => do
            let applied := mkAppN val declFVars
            let reduced ← whnfHeadPred applied (fun _ => pure false)
            -- Only peel lambdas corresponding to the theorem's own conclusion (e.g. `A ⊆ B`)
            let proofBody :=
              let rec peel (e : Expr) (n : Nat) : Expr :=
                match n, e with
                | 0, _ => e
                | n + 1, .lam _ _ b _ => peel b n
                | _, _ => e
              let inner := peel val declFVars.size
              inner.instantiateRev declFVars
            if proofBody.hasLooseBVars then
              planExprProof d.ctx.env d.declName d.span bodyType reduced 0
            else
              planExprProof d.ctx.env d.declName d.span bodyType proofBody 0
      catch _ => pure #[]
    return groupPlannedSteps planned
  else
    return #[]

end Distill.Informalize
