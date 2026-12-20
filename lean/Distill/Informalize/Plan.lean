import Lean
import Distill.Core.Registry
import Distill.Core.Document
import Distill.Informalize.Extract

/-!
# Distill.Informalize.Plan

Typed informalizer-only step IR (`PlannedAction` / `PlannedStep`) for the supported core set
(`intro`, `exact`, `apply`, `have`, `ext`, term-mode equivalents, gaps, and opaque fallback),
derived strictly from elaborated proof terms (`Expr`) and `InfoTree` goal/context deltas.
-/

namespace Distill.Informalize

open Lean Meta Elab Distill.Core

/-- Sanitize hygienic/anonymous binder names in a `LocalContext` before pretty-printing. -/
def sanitizeLCtx (lctx : LocalContext) : MetaM LocalContext := do
  let mut out := lctx
  let mut used : Std.HashSet String := lctx.decls.toList.filterMap id |>.foldl (init := {}) fun acc d =>
    if !d.isImplementationDetail && !d.userName.hasMacroScopes then
      let r := toString d.userName
      if !r.isEmpty && r != "_" && !r.startsWith "_" then acc.insert r else acc
    else acc
  let vars := #["x", "y", "z", "a", "b", "c", "p", "q", "r", "u", "v", "w"]
  let mut vIdx := 0; let mut pIdx := 0
  for d in lctx.decls.toList.filterMap id do
    if d.isImplementationDetail then continue
    let raw := toString d.userName.eraseMacroScopes
    if d.userName.hasMacroScopes || raw.isEmpty || raw == "_" || raw.startsWith "_" then
      let isP ← try isProp d.type catch _ => pure false
      let mut cand := ""
      repeat
        if isP then pIdx := pIdx + 1; cand := s!"h{pIdx}"
        else cand := if vIdx < vars.size then vars[vIdx]! else s!"v{vIdx - vars.size + 1}"; vIdx := vIdx + 1
        if !used.contains cand then break
      used := used.insert cand
      out := out.setUserName d.fvarId (Name.mkSimple cand)
  return out

/-- Pretty-print an `Expr` without universe, explicit-arg, or hygienic `✝` noise. -/
def ppExprPlan (e : Expr) : MetaM String := do
  withLCtx (← sanitizeLCtx (← getLCtx)) (← getLocalInstances) do
    withOptions (fun o => o.setBool `pp.universes false |>.setBool `pp.explicit false) do
      let e ← Meta.transform (← instantiateMVars e) (pre := fun sub => do
        if sub.isApp && sub.getAppFn.isLambda then return .visit sub.headBeta
        if sub.isAppOfArity ``List.Mem 3 then
          try return .done (← mkAppM ``Membership.mem #[sub.appArg!, sub.appFn!.appArg!])
          catch _ => return .continue
        return .continue)
      return (← ppExpr e).pretty

def cleanBinderName (n : Name) (isPropTy : Bool) (idx : Nat := 0) : String :=
  let raw := toString n.eraseMacroScopes
  if raw.isEmpty || raw == "_" || raw.startsWith "_" || n.hasMacroScopes then
    if isPropTy then s!"h{idx + 1}" else if idx == 0 then "x" else s!"x{idx + 1}"
  else raw

private def endsInSort (propOnly : Bool) : Expr → Bool
  | .sort .zero => true
  | .sort _ => !propOnly
  | .forallE _ _ b _ => endsInSort propOnly b
  | _ => false

private def isPropStructProj (env : Environment) (c : Name) : Bool :=
  match env.getProjectionFnInfo? c |>.bind fun pi => env.find? pi.ctorName with
  | some (.ctorInfo ci) => match env.find? ci.induct with | some (.inductInfo ii) => endsInSort true ii.type | _ => false
  | _ => false

private def isCitableConst (env : Environment) (declName c : Name) : Bool :=
  if c == declName || c == ``sorryAx then false
  else if (findByDecl? env c).isSome then true
  else !(c.isInternal || c.isInternalDetail || c.isImplementationDetail || Lean.isReservedName env c ||
    Lean.Meta.isMatcherCore env c || Lean.Meta.isInstanceCore env c || Lean.isAuxRecursor env c ||
    Lean.isNoConfusion env c || Lean.isRecCore env c || isPropStructProj env c)

inductive CitedThmDisplay where
  | named (phrase : String) | stmtMath (mathStr : String) | genericLib
  deriving Inhabited, Repr, BEq

structure CitedThm where
  declName : Name
  display : CitedThmDisplay
  deriving Inhabited, Repr, BEq

private def stdMathConsts : Array Name := #[
  ``Eq, ``Ne, ``And, ``Or, ``Not, ``Iff, ``Exists, ``True, ``False, ``Nat, ``Int,
  ``Membership.mem, ``HasSubset.Subset, ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv,
  ``HMod.hMod, ``HPow.hPow, ``Neg.neg, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Union.union,
  ``Inter.inter, ``SDiff.sdiff, ``EmptyCollection.emptyCollection, ``OfNat.ofNat, ``Insert.insert, ``Singleton.singleton
]

/-- Structural `Expr` check: true if `e` mentions an unregistered qualified/snake_case constant or binder. -/
private partial def exprHasRawLeanConst (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData with
  | .const c _ =>
    if stdMathConsts.contains c || (findByDecl? env c).isSome || !(getNotationsForDecl env c).isEmpty || Lean.Meta.isInstanceCore env c then false
    else match c with | .str .anonymous s => s.contains '_' | _ => true
  | .app f a => exprHasRawLeanConst env f || exprHasRawLeanConst env a
  | .lam _ d b _ => exprHasRawLeanConst env d || exprHasRawLeanConst env b
  | .forallE n d b _ => (!n.isAnonymous && !n.hasMacroScopes && (toString n).contains '_') || exprHasRawLeanConst env d || exprHasRawLeanConst env b
  | .letE _ t v b _ => exprHasRawLeanConst env t || exprHasRawLeanConst env v || exprHasRawLeanConst env b
  | .proj _ _ s => exprHasRawLeanConst env s
  | _ => false

private partial def formatThmStmtForCitation (ty : Expr) (idx : Nat := 0) : MetaM (Option String) := do
  if let .forallE n d b bi := ty then
    let isTypeSort := match d with | .sort (.succ _) => true | _ => false
    if bi.isImplicit || bi.isInstImplicit || isTypeSort then
      return ← withLocalDeclD (Name.mkSimple (cleanBinderName n false idx)) d fun fv =>
        formatThmStmtForCitation (b.instantiate1 fv) (idx + 1)
  if exprHasRawLeanConst (← getEnv) ty then return none
  let s ← ppExprPlan ty
  return if !s.isEmpty && s.length <= 60 && !s.contains '\n' then some s else none

private partial def headConceptConsts (e : Expr) : Array Name :=
  let e := e.consumeMData
  let out := (e.getAppFn.constName?.map (#[·]) |>.getD #[]) ++
    (if e.isAppOfArity ``Membership.mem 5 then e.appFn!.appArg!.consumeMData.getAppFn.constName?.map (#[·]) |>.getD #[] else #[])
  if e.isAppOfArity ``Not 1 then out ++ headConceptConsts e.appArg! else out

private def inferConceptDeclPlan? (env : Environment) (targetOrClaim : Expr) (usedConsts : Array Name)
    (citedTypes : Array Expr := #[]) : Option (Name × String) := Id.run do
  let allConsts := headConceptConsts targetOrClaim ++ citedTypes.foldl (init := #[]) (fun a ty => a ++ headConceptConsts ty) ++ usedConsts
  for c in allConsts do
    if let some e := findByDecl? env c then
      let isTypeCtor := match env.find? c with | some ci => endsInSort false ci.type | none => false
      if e.kind == .definition && !isTypeCtor then return some (c, e.phrase)
  if let .const head _ := targetOrClaim.getAppFn then
    if let some r := findDeclByUnfoldHead? env head then return some r
  for c in allConsts do
    if let some r := findDeclByUnfoldHead? env c then return some r
  return none

def newlyIntroducedDeclsPlan (lctxBefore lctxAfter : LocalContext) : Array LocalDecl := Id.run do
  let beforeIds := lctxBefore.decls.toList.filterMap id |>.foldl (init := ({} : Std.HashSet FVarId)) fun s d => s.insert d.fvarId
  let mut added : Array LocalDecl := #[]
  for d in lctxAfter.decls.toList.filterMap id do
    if !d.isImplementationDetail && !beforeIds.contains d.fvarId then added := added.push d
  return added

def isMemOfFVar (e : Expr) (fv : FVarId) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Membership.mem 5 && e.appArg!.consumeMData == .fvar fv

private def isSubsetExpr (e : Expr) : Bool :=
  e.consumeMData.getAppFn.isConstOf ``HasSubset.Subset

private def unsupportedConsts : Array Name := #[
  ``Or.elim, ``Or.rec, ``Or.casesOn, ``Empty.elim, ``Empty.rec,
  ``Exists.intro, ``Exists.elim, ``Exists.rec, ``Iff.intro, ``dite, ``ite,
  ``Decidable.byCases, ``Classical.byCases, ``Decidable.byContradiction, ``Classical.byContradiction,
  ``Decidable.decide, ``of_decide_eq_true, ``Eq.rec, ``Eq.ndrec, ``Eq.mp, ``Eq.mpr,
  ``congrArg, ``congrFun, ``of_eq_true, ``eq_true
]

private partial def isUnsupportedTerm (e : Expr) : Bool :=
  match e.consumeMData with
  | .const c _ =>
    let s := toString c
    unsupportedConsts.contains c || s.endsWith ".rec" || s.endsWith ".recOn" ||
    s.endsWith ".casesOn" || s.endsWith ".brecOn" || (s.splitOn ".match_").length > 1
  | .app f a => isUnsupportedTerm f || isUnsupportedTerm a
  | .lam _ _ b _ => isUnsupportedTerm b
  | .letE _ _ v b _ => isUnsupportedTerm v || isUnsupportedTerm b
  | .proj _ _ s => isUnsupportedTerm s
  | _ => false

private def isReflProof (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn; fn.isConstOf ``Eq.refl || fn.isConstOf ``rfl

private def isProjectionProof (e : Expr) : Bool :=
  let e := e.consumeMData; let fn := e.getAppFn
  fn.isConstOf ``And.left || fn.isConstOf ``And.right || match e with | .proj ``And _ _ => true | _ => false

private partial def isPureLambdaToMVar (e : Expr) : Bool :=
  match e.consumeMData.headBeta with
  | .lam _ _ b _ => isPureLambdaToMVar b
  | .mvar _ => true
  | .app f _ =>
    let fn := f.consumeMData.getAppFn.consumeMData
    fn.isMVar || (fn.isLambda && isPureLambdaToMVar fn)
  | _ => false

private def isExtLambdaToMVar (env : Environment) (e : Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFn.consumeMData.constName? with
  | some c => (getDistillExtLemmas env).contains c && e.getAppArgs.any (fun a => a.consumeMData.isLambda && isPureLambdaToMVar a)
  | none => false

private def extractHaveProof? (e : Expr) : Option Expr :=
  match e.consumeMData with
  | .app (.lam _ _ body _) v => if isPureLambdaToMVar body then some v else none
  | .letE _ _ v body _ => if isPureLambdaToMVar body then some v else none
  | _ => none

/-- Typed introduction item paired via `Expr` (`isMemOfFVar`). -/
inductive IntroItem where
  | var (fvarId : FVarId) (name : String)
  | varMem (varName : String) (memProp : String)
  | prop (propExpr : Expr) (propStr : String)
  deriving Inhabited

/-- Semantic action for the supported core set (`intro`, `exact`, `apply`, `have`, `ext`, gaps, opaque). -/
inductive PlannedAction where
  | englishRaw (raw : String)
  | gap
  | introduce (items : Array IntroItem)
  | derive (claimStrs : Array String) (citedProps : Array String) (citedThms : Array CitedThm) (concept? : Option (Name × String))
  | splitGoal (subgoalStrs : Array String) (extDecl? : Option (Name × String)) (citedThms : Array CitedThm := #[]) (allSubgoalsSubset : Bool := false)
  | reduce (afterTarget : String) (citedThms : Array CitedThm := #[]) (concept? : Option (Name × String) := none)
  | conclude (targetStr : String) (citedProps : Array String) (citedThms : Array CitedThm) (concept? : Option (Name × String))
      (isAssumption : Bool := false) (isProjection : Bool := false)
  | branchContainer (label : String)
  | opaqueStep (isTerm : Bool) (beforeTarget : String) (afterTargets : Array String)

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

private def buildIntroItems (decls : Array LocalDecl) : MetaM (Array IntroItem × Array String) := do
  let mut tuples : Array (FVarId × String × Bool × Expr) := #[]
  let mut varNames : Array String := #[]
  for d in decls do
    if d.type.isSort then continue
    let isP ← isProp d.type
    let nm := toString d.userName.eraseMacroScopes
    if !isP then varNames := varNames.push nm
    tuples := tuples.push (d.fvarId, nm, isP, d.type)
  let mut items : Array IntroItem := #[]; let mut i := 0
  while h : i < tuples.size do
    let (fv, nm, isP, ty) := tuples[i]
    if !isP then
      if h2 : i + 1 < tuples.size then
        let (_, _, nextIsP, nextTy) := tuples[i + 1]
        if nextIsP && isMemOfFVar nextTy fv then
          items := items.push (.varMem nm (← ppExprPlan nextTy)); i := i + 2; continue
      items := items.push (.var fv nm); i := i + 1
    else
      items := items.push (.prop ty (← ppExprPlan ty)); i := i + 1
  return (items, varNames)

private def cleanLocalDecls (lctx : LocalContext) (decls : Array LocalDecl) : MetaM LocalContext := do
  let mut out := lctx; let mut vIdx := 0; let mut pIdx := 0
  for d in decls do
    if d.type.isSort then continue
    let isP ← isProp d.type
    let nm := cleanBinderName d.userName isP (if isP then pIdx else vIdx)
    if isP then pIdx := pIdx + 1 else vIdx := vIdx + 1
    out := out.setUserName d.fvarId (Name.mkSimple nm)
  return out

private def analyzeProofTerm (env : Environment) (declName : Name) (lctxBefore : LocalContext)
    (targetOrClaim : Expr) (val : Expr) (extraConsts : Array Name := #[]) :
    MetaM (Array String × Array Expr × Array CitedThm × Option (Name × String)) := do
  let val0 ← instantiateMVars val
  let val := match val0.consumeMData with | .app (.lam _ _ _ _) arg => arg.consumeMData | _ => val0
  let fvSet := (Lean.collectFVars {} val).fvarSet
  let mut citedProps : Array String := #[]; let mut citedTypes : Array Expr := #[]
  for ld in lctxBefore.decls.toList.filterMap id do
    if !ld.isImplementationDetail && fvSet.contains ld.fvarId && (← isProp ld.type) then
      let pStr ← ppExprPlan ld.type
      if !citedProps.contains pStr then citedProps := citedProps.push pStr; citedTypes := citedTypes.push ld.type
  let mut citedThms : Array CitedThm := #[]
  let allConsts := val.getUsedConstants ++ extraConsts
  for c in allConsts do
    if citedThms.size < 3 && isCitableConst env declName c && !citedThms.any (·.declName == c) then
      let ci? := match env.find? c with
        | some ci@(.thmInfo _) | some ci@(.axiomInfo _) => some ci
        | some ci@(.defnInfo _) => if env.isProjectionFn c && !isPropStructProj env c then some ci else none
        | _ => none
      if let some ci := ci? then
        let isPropRes ← match ci with
          | .thmInfo _ | .axiomInfo _ => pure true
          | _ => try forallTelescope ci.type fun _ b => isProp b catch _ => pure false
        if isPropRes then
          let disp ← match findByDecl? env c with
            | some e => pure (.named e.phrase)
            | none => pure ((← formatThmStmtForCitation ci.type).map .stmtMath |>.getD .genericLib)
          citedThms := citedThms.push { declName := c, display := disp }
  let vClean := val.consumeMData; let vFn := vClean.getAppFn
  let isExFalso := allConsts.any fun c => c == ``False.elim || c == ``False.rec || c == ``absurd
  let isHypApp := vFn.isFVar || ((vFn.isConstOf ``Iff.mp || vFn.isConstOf ``Iff.mpr) && vClean.getAppArgs.any (·.consumeMData.getAppFn.isFVar))
  let targetMatchesCited ← citedTypes.anyM fun ty => if ty == targetOrClaim then pure true else try isDefEq ty targetOrClaim catch _ => pure false
  let isTargetIntro := vFn.isConstOf ``Or.inl || vFn.isConstOf ``Or.inr || vFn.isConstOf ``And.intro
  let concept? :=
    if citedThms.isEmpty && !isHypApp && !targetMatchesCited then
      if isProjectionProof vClean || isExFalso then citedTypes.findSome? fun ty => inferConceptDeclPlan? env ty #[] #[]
      else inferConceptDeclPlan? env targetOrClaim (if isTargetIntro then #[] else allConsts) (if isTargetIntro then #[] else citedTypes)
    else none
  return (citedProps, citedTypes, citedThms, concept?)

private def mergeNatDeps (a b : Array Nat) : Array Nat :=
  (a ++ b).foldl (init := #[]) (fun acc n => if acc.contains n then acc else acc.push n) |>.qsort (· < ·)

private def collectAdmittedDepsFor (admittedFVars : Std.HashMap FVarId (Array Nat)) (e : Expr) : Array Nat :=
  (Lean.collectFVars {} e).fvarIds.foldl (init := #[]) fun acc fv =>
    match admittedFVars[fv]? with | some ds => mergeNatDeps acc ds | none => acc

/-- Plan a term-mode proof (`fun`, `let`, `sorry`, leaf terms); unsupported terms fall back to `.opaqueStep`. -/
private partial def planExprProof (env : Environment) (declName : Name) (span : RpcSpan)
    (goalType proofTerm : Expr) (startIdx : Nat := 0)
    (admittedFVars : Std.HashMap FVarId (Array Nat) := {}) : MetaM (Array PlannedStep) := do
  let proofTerm ← instantiateMVars proofTerm; let goalType ← instantiateMVars goalType
  let rawTermStr ← ppExprPlan proofTerm
  if proofTerm.isLambda then
    return ← lambdaTelescope proofTerm fun fvars body => do
      let decls ← fvars.mapM (·.fvarId!.getDecl)
      let lctxClean ← cleanLocalDecls (← getLCtx) decls
      withLCtx lctxClean (← getLocalInstances) do
        let cleanDecls := decls.map fun d => lctxClean.get! d.fvarId
        let (items, _) ← buildIntroItems cleanDecls
        let introNames := cleanDecls.filterMap fun d => if d.type.isSort then none else some (toString d.userName.eraseMacroScopes)
        let introStep : PlannedStep := { idx := startIdx, action := .introduce items, sourceMode := .lean, spans := #[span], rawSource := "intro " ++ String.intercalate " " introNames.toList }
        let mut expectedBodyTy := goalType
        for fv in fvars do
          let tyWhnf ← whnf expectedBodyTy
          if tyWhnf.isForall then expectedBodyTy := tyWhnf.bindingBody!.instantiate1 fv
          else expectedBodyTy ← inferType body; break
        let rest ← planExprProof env declName span expectedBodyTy body (startIdx + 1) admittedFVars
        return if items.isEmpty then rest else #[introStep] ++ rest
  if let .letE n t v b _ := proofTerm then
    if !(← isProp t) then return ← planExprProof env declName span goalType (b.instantiate1 v) startIdx admittedFVars
    let lctxBefore ← getLCtx; let claimStr ← ppExprPlan t; let nm := cleanBinderName n true 0; let vRaw ← ppExprPlan v
    let vHasSorry := v.hasSorry || v.getUsedConstants.contains ``sorryAx
    let vDeps := collectAdmittedDepsFor admittedFVars v
    let vStep : PlannedStep ←
      if vHasSorry then
        pure { idx := startIdx, action := .derive #[claimStr] #[] #[] none, sourceMode := .lean, spans := #[span], rawSource := s!"have {nm} : {claimStr} := {vRaw}",
               children := #[{ idx := 0, action := .gap, sourceMode := .lean, spans := #[span], rawSource := "sorry" }] }
      else if isUnsupportedTerm v || isReflProof v then
        pure { idx := startIdx, action := .derive #[claimStr] #[] #[] none, sourceMode := .lean, spans := #[span], rawSource := s!"have {nm} : {claimStr} := {vRaw}",
               children := #[{ idx := 0, action := .opaqueStep true claimStr #[], sourceMode := .lean, spans := #[span], rawSource := vRaw }], admittedDeps := vDeps }
      else
        let (cProps, _, cThms, conc?) ← analyzeProofTerm env declName lctxBefore t v
        pure { idx := startIdx, action := .derive #[claimStr] cProps cThms conc?, sourceMode := .lean, spans := #[span], rawSource := s!"have {nm} : {claimStr} := {vRaw}", admittedDeps := vDeps }
    return ← withLetDecl (Name.mkSimple nm) t v fun fv => do
      let admitted' := if vHasSorry then admittedFVars.insert fv.fvarId! #[startIdx + 1] else if !vDeps.isEmpty then admittedFVars.insert fv.fvarId! vDeps else admittedFVars
      return #[vStep] ++ (← planExprProof env declName span goalType (b.instantiate1 fv) (startIdx + 1) admitted')
  if proofTerm.hasSorry || proofTerm.getUsedConstants.contains ``sorryAx then
    return #[{ idx := startIdx, action := .gap, sourceMode := .lean, spans := #[span], rawSource := rawTermStr }]
  let leafDeps := collectAdmittedDepsFor admittedFVars proofTerm; let targetStr ← ppExprPlan goalType
  if isUnsupportedTerm proofTerm || isReflProof proofTerm then
    return #[{ idx := startIdx, action := .opaqueStep true targetStr #[], sourceMode := .lean, spans := #[span], rawSource := rawTermStr, admittedDeps := leafDeps }]
  let (cProps, _, cThms, conc?) ← analyzeProofTerm env declName (← getLCtx) goalType proofTerm
  return #[{ idx := startIdx, action := .conclude targetStr cProps cThms conc? proofTerm.consumeMData.isFVar (isProjectionProof proofTerm), sourceMode := .lean, spans := #[span], rawSource := rawTermStr, admittedDeps := leafDeps }]

private def ppGoalOpt (ci : ContextInfo) (lctx : LocalContext) (md? : Option MetavarDecl) : IO String :=
  match md? with | some md => try ci.runMetaM lctx (ppExprPlan md.type) catch _ => pure "" | none => pure ""

private partial def planStep (declName : Name) (step : ExtractedStep) : IO (Array PlannedStep) := do
  let raw := step.rawSource.trimAscii.toString
  let mkStep (action : PlannedAction) (children : Array PlannedStep := #[])
      (sourceMode : StepSourceMode := .lean) (implicitDetails : Array ImplicitDetail := step.implicitDetails) : PlannedStep :=
    { idx := step.idx, action, sourceMode, spans := #[step.span], rawSource := raw, primaryStep? := some step, implicitDetails, children, admittedDeps := step.admittedDeps }
  let ciBefore : ContextInfo := { step.ctx with mctx := step.mctxBefore }
  let ciAfter : ContextInfo := { step.ctx with mctx := step.mctxAfter }
  let env := step.ctx.env
  let goalBefore? := step.goalsBefore.head?.bind fun g => step.mctxBefore.findDecl? g
  let goalAfter? := step.goalsAfter.head?.bind fun g => step.mctxAfter.findDecl? g
  let lctxBefore := goalBefore?.map (·.lctx) |>.getD {}
  let lctxAfter := goalAfter?.map (·.lctx) |>.getD lctxBefore
  if step.sourceMode == .english then
    return #[mkStep (if step.hasSorry && (raw == "Proof omitted." || raw == "proof omitted.") then .gap else .englishRaw raw) (sourceMode := .english)]
  if !step.children.isEmpty && isBranchContainerKind step.stxKind then
    let kids ← step.children.foldlM (init := #[]) fun acc c => return acc ++ (← planStep declName c)
    return #[mkStep (.branchContainer (← ppGoalOpt ciBefore lctxBefore goalBefore?)) (children := kids)]
  if step.hasSorry && step.children.isEmpty then return #[mkStep .gap]
  let mkOpaque := do
    let beforeStr ← ppGoalOpt ciBefore lctxBefore goalBefore?
    let afterStrs ← if step.goalsAfter.length < step.goalsBefore.length || step.goalsAfter.isEmpty then pure #[]
      else do
        let mut arr : Array String := #[]
        for g in step.goalsAfter.take (max 1 (step.goalsAfter.length - (step.goalsBefore.length - 1))) do
          if let some md := step.mctxAfter.findDecl? g then
            let s ← try ciAfter.runMetaM md.lctx (ppExprPlan md.type) catch _ => pure ""
            if !s.isEmpty then arr := arr.push s
        pure arr
    return #[mkStep (.opaqueStep false beforeStr afterStrs)]
  -- Goal closed (`exact` / term proof)
  if step.goalsAfter.length < step.goalsBefore.length || step.goalsAfter.isEmpty then
    if step.hasNestedTactic || !step.hasTermInfo then return ← mkOpaque
    let some val := step.assignedExpr? | return ← mkOpaque
    let valClean := val.consumeMData
    if isUnsupportedTerm valClean || isReflProof valClean then return ← mkOpaque
    if valClean.isLambda then
      if let some md := goalBefore? then
        let dec ← try ciBefore.runMetaM lctxBefore (planExprProof env declName step.span md.type valClean step.idx) catch _ => pure #[]
        if !dec.isEmpty then
          return dec.mapIdx fun i ps => if i == dec.size - 1 then { ps with primaryStep? := some step, rawSource := if dec.size == 1 then raw else ps.rawSource } else ps
    let (targetStr, cProps, cThms, conc?, isAssump, isProj) ← ciAfter.runMetaM lctxBefore do
      let mdType ← instantiateMVars (goalBefore?.map (·.type) |>.getD (mkSort Level.zero))
      let tStr ← if goalBefore?.isSome then ppExprPlan mdType else pure ""
      let (cProps, cTypes, cThms, conc?) ← analyzeProofTerm env declName lctxBefore mdType val step.usedConstants
      let singleMatch ← if cTypes.size == 1 then (try isDefEq cTypes[0]! mdType catch _ => pure false) else pure false
      let assump := val.consumeMData.isFVar || (singleMatch && cThms.isEmpty && conc?.isNone)
      return (tStr, cProps, cThms, if assump then none else conc?, assump, isProjectionProof val)
    return #[mkStep (.conclude targetStr cProps cThms conc? isAssump isProj)]
  -- Goal split (`ext` / `apply`)
  if step.goalsAfter.length > step.goalsBefore.length then
    let extDecl? := (step.usedConstants.find? (getDistillExtLemmas env).contains).map fun c =>
      (c, (findByDecl? env c).map (·.phrase) |>.getD "extensionality")
    if extDecl?.isNone then
      if step.hasNestedTactic || !step.hasTermInfo then return ← mkOpaque
      let some val := step.assignedExpr? | return ← mkOpaque
      if isUnsupportedTerm val then return ← mkOpaque
    let (bad, allSub, subgoalStrs) ← ciAfter.runMetaM lctxAfter do
      let mut bad := false; let mut allSub := !step.goalsAfter.isEmpty; let mut arr : Array String := #[]
      for g in step.goalsAfter do
        if let some md := step.mctxAfter.findDecl? g then
          let (isBad, isSub, sStr) ← withLCtx md.lctx md.localInstances do
            let ty ← instantiateMVars md.type
            if !(← try isProp ty catch _ => pure false) || ty.hasMVar then return (true, false, "")
            let added := newlyIntroducedDeclsPlan lctxBefore md.lctx
            if !added.isEmpty && extDecl?.isSome then
              if added.size == 2 && added[1]!.type.isAppOfArity ``Membership.mem 5 && ty.isAppOfArity ``Membership.mem 5 then
                if let some sub ← (try some <$> mkAppM ``HasSubset.Subset #[added[1]!.type.appFn!.appArg!, ty.appFn!.appArg!] catch _ => pure none) then
                  return (false, isSubsetExpr sub, ← ppExprPlan sub)
              let closedTy ← mkForallFVars (added.map fun d => mkFVar d.fvarId) ty
              return (false, isSubsetExpr closedTy, ← ppExprPlan closedTy)
            return (false, isSubsetExpr ty, ← ppExprPlan ty)
          if isBad then bad := true else do
            if !isSub then allSub := false
            arr := arr.push sStr
      return (bad, allSub, arr)
    if bad then return ← mkOpaque
    let citedThms ← match extDecl?, step.assignedExpr?, goalBefore? with
      | none, some val, some md => try ciBefore.runMetaM lctxBefore (do pure (← analyzeProofTerm env declName lctxBefore md.type val step.usedConstants).2.2.1) catch _ => pure #[]
      | _, _, _ => pure #[]
    return #[mkStep (.splitGoal subgoalStrs extDecl? citedThms allSub)]
  -- Single-goal transition (`intro` / `have` / `apply`)
  let introduced := newlyIntroducedDeclsPlan lctxBefore lctxAfter
  if !introduced.isEmpty then
    let isPureIntro := match step.assignedExpr? with
      | some val => !isUnsupportedTerm val && (isPureLambdaToMVar val || isExtLambdaToMVar env val)
      | none => false
    if isPureIntro then
      let (items, firstVar?) ← ciAfter.runMetaM lctxAfter do
        let lctxClean ← cleanLocalDecls lctxAfter introduced
        withLCtx lctxClean (← getLocalInstances) do
          let (its, vs) ← buildIntroItems (introduced.map fun d => lctxClean.get! d.fvarId)
          return (its, vs[0]?)
      let autoDetails ← if !step.implicitDetails.isEmpty then pure step.implicitDetails else
        match goalBefore?.bind fun mdB => mdB.type.getAppFn.constName?.bind fun h =>
          ((findByDecl? env h).map (fun e => (e.declName, e.phrase)) <|> findDeclByUnfoldHead? env h).map (mdB, ·) with
        | some (mdB, declNm, phrase) =>
          try
            let summary ← ciBefore.runMetaM lctxBefore do
              let w ← whnf mdB.type
              if w.isForall && !w.isArrow then
                let vName := Name.mkSimple (firstVar?.getD (toString w.bindingName!.eraseMacroScopes))
                withLocalDeclD vName w.bindingDomain! fun fv => do
                  let bw ← whnf (w.bindingBody!.instantiate1 fv)
                  if bw.isArrow then pure s!"By the definition of {phrase}, it suffices to show that if {← ppExprPlan bw.bindingDomain!}, {← ppExprPlan bw.bindingBody!}."
                  else pure s!"By the definition of {phrase}, it suffices to show that {← ppExprPlan w}."
              else pure s!"By the definition of {phrase}, it suffices to show that {← ppExprPlan w}."
            pure #[{ kind := "unfold", summary, leanTactic := s!"dsimp [{declNm}]" }]
          catch _ => pure #[]
        | none => pure #[]
      return #[mkStep (.introduce items) (implicitDetails := autoDetails)]
    let haveVal? := introduced.back?.bind (·.value?) <|> (step.assignedExpr?.bind extractHaveProof?)
    if haveVal?.isNone && step.children.isEmpty then return ← mkOpaque
    if step.children.isEmpty then
      if let some val := haveVal? then
        if step.hasNestedTactic || isUnsupportedTerm val.consumeMData || isReflProof val.consumeMData then return ← mkOpaque
    let (claimStrs, cProps, cThms, conc?) ← ciAfter.runMetaM lctxAfter do
      let mut claims : Array String := #[]; let mut primaryType : Expr := mkSort Level.zero
      for d in introduced do
        if ← isProp d.type then claims := claims.push (← ppExprPlan d.type); primaryType := d.type
      match haveVal? with
      | some val => let (cp, _, ct, co) ← analyzeProofTerm env declName lctxBefore primaryType val step.usedConstants; return (claims, cp, ct, co)
      | none => return (claims, #[], #[], inferConceptDeclPlan? env primaryType step.usedConstants)
    let kids ← step.children.foldlM (init := #[]) fun acc c => return acc ++ (← planStep declName c)
    if claimStrs.isEmpty then return kids
    return #[mkStep (.derive claimStrs cProps cThms conc?) (children := kids)]
  let some val := step.assignedExpr? | return ← mkOpaque
  if !step.hasTermInfo || step.hasNestedTactic || isUnsupportedTerm val.consumeMData || !val.consumeMData.isApp then return ← mkOpaque
  let afterStr ← ppGoalOpt ciAfter lctxAfter goalAfter?
  let (cThms, conc?) ← match goalBefore? with
    | some md => try ciBefore.runMetaM lctxBefore (do let (_, _, ct, co) ← analyzeProofTerm env declName lctxBefore md.type val step.usedConstants; pure (ct, co)) catch _ => pure (#[], none)
    | none => pure (#[], none)
  return #[mkStep (.reduce afterStr cThms conc?)]

private partial def groupPlannedSteps (steps : Array PlannedStep) : Array PlannedStep := Id.run do
  let mut out : Array PlannedStep := #[]; let mut i := 0
  while h : i < steps.size do
    let cur := { steps[i] with children := groupPlannedSteps steps[i].children }
    if h2 : i + 1 < steps.size then
      let nxt := steps[i + 1]
      match cur.action, nxt.action with
      | .introduce #[.var fv nm], .introduce #[.prop pExpr pStr] =>
        if cur.sourceMode == .lean && nxt.sourceMode == .lean && isMemOfFVar pExpr fv then
          out := out.push {
            idx := out.size, action := .introduce #[.varMem nm pStr], sourceMode := .lean,
            spans := cur.spans ++ nxt.spans, rawSource := s!"{cur.rawSource}\n{nxt.rawSource}",
            primaryStep? := cur.primaryStep?, implicitDetails := cur.implicitDetails ++ nxt.implicitDetails,
            groupedChildren := #[cur, nxt], admittedDeps := mergeNatDeps cur.admittedDeps nxt.admittedDeps
          }
          i := i + 2; continue
      | _, _ => pure ()
    out := out.push { cur with idx := out.size }; i := i + 1
  return out

partial def countExplicitBindersM (e : Expr) (seenProp : Bool := false) : MetaM Nat := do
  match e with
  | .forallE n d b _ =>
    let c := n.eraseMacroScopes
    if b.hasLooseBVar 0 || (!c.isAnonymous && !n.hasMacroScopes) then
      let isP ← try isProp d catch _ => pure false
      if !isP && seenProp then return 0
      withLocalDeclD (if c.isAnonymous then `x else c) d fun fv =>
        return 1 + (← countExplicitBindersM (b.instantiate1 fv) (seenProp || isP))
    else return 0
  | _ => return 0

private partial def annotateAdmittedSteps (steps : Array PlannedStep) (admMap : Std.HashMap FVarId (Array Nat)) :
    Array PlannedStep × Std.HashMap FVarId (Array Nat) := Id.run do
  let mut curMap := admMap; let mut out : Array PlannedStep := #[]; let mut i := 0
  for ps in steps do
    let mut deps := ps.admittedDeps
    let (kids, kidMap) := annotateAdmittedSteps ps.children curMap
    curMap := kidMap
    if let some st := ps.primaryStep? then
      if let some assigned := st.assignedExpr? then
        deps := mergeNatDeps deps (collectAdmittedDepsFor curMap assigned)
      for k in kids do deps := mergeNatDeps deps k.admittedDeps
      let isAdm := st.hasSorry || match ps.action with | .gap => true | _ => false
      let stepDeps := if isAdm then mergeNatDeps deps #[i + 1] else deps
      if !stepDeps.isEmpty then
        let lctxB := (st.goalsBefore.head?.bind fun g => st.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
        let lctxA := (st.goalsAfter.head?.bind fun g => st.mctxAfter.findDecl? g).map (·.lctx) |>.getD lctxB
        for nd in newlyIntroducedDeclsPlan lctxB lctxA do curMap := curMap.insert nd.fvarId stepDeps
    out := out.push { ps with children := kids, admittedDeps := deps }; i := i + 1
  return (out, curMap)

/-- Plan all steps of an `ExtractedDecl` (tactic-mode or term-mode). -/
def planDecl (d : ExtractedDecl) : IO (Array PlannedStep) := do
  if !d.steps.isEmpty then
    let mut rawPlanned : Array PlannedStep := #[]
    let mut pendingExtIntros : Array (String × Option PlannedStep) := #[]
    for s in d.steps do
      for ps in (← planStep d.declName s) do
        match ps.action with
        | .splitGoal subgoalStrs (some _) _ _ =>
          pendingExtIntros := #[]
          let lctxB := (s.goalsBefore.head?.bind fun g => s.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
          let ciAfter : ContextInfo := { s.ctx with mctx := s.mctxAfter }
          for i in [:s.goalsAfter.length] do
            let lbl := subgoalStrs[i]?.getD ""
            if let some md := s.mctxAfter.findDecl? s.goalsAfter[i]! then
              let added := newlyIntroducedDeclsPlan lctxB md.lctx
              if !added.isEmpty then
                let (items, vs) ← try ciAfter.runMetaM md.lctx (buildIntroItems added) catch _ => pure (#[], #[])
                pendingExtIntros := pendingExtIntros.push (lbl, some { idx := 0, action := .introduce items, sourceMode := .lean, spans := ps.spans, rawSource := s!"intro {String.intercalate " " vs.toList}" })
              else pendingExtIntros := pendingExtIntros.push (lbl, none)
          rawPlanned := rawPlanned.push ps
        | .branchContainer _ =>
          if let some (lbl, introOpt) := pendingExtIntros[0]? then
            pendingExtIntros := pendingExtIntros.extract 1 pendingExtIntros.size
            let newKids := match introOpt with | some st => #[st] ++ ps.children | none => ps.children
            rawPlanned := rawPlanned.push { ps with action := if !lbl.isEmpty then .branchContainer lbl else ps.action, children := newKids }
          else rawPlanned := rawPlanned.push ps
        | _ => pendingExtIntros := #[]; rawPlanned := rawPlanned.push ps
    return (annotateAdmittedSteps (groupPlannedSteps rawPlanned) {}).1
  else if let some val := d.proofTerm? then
    let planned ← try
      d.ctx.runMetaM {} do
        forallBoundedTelescope d.declType (some (← countExplicitBindersM d.declType)) fun fvars bodyTy => do
          let reduced ← whnfHeadPred (mkAppN val fvars) (fun _ => pure false)
          let rec peel (e : Expr) : Nat → Expr | 0 => e | n + 1 => match e with | .lam _ _ b _ => peel b n | _ => e
          let body := (peel val fvars.size).instantiateRev fvars
          planExprProof d.ctx.env d.declName d.span bodyTy (if body.hasLooseBVars then reduced else body) 0
    catch _ => pure #[]
    return groupPlannedSteps planned
  else return #[]

end Distill.Informalize
