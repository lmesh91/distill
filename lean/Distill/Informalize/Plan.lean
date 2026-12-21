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

/-- Sanitize hygienic/anonymous binder names in a `LocalContext` before pretty-printing so
generated English never leaks `✝` or internal `_` names. -/
def sanitizeLCtx (lctx : LocalContext) : MetaM LocalContext := do
  let mut out := lctx
  let declList := lctx.decls.toList.filterMap id
  let mut used : Std.HashSet String := declList.foldl (init := {}) fun acc d =>
    if !d.isImplementationDetail && !d.userName.hasMacroScopes then
      let r := toString d.userName
      if !r.isEmpty && r != "_" && !r.startsWith "_" then acc.insert r else acc
    else acc
  let vars := #["x", "y", "z", "a", "b", "c", "p", "q", "r", "u", "v", "w"]
  let mut vIdx := 0
  let mut pIdx := 0
  for d in declList do
    if d.isImplementationDetail then continue
    let raw := toString d.userName.eraseMacroScopes
    if d.userName.hasMacroScopes || raw.isEmpty || raw == "_" || raw.startsWith "_" then
      let isP ← try isProp d.type catch _ => pure false
      let mut cand := ""
      repeat
        if isP then
          pIdx := pIdx + 1
          cand := s!"h{pIdx}"
        else
          cand := if vIdx < vars.size then vars[vIdx]! else s!"v{vIdx - vars.size + 1}"
          vIdx := vIdx + 1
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

/-- Normalize a binder `Name` into a clean display name, inventing `h1`/`x` for anonymous or
hygienic names. -/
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
  | some (.ctorInfo ci) =>
    match env.find? ci.induct with
    | some (.inductInfo ii) => endsInSort true ii.type
    | _ => false
  | _ => false

private def isCitableConst (env : Environment) (declName c : Name) : Bool :=
  if c == declName || c == ``sorryAx then false
  else if (findByDecl? env c).isSome then true
  else
    !(c.isInternal || c.isInternalDetail || c.isImplementationDetail ||
      Lean.isReservedName env c || Lean.Meta.isMatcherCore env c ||
      Lean.Meta.isInstanceCore env c || Lean.isAuxRecursor env c ||
      Lean.isNoConfusion env c || Lean.isRecCore env c || isPropStructProj env c)

/-- How a cited theorem or axiom should be rendered in English prose. -/
inductive CitedThmDisplay where
  | named (phrase : String)
  | rawName (name : String)
  | stmtMath (mathStr : String)
  | genericLib
  deriving Inhabited, Repr, BEq

/-- A theorem or axiom cited by a proof step, paired with its display representation. -/
structure CitedThm where
  declName : Name
  display : CitedThmDisplay
  deriving Inhabited, Repr, BEq

private def stdMathConsts : Array Name := #[
  ``Eq, ``Ne, ``And, ``Or, ``Not, ``Iff, ``Exists, ``True, ``False, ``Nat, ``Int,
  ``Membership.mem, ``HasSubset.Subset, ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv,
  ``HMod.hMod, ``HPow.hPow, ``Neg.neg, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Union.union,
  ``Inter.inter, ``SDiff.sdiff, ``EmptyCollection.emptyCollection, ``OfNat.ofNat,
  ``Insert.insert, ``Singleton.singleton
]

/-- Structural `Expr` check: true if `e` mentions an unregistered qualified/snake_case constant
or binder that would look like raw Lean syntax if printed inline as math. -/
private partial def exprHasRawLeanConst (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData with
  | .const c _ =>
    let isKnown :=
      stdMathConsts.contains c || (findByDecl? env c).isSome ||
      !(getNotationsForDecl env c).isEmpty || Lean.Meta.isInstanceCore env c
    if isKnown then false
    else
      match c with
      | .str .anonymous s => s.contains '_'
      | _ => true
  | .app f a => exprHasRawLeanConst env f || exprHasRawLeanConst env a
  | .lam _ d b _ => exprHasRawLeanConst env d || exprHasRawLeanConst env b
  | .forallE n d b _ =>
    let badBinder := !n.isAnonymous && !n.hasMacroScopes && (toString n).contains '_'
    badBinder || exprHasRawLeanConst env d || exprHasRawLeanConst env b
  | .letE _ t v b _ =>
    exprHasRawLeanConst env t || exprHasRawLeanConst env v || exprHasRawLeanConst env b
  | .proj _ _ s => exprHasRawLeanConst env s
  | _ => false

private partial def peelImplicitBinders
    (ty : Expr) (k : Expr → MetaM α) (idx : Nat := 0) : MetaM α := do
  if let .forallE n d b bi := ty then
    let isTypeSort :=
      match d with
      | .sort (.succ _) => true
      | _ => false
    if bi.isImplicit || bi.isInstImplicit || isTypeSort then
      return ← withLocalDeclD (Name.mkSimple (cleanBinderName n false idx)) d fun fv =>
        peelImplicitBinders (b.instantiate1 fv) k (idx + 1)
  k ty

private def classifyUnnamedCitation (c : Name) (ty : Expr) : MetaM CitedThmDisplay :=
  peelImplicitBinders ty fun body => do
    let env ← getEnv
    if exprHasRawLeanConst env body then return .genericLib
    match body.consumeMData with
    | .forallE _ dom b _ =>
      if !b.hasLooseBVar 0 && (← try isProp dom catch _ => pure false) then
        return .rawName (toString c)
    | _ => pure ()
    let s ← ppExprPlan body
    return if !s.isEmpty && s.length <= 60 && !s.contains '\n' then .stmtMath s else .genericLib

/-- Format a proposition `Expr` using English binders (`for every x, if P then Q`), never raw
`∀ (x : α),`. -/
private partial def formatPropEnglishPlan
    (e : Expr) (firstVar? : Option String := none) (idx : Nat := 0) : MetaM String := do
  let finish (vars : Array String) (bodyStr : String) : String :=
    if vars.isEmpty then bodyStr
    else
      let vList :=
        match vars.toList with
        | [a] => a
        | [a, b] => s!"{a} and {b}"
        | xs => String.intercalate ", " xs.dropLast ++ s!", and {xs.getLast!}"
      s!"for every {vList}, {bodyStr}"
  let rec peelForalls (cur : Expr) (vars : Array String) (k : Nat) : MetaM String := do
    match cur.consumeMData with
    | .forallE bn dom body _ =>
      if body.hasLooseBVar 0 then
        let nm :=
          if k == 0 then firstVar?.getD (cleanBinderName bn false k)
          else cleanBinderName bn false k
        withLocalDeclD (Name.mkSimple nm) dom fun fv =>
          peelForalls (body.instantiate1 fv) (vars.push nm) (k + 1)
      else
        let bodyStr ←
          if ← try isProp dom catch _ => pure false then
            pure s!"if {← ppExprPlan dom} then {← ppExprPlan body}"
          else ppExprPlan cur
        return finish vars bodyStr
    | _ =>
      let bodyStr ←
        match (← whnf cur).consumeMData with
        | .forallE _ dom body _ =>
          if !body.hasLooseBVar 0 && (← try isProp dom catch _ => pure false) then
            pure s!"if {← ppExprPlan dom} then {← ppExprPlan body}"
          else ppExprPlan cur
        | _ => ppExprPlan cur
      return finish vars bodyStr
  peelForalls (← instantiateMVars e) #[] idx

private partial def headConceptConsts (e : Expr) : Array Name :=
  let e := e.consumeMData
  let headArr := e.getAppFn.constName?.map (#[·]) |>.getD #[]
  let memArr :=
    if e.isAppOfArity ``Membership.mem 5 then
      e.appFn!.appArg!.consumeMData.getAppFn.constName?.map (#[·]) |>.getD #[]
    else #[]
  let out := headArr ++ memArr
  if e.isAppOfArity ``Not 1 then out ++ headConceptConsts e.appArg! else out

private def inferConceptDeclPlan? (env : Environment) (targetOrClaim : Expr)
    (usedConsts : Array Name) (citedTypes : Array Expr := #[]) : Option (Name × String) := Id.run do
  let citedConsts := citedTypes.foldl (init := #[]) fun a ty => a ++ headConceptConsts ty
  let allConsts := headConceptConsts targetOrClaim ++ citedConsts ++ usedConsts
  for c in allConsts do
    if let some e := findByDecl? env c then
      let isTypeCtor :=
        match env.find? c with
        | some ci => endsInSort false ci.type
        | none => false
      if e.kind == .definition && !isTypeCtor then return some (c, e.phrase)
  if let .const head _ := targetOrClaim.getAppFn then
    if let some r := findDeclByUnfoldHead? env head then return some r
  for c in allConsts do
    if let some r := findDeclByUnfoldHead? env c then return some r
  return none

/-- Return all non-implementation-detail `LocalDecl`s present in `lctxAfter` that were not in
`lctxBefore`, in declaration order. -/
def newlyIntroducedDeclsPlan (lctxBefore lctxAfter : LocalContext) : Array LocalDecl := Id.run do
  let beforeDecls := lctxBefore.decls.toList.filterMap id
  let beforeIds := beforeDecls.foldl (init := ({} : Std.HashSet FVarId)) fun s d =>
    s.insert d.fvarId
  let mut added : Array LocalDecl := #[]
  for d in lctxAfter.decls.toList.filterMap id do
    if !d.isImplementationDetail && !beforeIds.contains d.fvarId then
      added := added.push d
  return added

/-- True when `e` is a membership proposition `fv ∈ S` whose left-hand element is `fv`. -/
def isMemOfFVar (e : Expr) (fv : FVarId) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Membership.mem 5 && e.appArg!.consumeMData == .fvar fv

private def isSubsetExpr (e : Expr) : Bool :=
  e.consumeMData.getAppFn.isConstOf ``HasSubset.Subset

private def unsupportedConsts : Array Name := #[
  ``Or.elim, ``Or.rec, ``Or.casesOn, ``Empty.elim, ``Empty.rec,
  ``Exists.intro, ``Exists.elim, ``Exists.rec, ``Iff.intro, ``dite, ``ite,
  ``Decidable.byCases, ``Classical.byCases, ``Decidable.byContradiction,
  ``Classical.byContradiction, ``Decidable.decide, ``of_decide_eq_true,
  ``Eq.rec, ``Eq.ndrec, ``Eq.mp, ``Eq.mpr, ``congrArg, ``congrFun, ``of_eq_true, ``eq_true
]

private partial def isUnsupportedTerm (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData with
  | .const c _ =>
    unsupportedConsts.contains c || Lean.isRecCore env c || Lean.isAuxRecursor env c ||
    Lean.isNoConfusion env c || Lean.Meta.isMatcherCore env c
  | .app f a => isUnsupportedTerm env f || isUnsupportedTerm env a
  | .lam _ _ b _ => isUnsupportedTerm env b
  | .letE _ _ v b _ => isUnsupportedTerm env v || isUnsupportedTerm env b
  | .proj _ _ s => isUnsupportedTerm env s
  | _ => false

private def isReflProof (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``Eq.refl || fn.isConstOf ``rfl

private def isProjectionProof (e : Expr) : Bool :=
  let e := e.consumeMData.headBeta
  let fn := e.getAppFn
  fn.isConstOf ``And.left || fn.isConstOf ``And.right ||
  match e with
  | .proj ``And _ _ => true
  | _ => false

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
  | some c =>
    (getDistillExtLemmas env).contains c &&
    e.getAppArgs.any (fun a => a.consumeMData.isLambda && isPureLambdaToMVar a)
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

/-- Semantic action for the supported core set (`intro`, `exact`, `apply`, `have`, `ext`,
goal steps, branches, gaps, and opaque fallback). -/
inductive PlannedAction where
  | englishRaw (raw : String)
  | gap
  | introduce (items : Array IntroItem)
  | derive (claimStrs : Array String) (citedProps : Array String)
      (citedThms : Array CitedThm) (concept? : Option (Name × String))
      (isSimilar : Bool := false)
  | goalStep (targetStr : String) (citedThms : Array CitedThm := #[])
  | splitGoal (subgoalStrs : Array String) (extDecl? : Option (Name × String))
      (citedThms : Array CitedThm := #[]) (allSubgoalsSubset : Bool := false)
  | reduce (afterTarget : String) (citedThms : Array CitedThm := #[])
      (concept? : Option (Name × String) := none)
  | conclude (targetStr : String) (citedProps : Array String)
      (citedThms : Array CitedThm) (concept? : Option (Name × String))
      (isAssumption : Bool := false) (isProjection : Bool := false)
  | branchContainer (label : String) (caseHyps : Array String := #[])
  | opaqueStep (isTerm : Bool) (beforeTarget : String) (afterTargets : Array String)
      (branchHyps : Array (Array String) := #[])
      (splitDisj? : Option String := none)

/-- Planned intermediate step produced by `planDecl` and consumed by `renderPlannedStep`. -/
structure PlannedStep where
  idx : Nat
  action : PlannedAction
  sourceMode : StepSourceMode
  origin : StepOrigin := .authored
  folded : Bool := false
  spans : Array RpcSpan
  rawSource : String
  primaryStep? : Option ExtractedStep := none
  generatedChildren : Array InteractiveStep := #[]
  children : Array PlannedStep := #[]
  groupedChildren : Array PlannedStep := #[]
  admittedDeps : Array Nat := #[]
  concludes? : Option Expr := none
  isTrivialConclude : Bool := false
  isAdmitted : Bool := false

private def buildIntroItems (decls : Array LocalDecl) : MetaM (Array IntroItem × Array String) := do
  let mut tuples : Array (FVarId × String × Bool × Expr) := #[]
  let mut varNames : Array String := #[]
  for d in decls do
    if d.type.isSort then continue
    let isP ← isProp d.type
    let nm := toString d.userName.eraseMacroScopes
    if !isP then varNames := varNames.push nm
    tuples := tuples.push (d.fvarId, nm, isP, d.type)
  let mut items : Array IntroItem := #[]
  let mut i := 0
  while h : i < tuples.size do
    let (fv, nm, isP, ty) := tuples[i]
    if !isP then
      if h2 : i + 1 < tuples.size then
        let (_, _, nextIsP, nextTy) := tuples[i + 1]
        if nextIsP && isMemOfFVar nextTy fv then
          items := items.push (.varMem nm (← ppExprPlan nextTy))
          i := i + 2
          continue
      items := items.push (.var fv nm)
      i := i + 1
    else
      items := items.push (.prop ty (← ppExprPlan ty))
      i := i + 1
  return (items, varNames)

private def cleanLocalDecls
    (lctx : LocalContext) (decls : Array LocalDecl) : MetaM LocalContext := do
  let mut out := lctx
  let mut vIdx := 0
  let mut pIdx := 0
  for d in decls do
    if d.type.isSort then continue
    let isP ← isProp d.type
    let nm := cleanBinderName d.userName isP (if isP then pIdx else vIdx)
    if isP then pIdx := pIdx + 1 else vIdx := vIdx + 1
    out := out.setUserName d.fvarId (Name.mkSimple nm)
  return out

/-- Inspect a proof term `val` against `lctxBefore` and `targetOrClaim` to extract its cited
local hypotheses, cited theorems/axioms, and (when no theorem is cited) the defining concept. -/
private def analyzeProofTerm (env : Environment) (declName : Name) (lctxBefore : LocalContext)
    (targetOrClaim : Expr) (val : Expr) (extraConsts : Array Name := #[]) :
    MetaM (Array String × Array Expr × Array CitedThm × Option (Name × String)) := do
  let val0 ← instantiateMVars val
  let val :=
    match val0.consumeMData with
    | .app (.lam _ _ _ _) arg => arg.consumeMData
    | _ => val0
  let fvSet := (Lean.collectFVars {} val).fvarSet
  let mut citedProps : Array String := #[]
  let mut citedTypes : Array Expr := #[]
  for ld in lctxBefore.decls.toList.filterMap id do
    if !ld.isImplementationDetail && fvSet.contains ld.fvarId && (← isProp ld.type) then
      let pStr ← ppExprPlan ld.type
      if !citedProps.contains pStr then
        citedProps := citedProps.push pStr
        citedTypes := citedTypes.push ld.type
  let mut citedThms : Array CitedThm := #[]
  let allConsts := val.getUsedConstants ++ extraConsts
  for c in allConsts do
    if citedThms.size < 3 && isCitableConst env declName c &&
       !citedThms.any (·.declName == c) then
      let ci? :=
        match env.find? c with
        | some ci@(.thmInfo _) | some ci@(.axiomInfo _) => some ci
        | some ci@(.defnInfo _) =>
          if env.isProjectionFn c && !isPropStructProj env c then some ci else none
        | _ => none
      if let some ci := ci? then
        let isPropRes ←
          match ci with
          | .thmInfo _ | .axiomInfo _ => pure true
          | _ => try forallTelescope ci.type fun _ b => isProp b catch _ => pure false
        if isPropRes then
          let disp ←
            match findByDecl? env c with
            | some e => pure (.named e.phrase)
            | none => classifyUnnamedCitation c ci.type
          citedThms := citedThms.push { declName := c, display := disp }
  let vClean := val.consumeMData
  let vFn := vClean.getAppFn
  let isExFalso := allConsts.any fun c =>
    c == ``False.elim || c == ``False.rec || c == ``absurd
  let isHypApp :=
    vFn.isFVar ||
    ((vFn.isConstOf ``Iff.mp || vFn.isConstOf ``Iff.mpr) &&
      vClean.getAppArgs.any (·.consumeMData.getAppFn.isFVar))
  let targetMatchesCited ← citedTypes.anyM fun ty =>
    if ty == targetOrClaim then pure true
    else try isDefEq ty targetOrClaim catch _ => pure false
  let isTargetIntro :=
    vFn.isConstOf ``Or.inl || vFn.isConstOf ``Or.inr || vFn.isConstOf ``And.intro
  let hypHeadConcept? : Option (Name × String) :=
    if vFn.isFVar then
      match lctxBefore.find? vFn.fvarId! with
      | some ld =>
        match ld.type.consumeMData.getAppFn.constName? with
        | some c =>
          let reg? := (findByDecl? env c).bind fun e =>
            if e.kind == .definition then some (c, e.phrase) else none
          reg? <|> findDeclByUnfoldHead? env c
        | none => none
      | none => none
    else none
  let concept? :=
    if citedThms.isEmpty && !targetMatchesCited then
      if isHypApp then hypHeadConcept?
      else if isProjectionProof vClean || isExFalso then
        citedTypes.findSome? fun ty => inferConceptDeclPlan? env ty #[] #[]
      else
        let constArg := if isTargetIntro then #[] else allConsts
        let typeArg := if isTargetIntro then #[] else citedTypes
        inferConceptDeclPlan? env targetOrClaim constArg typeArg
    else none
  return (citedProps, citedTypes, citedThms, concept?)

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

private def isTrivialProofArg (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isFVar || e.isConst

private def collectDirectProofArgs (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let e := e.consumeMData
  if !e.isApp then return #[]
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  if fn.isConstOf ``And.intro && args.size == 4 then
    return #[(args[2]!, ← instantiateMVars args[0]!), (args[3]!, ← instantiateMVars args[1]!)]
  if fn.isConstOf ``Or.inl && args.size == 3 then
    return #[(args[2]!, ← instantiateMVars args[0]!)]
  if fn.isConstOf ``Or.inr && args.size == 3 then
    return #[(args[2]!, ← instantiateMVars args[1]!)]
  let mut out : Array (Expr × Expr) := #[]
  for a in args do
    let aTy ← try instantiateMVars (← inferType a) catch _ => continue
    if ← try isProp aTy catch _ => pure false then
      out := out.push (a, aTy)
  return out

/-- Walk a compound proof term `Expr` and unfold nontrivial proof subterms into folded child steps
under a structural `We show that P.` goal step; returns `none` for simple single-sentence proofs. -/
private partial def planCompoundClose (env : Environment) (declName : Name)
    (lctxBefore : LocalContext) (span : RpcSpan) (goalType val : Expr)
    (idx : Nat := 0) (isGen : Bool := false)
    (admittedDeps : Array Nat := #[]) : MetaM (Option PlannedStep) := do
  let valClean := (← instantiateMVars val).consumeMData
  if !valClean.isApp || isUnsupportedTerm env valClean || isReflProof valClean then return none
  let proofArgs ← collectDirectProofArgs valClean
  if !proofArgs.any (fun (a, _) => !isTrivialProofArg a) then return none
  let targetStr ← ppExprPlan goalType
  let mut children : Array PlannedStep := #[]
  let mut outerProps : Array String := #[]
  let mut outerTypes : Array Expr := #[]
  let mut prevShape? : Option (Option Name × Array Name × Nat) := none
  for (a, aTy) in proofArgs do
    let aTyStr ← ppExprPlan aTy
    if !outerProps.contains aTyStr then
      outerProps := outerProps.push aTyStr
      outerTypes := outerTypes.push aTy
    if isTrivialProofArg a then continue
    let nested? ← planCompoundClose env declName lctxBefore span aTy a children.size true
    if let some nested := nested? then
      children := children.push nested
      prevShape? := none
    else
      let (cProps, _, cThms, conc?) ← analyzeProofTerm env declName lctxBefore aTy a
      let shape := (conc?.map (·.1), cThms.map (·.declName), cProps.size)
      let isSim :=
        match prevShape? with
        | some ps => ps == shape && (conc?.isSome || !cThms.isEmpty)
        | none => false
      prevShape? := some shape
      let aRaw ← ppExprPlan a
      children := children.push {
        idx := children.size
        action := .derive #[aTyStr] cProps cThms conc? isSim
        sourceMode := .lean
        origin := .generated
        folded := true
        spans := #[span]
        rawSource := s!"have _ : {aTyStr} := {aRaw}"
        concludes? := some aTy
      }
  -- Outer concluding step cites only the head theorem/concept and its direct proof-arg props.
  let fn := valClean.getAppFn.consumeMData
  let mut outerThms : Array CitedThm := #[]
  if let .const c _ := fn then
    if isCitableConst env declName c then
      if let some ci := env.find? c then
        let isPropRes :=
          match ci with
          | .thmInfo _ | .axiomInfo _ => true
          | _ => false
        if isPropRes then
          let disp ←
            match findByDecl? env c with
            | some e => pure (.named e.phrase)
            | none => classifyUnnamedCitation c ci.type
          outerThms := #[{ declName := c, display := disp }]
  if fn.isFVar then
    if let some ld := lctxBefore.find? fn.fvarId! then
      if ← try isProp ld.type catch _ => pure false then
        let fnStr ← ppExprPlan ld.type
        if !outerProps.contains fnStr then
          outerProps := #[fnStr] ++ outerProps
          outerTypes := #[ld.type] ++ outerTypes
  let isTargetIntro :=
    fn.isConstOf ``Or.inl || fn.isConstOf ``Or.inr || fn.isConstOf ``And.intro
  let outerConcept? :=
    if outerThms.isEmpty && !fn.isFVar then
      inferConceptDeclPlan? env goalType #[] (if isTargetIntro then #[] else outerTypes)
    else none
  let rawStr ← ppExprPlan valClean
  let concludeAction :=
    PlannedAction.conclude targetStr outerProps outerThms outerConcept? false
      (isProjectionProof valClean)
  children := children.push {
    idx := children.size
    action := concludeAction
    sourceMode := .lean
    origin := .generated
    folded := true
    spans := #[span]
    rawSource := s!"exact {rawStr}"
    concludes? := some goalType
  }
  let (_, _, allGoalThms, _) ← analyzeProofTerm env declName lctxBefore goalType valClean
  return some {
    idx
    action := .goalStep targetStr allGoalThms
    sourceMode := .lean
    origin := if isGen then .generated else .authored
    folded := isGen
    spans := #[span]
    rawSource := s!"exact {rawStr}"
    children
    admittedDeps
    concludes? := some goalType
  }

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

/-- Decompose a term-mode proof (lambdas, `have`/`let`, `sorry`, applications) into structured
`PlannedStep`s, falling back conservatively on unsupported constructs (induction, tactics) to
`.opaqueStep`. -/
private partial def planExprProof (env : Environment) (declName : Name) (span : RpcSpan)
    (goalType proofTerm : Expr) (startIdx : Nat := 0)
    (admittedFVars : Std.HashMap FVarId (Array Nat) := {}) : MetaM (Array PlannedStep) := do
  let proofTerm ← instantiateMVars proofTerm
  let goalType ← instantiateMVars goalType
  let rawTermStr ← ppExprPlan proofTerm
  if proofTerm.isLambda then
    return ← lambdaTelescope proofTerm fun fvars body => do
      let decls ← fvars.mapM (·.fvarId!.getDecl)
      let lctxClean ← cleanLocalDecls (← getLCtx) decls
      withLCtx lctxClean (← getLocalInstances) do
        let cleanDecls := decls.map fun d => lctxClean.get! d.fvarId
        let (items, _) ← buildIntroItems cleanDecls
        let introNames := cleanDecls.filterMap fun d =>
          if d.type.isSort then none else some (toString d.userName.eraseMacroScopes)
        let introStep : PlannedStep := {
          idx := startIdx
          action := .introduce items
          sourceMode := .lean
          spans := #[span]
          rawSource := "intro " ++ String.intercalate " " introNames.toList
        }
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
    let claimStr ← ppExprPlan t
    let nm := cleanBinderName n true 0
    let vRaw ← ppExprPlan v
    let vHasSorry := v.hasSorry || v.getUsedConstants.contains ``sorryAx
    let vDeps := collectAdmittedDepsFor admittedFVars v
    let haveRaw := s!"have {nm} : {claimStr} := {vRaw}"
    let vStep : PlannedStep ←
      if vHasSorry then
        let gapChild : PlannedStep := {
          idx := 0
          action := .gap
          sourceMode := .lean
          spans := #[span]
          rawSource := "sorry"
          isAdmitted := true
        }
        pure {
          idx := startIdx
          action := .derive #[claimStr] #[] #[] none
          sourceMode := .lean
          spans := #[span]
          rawSource := haveRaw
          children := #[gapChild]
          concludes? := some t
          isAdmitted := true
        }
      else if isUnsupportedTerm env v || isReflProof v then
        let opChild : PlannedStep := {
          idx := 0
          action := .opaqueStep true claimStr #[]
          sourceMode := .lean
          spans := #[span]
          rawSource := vRaw
        }
        pure {
          idx := startIdx
          action := .derive #[claimStr] #[] #[] none
          sourceMode := .lean
          spans := #[span]
          rawSource := haveRaw
          children := #[opChild]
          admittedDeps := vDeps
          concludes? := some t
        }
      else
        let (cProps, _, cThms, conc?) ← analyzeProofTerm env declName lctxBefore t v
        pure {
          idx := startIdx
          action := .derive #[claimStr] cProps cThms conc?
          sourceMode := .lean
          spans := #[span]
          rawSource := haveRaw
          admittedDeps := vDeps
          concludes? := some t
        }
    return ← withLetDecl (Name.mkSimple nm) t v fun fv => do
      let admitted' :=
        if vHasSorry then admittedFVars.insert fv.fvarId! #[startIdx + 1]
        else if !vDeps.isEmpty then admittedFVars.insert fv.fvarId! vDeps
        else admittedFVars
      let tail ←
        planExprProof env declName span goalType (b.instantiate1 fv) (startIdx + 1) admitted'
      return #[vStep] ++ tail
  if proofTerm.hasSorry || proofTerm.getUsedConstants.contains ``sorryAx then
    return #[{
      idx := startIdx
      action := .gap
      sourceMode := .lean
      spans := #[span]
      rawSource := rawTermStr
      isAdmitted := true
    }]
  let leafDeps := collectAdmittedDepsFor admittedFVars proofTerm
  let targetStr ← ppExprPlan goalType
  if let some (aTy, bTy, _, some (fL, fR)) := findOrElimInfo? proofTerm then
    let disjStr ← ppExprPlan (mkApp2 (mkConst ``Or) aTy bTy)
    let aStr ← ppExprPlan aTy
    let bStr ← ppExprPlan bTy
    let planBranch (pTy fBr : Expr) (bIdx : Nat) : MetaM PlannedStep := do
      let kids ←
        if fBr.isLambda then
          lambdaBoundedTelescope fBr 1 fun _ body =>
            planExprProof env declName span goalType body 0 admittedFVars
        else
          withLocalDeclD `h pTy fun fv =>
            planExprProof env declName span goalType (mkApp fBr fv) 0 admittedFVars
      return {
        idx := bIdx
        action := .branchContainer targetStr #[← ppExprPlan pTy]
        sourceMode := .lean
        spans := #[span]
        rawSource := rawTermStr
        children := kids
        admittedDeps := leafDeps
        isAdmitted := kids.any (·.isAdmitted)
      }
    let brL ← planBranch aTy fL (startIdx + 1)
    let brR ← planBranch bTy fR (startIdx + 2)
    let splitStep : PlannedStep := {
      idx := startIdx
      action := .opaqueStep false targetStr #[targetStr, targetStr] #[#[aStr], #[bStr]]
        (some disjStr)
      sourceMode := .lean
      spans := #[span]
      rawSource := rawTermStr
      admittedDeps := leafDeps
    }
    return #[splitStep, brL, brR]
  if isUnsupportedTerm env proofTerm || isReflProof proofTerm then
    return #[{
      idx := startIdx
      action := .opaqueStep true targetStr #[]
      sourceMode := .lean
      spans := #[span]
      rawSource := rawTermStr
      admittedDeps := leafDeps
    }]
  let comp? ←
    planCompoundClose env declName (← getLCtx) span goalType proofTerm startIdx false leafDeps
  if let some comp := comp? then
    return #[comp]
  let (cProps, _, cThms, conc?) ← analyzeProofTerm env declName (← getLCtx) goalType proofTerm
  let isAssump := proofTerm.consumeMData.isFVar
  let isProj := isProjectionProof proofTerm
  return #[{
    idx := startIdx
    action := .conclude targetStr cProps cThms conc? isAssump isProj
    sourceMode := .lean
    spans := #[span]
    rawSource := rawTermStr
    admittedDeps := leafDeps
    concludes? := some goalType
    isTrivialConclude := isAssump && cThms.isEmpty && conc?.isNone
  }]

private def ppGoalOpt (ci : ContextInfo) (lctx : LocalContext) (md? : Option MetavarDecl) :
    IO String :=
  match md? with
  | some md => try ci.runMetaM lctx (ppExprPlan md.type) catch _ => pure ""
  | none => pure ""

/-- Classify one atomic `ExtractedStep` into zero or more `PlannedStep`s based on its goal
delta, introduced local declarations, and elaborated proof term. -/
private partial def planStep (declName : Name) (step : ExtractedStep) : IO (Array PlannedStep) := do
  let raw := step.rawSource.trimAscii.toString
  let mkStep (action : PlannedAction) (children : Array PlannedStep := #[])
      (sourceMode : StepSourceMode := .lean)
      (generatedChildren : Array InteractiveStep := step.generatedChildren)
      (concludes? : Option Expr := none)
      (isTrivialConclude : Bool := false) : PlannedStep :=
    let isGap :=
      match action with
      | .gap => true
      | _ => false
    let isAdm := step.hasSorry || children.any (·.isAdmitted) || isGap
    {
      idx := step.idx
      action
      sourceMode
      spans := #[step.span]
      rawSource := raw
      primaryStep? := some step
      generatedChildren
      children
      admittedDeps := step.admittedDeps
      concludes?
      isTrivialConclude
      isAdmitted := isAdm
    }
  let ciBefore : ContextInfo := { step.ctx with mctx := step.mctxBefore }
  let ciAfter : ContextInfo := { step.ctx with mctx := step.mctxAfter }
  let env := step.ctx.env
  let goalBefore? := step.goalsBefore.head?.bind fun g => step.mctxBefore.findDecl? g
  let goalAfter? := step.goalsAfter.head?.bind fun g => step.mctxAfter.findDecl? g
  let lctxBefore := goalBefore?.map (·.lctx) |>.getD {}
  let lctxAfter := goalAfter?.map (·.lctx) |>.getD lctxBefore
  if step.sourceMode == .english then
    let kids ← step.children.foldlM (init := #[]) fun acc c =>
      return acc ++ (← planStep declName c)
    let act :=
      if step.hasSorry && (raw == "Proof omitted." || raw == "proof omitted.") then .gap
      else .englishRaw raw
    return #[mkStep act (children := kids) (sourceMode := .english)]
  if !step.children.isEmpty && isBranchContainerKind step.stxKind then
    let kids ← step.children.foldlM (init := #[]) fun acc c =>
      return acc ++ (← planStep declName c)
    let label ← ppGoalOpt ciBefore lctxBefore goalBefore?
    return #[mkStep (.branchContainer label) (children := kids)]
  if step.hasSorry && step.children.isEmpty then
    return #[mkStep .gap]
  let mkOpaque := do
    let beforeStr ← ppGoalOpt ciBefore lctxBefore goalBefore?
    let (afterStrs, branchHyps) ←
      if step.goalsAfter.length < step.goalsBefore.length || step.goalsAfter.isEmpty then
        pure (#[], #[])
      else do
        let numNew := max 1 (step.goalsAfter.length - (step.goalsBefore.length - 1))
        let mut arr : Array String := #[]
        let mut hypsArr : Array (Array String) := #[]
        for g in step.goalsAfter.take numNew do
          if let some md := step.mctxAfter.findDecl? g then
            let s ← try ciAfter.runMetaM md.lctx (ppExprPlan md.type) catch _ => pure ""
            if !s.isEmpty then arr := arr.push s
            let bHyps ←
              if numNew >= 2 then
                let added := newlyIntroducedDeclsPlan lctxBefore md.lctx
                try
                  ciAfter.runMetaM md.lctx do
                    let mut hs : Array String := #[]
                    for d in added do
                      if ← isProp d.type then
                        let pStr ← ppExprPlan d.type
                        if !pStr.isEmpty && !hs.contains pStr then hs := hs.push pStr
                    pure hs
                catch _ => pure #[]
              else pure #[]
            hypsArr := hypsArr.push bHyps
        pure (arr, hypsArr)
    let (splitDisj?, branchHyps') ←
      match step.assignedExpr?.bind findOrElimInfo? with
      | some (aTy, bTy, _, _) =>
        try
          ciAfter.runMetaM lctxBefore do
            let disjStr ← ppExprPlan (mkApp2 (mkConst ``Or) aTy bTy)
            let bHyps ←
              if branchHyps.any (!·.isEmpty) then pure branchHyps
              else if afterStrs.size == 2 then
                pure #[#[← ppExprPlan aTy], #[← ppExprPlan bTy]]
              else pure branchHyps
            pure (some disjStr, bHyps)
        catch _ => pure (none, branchHyps)
      | none => pure (none, branchHyps)
    return #[mkStep (.opaqueStep false beforeStr afterStrs branchHyps' splitDisj?)]
  -- Goal closed (`exact` / term proof)
  if step.goalsAfter.length < step.goalsBefore.length || step.goalsAfter.isEmpty then
    if step.hasNestedTactic || !step.hasTermInfo then return ← mkOpaque
    let some val := step.assignedExpr? | return ← mkOpaque
    let valClean := val.consumeMData
    if let some (_, _, _, some _) := findOrElimInfo? valClean then
      if let some md := goalBefore? then
        let dec ←
          try
            ciBefore.runMetaM lctxBefore do
              planExprProof env declName step.span md.type valClean step.idx
          catch _ => pure #[]
        if !dec.isEmpty then
          return dec.mapIdx fun i ps =>
            if i == 0 then { ps with primaryStep? := some step, rawSource := raw } else ps
    if isUnsupportedTerm env valClean || isReflProof valClean then return ← mkOpaque
    if valClean.isLambda then
      if let some md := goalBefore? then
        let dec ←
          try
            ciBefore.runMetaM lctxBefore do
              planExprProof env declName step.span md.type valClean step.idx
          catch _ => pure #[]
        if !dec.isEmpty then
          return dec.mapIdx fun i ps =>
            if i == dec.size - 1 then
              { ps with
                primaryStep? := some step
                rawSource := if dec.size == 1 then raw else ps.rawSource }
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
          rawSource := raw
          generatedChildren := step.generatedChildren
        }]
    let (mdType, targetStr, cProps, cThms, conc?, isAssump, isProj) ←
      ciAfter.runMetaM lctxBefore do
        let mdType ← instantiateMVars (goalBefore?.map (·.type) |>.getD (mkSort Level.zero))
        let tStr ← if goalBefore?.isSome then ppExprPlan mdType else pure ""
        let (cProps, cTypes, cThms, conc?) ←
          analyzeProofTerm env declName lctxBefore mdType val step.usedConstants
        let singleMatch ←
          if cTypes.size == 1 then
            try isDefEq cTypes[0]! mdType catch _ => pure false
          else pure false
        let assump := val.consumeMData.isFVar || (singleMatch && cThms.isEmpty && conc?.isNone)
        let concOut := if assump then none else conc?
        return (mdType, tStr, cProps, cThms, concOut, assump, isProjectionProof val)
    return #[mkStep (.conclude targetStr cProps cThms conc? isAssump isProj)
      (concludes? := if goalBefore?.isSome then some mdType else none)
      (isTrivialConclude := isAssump && cThms.isEmpty && conc?.isNone)]
  -- Goal split (`ext` / `apply`)
  if step.goalsAfter.length > step.goalsBefore.length then
    let extDecl? := (step.usedConstants.find? (getDistillExtLemmas env).contains).map fun c =>
      (c, (findByDecl? env c).map (·.phrase) |>.getD "extensionality")
    if extDecl?.isNone then
      if step.hasNestedTactic || !step.hasTermInfo then return ← mkOpaque
      let some val := step.assignedExpr? | return ← mkOpaque
      if isUnsupportedTerm env val then return ← mkOpaque
    let (bad, allSub, subgoalStrs) ← ciAfter.runMetaM lctxAfter do
      let mut bad := false
      let mut allSub := !step.goalsAfter.isEmpty
      let mut arr : Array String := #[]
      for g in step.goalsAfter do
        if let some md := step.mctxAfter.findDecl? g then
          let (isBad, isSub, sStr) ← withLCtx md.lctx md.localInstances do
            let ty ← instantiateMVars md.type
            if !(← try isProp ty catch _ => pure false) || ty.hasMVar then
              return (true, false, "")
            let added := newlyIntroducedDeclsPlan lctxBefore md.lctx
            if !added.isEmpty && extDecl?.isSome then
              if added.size == 2 &&
                 added[1]!.type.isAppOfArity ``Membership.mem 5 &&
                 ty.isAppOfArity ``Membership.mem 5 then
                let lhs := added[1]!.type.appFn!.appArg!
                let rhs := ty.appFn!.appArg!
                let sub? ←
                  try some <$> mkAppM ``HasSubset.Subset #[lhs, rhs] catch _ => pure none
                if let some sub := sub? then
                  return (false, isSubsetExpr sub, ← ppExprPlan sub)
              let closedTy ← mkForallFVars (added.map fun d => mkFVar d.fvarId) ty
              return (false, isSubsetExpr closedTy, ← ppExprPlan closedTy)
            return (false, isSubsetExpr ty, ← ppExprPlan ty)
          if isBad then
            bad := true
          else
            if !isSub then allSub := false
            arr := arr.push sStr
      return (bad, allSub, arr)
    if bad then return ← mkOpaque
    let citedThms ←
      match extDecl?, step.assignedExpr?, goalBefore? with
      | none, some val, some md =>
        try
          ciBefore.runMetaM lctxBefore do
            let (_, _, ct, _) ←
              analyzeProofTerm env declName lctxBefore md.type val step.usedConstants
            pure ct
        catch _ => pure #[]
      | _, _, _ => pure #[]
    return #[mkStep (.splitGoal subgoalStrs extDecl? citedThms allSub)]
  -- Single-goal transition (`intro` / `have` / `apply`)
  let introduced := newlyIntroducedDeclsPlan lctxBefore lctxAfter
  if !introduced.isEmpty then
    let isPureIntro :=
      match step.assignedExpr? with
      | some val =>
        !isUnsupportedTerm env val && (isPureLambdaToMVar val || isExtLambdaToMVar env val)
      | none => false
    if isPureIntro then
      let (items, firstVar?) ← ciAfter.runMetaM lctxAfter do
        let lctxClean ← cleanLocalDecls lctxAfter introduced
        withLCtx lctxClean (← getLocalInstances) do
          let (its, vs) ← buildIntroItems (introduced.map fun d => lctxClean.get! d.fvarId)
          return (its, vs[0]?)
      let autoChildren ←
        if !step.generatedChildren.isEmpty then
          pure #[]
        else
          let unfoldHit? := goalBefore?.bind fun mdB =>
            mdB.type.getAppFn.constName?.bind fun h =>
              let reg? := (findByDecl? env h).map fun e => (e.declName, e.phrase)
              (reg? <|> findDeclByUnfoldHead? env h).map (mdB, ·)
          match unfoldHit? with
          | some (mdB, declNm, phrase) =>
            try
              let afterStr ← ciBefore.runMetaM lctxBefore do
                formatPropEnglishPlan (← whnf mdB.type) firstVar?
              pure #[{
                idx := 0
                action := .reduce afterStr #[] (some (declNm, phrase))
                sourceMode := .english
                origin := .generated
                folded := true
                spans := #[step.span]
                rawSource := s!"dsimp [{declNm}]"
              }]
            catch _ => pure #[]
          | none => pure #[]
      return #[mkStep (.introduce items) (children := autoChildren)]
    let haveVal? :=
      introduced.back?.bind (·.value?) <|> (step.assignedExpr?.bind extractHaveProof?)
    if haveVal?.isNone && step.children.isEmpty then
      return ← mkOpaque
    if step.children.isEmpty then
      if let some val := haveVal? then
        let vc := val.consumeMData
        if step.hasNestedTactic || isUnsupportedTerm env vc || isReflProof vc then
          return ← mkOpaque
    let (primaryType?, claimStrs, cProps, cThms, conc?) ← ciAfter.runMetaM lctxAfter do
      let mut claims : Array String := #[]
      let mut primaryType? : Option Expr := none
      for d in introduced do
        if ← isProp d.type then
          claims := claims.push (← ppExprPlan d.type)
          primaryType? := some d.type
      let primaryType := primaryType?.getD (mkSort Level.zero)
      match haveVal? with
      | some val =>
        let (cp, _, ct, co) ←
          analyzeProofTerm env declName lctxBefore primaryType val step.usedConstants
        return (primaryType?, claims, cp, ct, co)
      | none =>
        let co := inferConceptDeclPlan? env primaryType step.usedConstants
        return (primaryType?, claims, #[], #[], co)
    let kids ← step.children.foldlM (init := #[]) fun acc c =>
      return acc ++ (← planStep declName c)
    if claimStrs.isEmpty then return kids
    return #[mkStep (.derive claimStrs cProps cThms conc?) (children := kids)
      (concludes? := primaryType?)]
  let some val := step.assignedExpr? | return ← mkOpaque
  let valClean := val.consumeMData
  if !step.hasTermInfo || step.hasNestedTactic ||
     isUnsupportedTerm env valClean || !valClean.isApp then
    return ← mkOpaque
  let afterStr ← ppGoalOpt ciAfter lctxAfter goalAfter?
  let (cThms, conc?) ←
    match goalBefore? with
    | some md =>
      try
        ciBefore.runMetaM lctxBefore do
          let (_, _, ct, co) ←
            analyzeProofTerm env declName lctxBefore md.type val step.usedConstants
          pure (ct, co)
      catch _ => pure (#[], none)
    | none => pure (#[], none)
  return #[mkStep (.reduce afterStr cThms conc?)]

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
      | .introduce #[.var fv nm], .introduce #[.prop pExpr pStr] =>
        if cur.sourceMode == .lean && nxt.sourceMode == .lean && isMemOfFVar pExpr fv then
          out := out.push {
            idx := out.size
            action := .introduce #[.varMem nm pStr]
            sourceMode := .lean
            spans := cur.spans ++ nxt.spans
            rawSource := s!"{cur.rawSource}\n{nxt.rawSource}"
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

/-- Count the leading explicit/named binders of a declaration type, stopping before trailing
non-hypothesis universal quantifiers that belong inside the conclusion. -/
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
        | .gap => true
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

/-- Per-subgoal branch metadata keyed by `MVarId` so split/case steps pair with their exact
target branch regardless of nesting, reordering (`case`/`swap`), or intervening steps. -/
private structure BranchAnnotation where
  label : String
  extIntro? : Option PlannedStep := none
  caseHyps : Array String := #[]
  deriving Inhabited

/-- Identify which pending `MVarId` a branch container (`·` or `case ... =>`) focuses. -/
private def findFocusedBranchGoal?
    (pending : Std.HashMap MVarId BranchAnnotation) (s : ExtractedStep) : Option MVarId :=
  let discharged? := s.goalsBefore.find? fun g =>
    pending.contains g &&
    (!s.goalsAfter.contains g || s.mctxAfter.eAssignment.contains g || s.mctxAfter.dAssignment.contains g)
  let firstChild? := s.children[0]?.bind fun c =>
    c.goalsBefore.head?.bind fun g => if pending.contains g then some g else none
  let head? := s.goalsBefore.head?.bind fun g => if pending.contains g then some g else none
  discharged? <|> firstChild? <|> head?

/-- Recursively pair split/case subgoals with their corresponding branch containers by `MVarId`,
and merge `show P` steps with their focused `·` child block. -/
private partial def pairBranchGoals
    (steps : Array PlannedStep) (initPending : Std.HashMap MVarId BranchAnnotation) :
    IO (Array PlannedStep × Std.HashMap MVarId BranchAnnotation) := do
  let mut out : Array PlannedStep := #[]
  let mut pending := initPending
  for ps in steps do
    match ps.action with
    | .opaqueStep _ _ afterTargets branchHyps _ =>
      if afterTargets.size >= 2 && branchHyps.any (!·.isEmpty) then
        if let some s := ps.primaryStep? then
          let numNew := max 1 (s.goalsAfter.length - (s.goalsBefore.length - 1))
          let mut idx := 0
          for g in s.goalsAfter.take numNew do
            let hyps := branchHyps[idx]?.getD #[]
            if !hyps.isEmpty then
              pending := pending.insert g {
                label := afterTargets[idx]?.getD ""
                caseHyps := hyps
              }
            idx := idx + 1
      let (kids, pNext) ← pairBranchGoals ps.children pending
      pending := pNext
      out := out.push { ps with children := kids }
    | .splitGoal subgoalStrs (some _) _ _ =>
      if let some s := ps.primaryStep? then
        let lctxB :=
          (s.goalsBefore.head?.bind fun g => s.mctxBefore.findDecl? g).map (·.lctx) |>.getD {}
        let ciAfter : ContextInfo := { s.ctx with mctx := s.mctxAfter }
        let numNew :=
          if s.goalsBefore.isEmpty then s.goalsAfter.length
          else max 1 (s.goalsAfter.length - (s.goalsBefore.length - 1))
        for i in [:min numNew s.goalsAfter.length] do
          let g := s.goalsAfter[i]!
          let lbl := subgoalStrs[i]?.getD ""
          let introOpt ←
            if let some md := s.mctxAfter.findDecl? g then
              let added := newlyIntroducedDeclsPlan lctxB md.lctx
              if !added.isEmpty then
                let (items, vs) ←
                  try ciAfter.runMetaM md.lctx (buildIntroItems added) catch _ => pure (#[], #[])
                pure (some ({
                  idx := 0
                  action := .introduce items
                  sourceMode := .lean
                  spans := ps.spans
                  rawSource := s!"intro {String.intercalate " " vs.toList}"
                } : PlannedStep))
              else pure none
            else pure none
          pending := pending.insert g { label := lbl, extIntro? := introOpt }
      let (kids, pNext) ← pairBranchGoals ps.children pending
      pending := pNext
      out := out.push { ps with children := kids }
    | .branchContainer lbl _ =>
      match ps.primaryStep?.bind (findFocusedBranchGoal? pending) with
      | some g =>
        let ann := pending.get! g
        pending := pending.erase g
        let (kids, pNext) ← pairBranchGoals ps.children pending
        pending := pNext
        if !ann.caseHyps.isEmpty then
          let newLbl := if !ann.label.isEmpty then ann.label else lbl
          let kids' :=
            match kids[0]? with
            | some k0 =>
              match k0.action with
              | .introduce #[.prop _ pStr] =>
                if ann.caseHyps.contains pStr then kids.extract 1 kids.size else kids
              | _ => kids
            | none => kids
          out := out.push { ps with action := .branchContainer newLbl ann.caseHyps, children := kids' }
        else
          let newKids :=
            match ann.extIntro? with
            | some st => #[st] ++ kids
            | none => kids
          let act := if !ann.label.isEmpty then .branchContainer ann.label else ps.action
          out := out.push { ps with action := act, children := newKids }
      | none =>
        let (kids, pNext) ← pairBranchGoals ps.children pending
        pending := pNext
        let merged? : Option PlannedStep :=
          out.back?.bind fun prev =>
            let isShow :=
              prev.primaryStep?.map (·.stxKind == ``Lean.Parser.Tactic.show) == some true
            let focusedGoal? := ps.primaryStep?.bind fun s =>
              (s.goalsBefore.find? fun g =>
                !s.goalsAfter.contains g ||
                s.mctxAfter.eAssignment.contains g ||
                s.mctxAfter.dAssignment.contains g) <|>
              (s.children[0]?.bind (·.goalsBefore.head?))
            let goalMatches :=
              match prev.primaryStep?.bind (·.goalsAfter.head?), focusedGoal? with
              | some g1, some g2 => g1 == g2
              | _, _ => false
            if isShow && goalMatches && !kids.isEmpty then
              let tgt :=
                if !lbl.isEmpty then lbl
                else
                  match prev.action with
                  | .opaqueStep _ b _ _ _ => b
                  | _ => ""
              some {
                prev with
                action := .goalStep tgt #[]
                spans := prev.spans ++ ps.spans
                rawSource := prev.rawSource ++ "\n" ++ ps.rawSource
                children := kids
                isAdmitted := prev.isAdmitted || ps.isAdmitted
                admittedDeps := mergeNatDeps prev.admittedDeps ps.admittedDeps
              }
            else none
        match merged? with
        | some merged => out := out.set! (out.size - 1) merged
        | none => out := out.push { ps with children := kids }
    | _ =>
      let (kids, pNext) ← pairBranchGoals ps.children pending
      pending := pNext
      out := out.push { ps with children := kids }
  return (out, pending)

/-- Plan all steps of an `ExtractedDecl` (tactic-mode or term-mode). -/
def planDecl (d : ExtractedDecl) : IO (Array PlannedStep) := do
  if !d.steps.isEmpty then
    let mut flatPlanned : Array PlannedStep := #[]
    for s in d.steps do
      flatPlanned := flatPlanned ++ (← planStep d.declName s)
    let (rawPlanned, _) ← pairBranchGoals flatPlanned {}
    return (annotateAdmittedSteps (groupPlannedSteps rawPlanned) {}).1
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
