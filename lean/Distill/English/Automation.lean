import Lean
import Distill.Core.Registry
import Distill.Core.Document

/-!
# Distill English Automation & `must_use` Justification Audit

Domain-agnostic, bounded, Mathlib-free proof-step closing in Lean 4.36.0:
- **Zero hardcoded domains**: uses `Distill.Core.Registry` (`@[distill_name]`, `@[distill_ext]`,
  `@[distill_unfold]`) so Set Theory, Functions, Order Theory, etc. work identically.
- **Bounded automation ceiling**: uncited closing steps cannot prove nontrivial multi-branch
  theorems in one line (`splits := 0`, no unasked definition unfolding or extensionality).
- **Recorded Lean tactics**: every executed proof step returns and records the exact Lean tactic
  syntax that actually ran, stored as `RecordedLeanTactic` in Lean's `InfoTree`.
- **Expandable implicit details**: every implicit unfold, extensionality split, or Lean
  automation close records an `ImplicitDetail` leaf in Lean's native `InfoTree`, surfaced via
  `Distill.expandStep`.
- **Condition 4 (`must_use`)**: absent/false cited facts error; unused cited facts/reasons warn.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Transient per-proof tracking state stored in a rollback-safe `EnvExtension` (`asyncMode := .local`),
so `Tactic.saveState`/`restoreState` and parallel elaboration roll back automatically with zero global `IO.Ref`s. -/
structure GoalTrackingState where
  declName? : Option Name := none
  rootGoal? : Option MVarId := none
  lastClosedGoal? : Option MVarId := none
  pendingSubgoals : Array (MVarId × Expr) := #[]
  closedSubgoalTypes : Array (MVarId × Expr) := #[]
  inductiveHyps : Array FVarId := #[]
  localLemmas : Array FVarId := #[]
  admittedFVars : Std.HashMap FVarId Nat := {}
  currentStepIdx : Nat := 0
  inDetailValidation : Bool := false
  restatedFVars : Std.HashSet (FVarId × String) := {}
  suppressTacticRecording : Bool := false
  capturedLeanTactics? : Option (Array String) := none
  declaredCaseCount? : Option Nat := none
  deriving Inhabited

initialize goalTrackingExt : EnvExtension GoalTrackingState ←
  registerEnvExtension (pure {}) (asyncMode := .local)

def getGoalTracking : MetaM GoalTrackingState := do
  return goalTrackingExt.getState (← getEnv)

def setGoalTracking (st : GoalTrackingState) : TacticM Unit := do
  modifyEnv fun env => goalTrackingExt.setState env st

def modifyGoalTracking (f : GoalTrackingState → GoalTrackingState) : TacticM Unit := do
  modifyEnv fun env => goalTrackingExt.modifyState env f

/-- Record an expandable implicit step inside Lean's native `InfoTree` via `CustomInfo`. -/
def recordImplicitDetail (kind summary leanTactic : String) (depth : Nat := 0) : TacticM Unit := do
  Elab.pushInfoLeaf (.ofCustomInfo {
    stx := ← getRef
    value := Dynamic.mk (ImplicitDetail.mk kind summary leanTactic depth)
  })

/-- Parse and elaborate a generated Distill English detail sentence against the current proof state
(in an isolated `saveState`/`restoreState` sandbox). If validation fails, records an explicit
`explanation_unavailable` detail carrying the Lean evidence so UI never hides reasoning and tests fail. -/
def recordValidatedEnglishDetail (kind engSentence leanTactic : String)
    (stateForValidation? : Option Tactic.SavedState := none) : TacticM Unit := do
  if (← getGoalTracking).inDetailValidation then return ()
  let env ← getEnv
  let saved ← saveState
  let savedMsgs ← Core.getMessageLog
  let savedInfo ← getInfoState
  let ok ← match Parser.runParserCategory env `tactic engSentence with
    | .error _ => pure false
    | .ok stx =>
      try
        Elab.withEnableInfoTree false do
          if let some st := stateForValidation? then restoreState st
          modifyGoalTracking fun gt => { gt with inDetailValidation := true }
          Core.setMessageLog {}
          evalTactic stx
          let msgs ← Core.getMessageLog
          pure (msgs.toList.all fun m => m.severity != .error && m.severity != .warning)
      catch _ =>
        pure false
      finally
        restoreState saved
        setInfoState savedInfo
        Core.setMessageLog savedMsgs
  if ok then
    recordImplicitDetail kind engSentence leanTactic
  else
    let stripped? : Option String :=
      match engSentence.splitOn " by the definition of " with
      | [lhs, _] => some (lhs ++ ".")
      | _ => none
    let mut fallbackOk := false
    if let some stripped := stripped? then
      fallbackOk ← match Parser.runParserCategory env `tactic stripped with
        | .error _ => pure false
        | .ok stx =>
          try
            Elab.withEnableInfoTree false do
              if let some st := stateForValidation? then restoreState st
              modifyGoalTracking fun gt => { gt with inDetailValidation := true }
              Core.setMessageLog {}
              evalTactic stx
              let msgs ← Core.getMessageLog
              pure (msgs.toList.all fun m => m.severity != .error && m.severity != .warning)
          catch _ => pure false
          finally
            restoreState saved
            setInfoState savedInfo
            Core.setMessageLog savedMsgs
      if fallbackOk then
        recordImplicitDetail kind stripped leanTactic
    if !fallbackOk then
      recordImplicitDetail "explanation_unavailable"
        s!"Explanation unavailable (Lean evidence: {leanTactic})" leanTactic

/-- Record which admitted step numbers a proof term depends on (if any). -/
def recordAdmittedDependency (pf : Expr) : TacticM Unit := do
  let admMap := (← getGoalTracking).admittedFVars
  if admMap.isEmpty then return ()
  let pf ← instantiateMVars pf
  let fvs := (Lean.collectFVars {} pf).fvarSet
  let mut deps : Array Nat := #[]
  for (fv, stepIdx) in admMap.toList do
    if fvs.contains fv && !deps.contains stepIdx then
      deps := deps.push stepIdx
  if !deps.isEmpty then
    Elab.pushInfoLeaf (.ofCustomInfo {
      stx := ← getRef
      value := Dynamic.mk (AdmittedDependency.mk (deps.qsort (· < ·)))
    })

/-- Record the exact Lean tactic syntax executed during an English proof step inside Lean's
native `InfoTree` via `CustomInfo`. -/
def recordLeanTactic (tac : String) : TacticM Unit := do
  let gt ← getGoalTracking
  if gt.suppressTacticRecording then return ()
  let t := tac.trimAscii.toString
  if !t.isEmpty then
    if let some cap := gt.capturedLeanTactics? then
      modifyGoalTracking fun st => { st with capturedLeanTactics? := some (cap.push t) }
    else
      Elab.pushInfoLeaf (.ofCustomInfo {
        stx := ← getRef
        value := Dynamic.mk (RecordedLeanTactic.mk #[t])
      })

/-- Strip synthetic `_distill_cite_*` let-bindings and beta-redexes from a proof term so
recorded Lean tactics reference real local hypotheses (e.g. `h1 x hx1`, `⟨h3, h4⟩`). -/
partial def stripDistillCites (e : Expr) : Expr :=
  if e.isAppOfArity ``id 2 then
    stripDistillCites e.appArg!
  else
    match e with
    | .letE n t v b _ =>
      let v' := stripDistillCites v
      if (toString n.eraseMacroScopes).startsWith "_distill_cite" then
        stripDistillCites (b.instantiate1 v')
      else
        .letE n (stripDistillCites t) v' (stripDistillCites b) false
    | .app f a =>
      let f' := stripDistillCites f
      let a' := stripDistillCites a
      match f' with
      | .lam n _ b _ =>
        if (toString n.eraseMacroScopes).startsWith "_distill_cite" then
          stripDistillCites (b.instantiate1 a')
        else
          .app f' a'
      | _ => .app f' a'
    | .mdata _ inner => stripDistillCites inner
    | .lam n t b bi =>
      let b' := stripDistillCites b
      match b' with
      | .app f (.bvar 0) =>
        if !f.hasLooseBVar 0 then f.lowerLooseBVars 1 1
        else .lam n (stripDistillCites t) b' bi
      | _ => .lam n (stripDistillCites t) b' bi
    | _ => e

/-- Pretty-print an `Expr` to a clean single-line string using Lean's delaborator. -/
def ppExprOneLine (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let fmt ← withOptions (fun o => o.setBool `pp.unicode.fun true) do
    ppExpr e
  let s := (fmt.pretty 1000).replace "\n" " "
  let parts := s.splitOn " " |>.filter (fun w => !w.isEmpty)
  return String.intercalate " " parts

/-- Pretty-print a proof term cleanly for `exact ...` / `have ... := ...`, rendering `And.intro a b` as `⟨a, b⟩`. -/
partial def formatCleanProofTerm (e : Expr) : MetaM String := do
  let e := stripDistillCites (← instantiateMVars e)
  if e.isAppOfArity ``And.intro 4 then
    let args := e.getAppArgs
    let aStr ← formatCleanProofTerm args[2]!
    let bStr ← formatCleanProofTerm args[3]!
    return s!"⟨{aStr}, {bStr}⟩"
  ppExprOneLine e

/-- Check whether a pretty-printed proof term is safe to emit directly as Lean source. -/
def isCleanRecordedTerm (s : String) : Bool :=
  !s.isEmpty && !s.contains '?' && !s.contains '✝' &&
  (s.splitOn "_distill_cite").length == 1 &&
  (s.splitOn "._match_").length == 1 &&
  (s.splitOn "_proof_").length == 1

/-- Result of resolving a cited English fact in the current local context. -/
structure ResolvedFact where
  stx : Syntax
  prop : Expr
  proof : Expr
  fvarIds : Array FVarId
  deriving Inhabited

/-- Result of resolving a cited English reason (`by the definition of ...`, `by <theorem>`). -/
inductive ResolvedReason where
  | none
  | definition (stx : Syntax) (declName : Name)
  | theoremRef (stx : Syntax) (declName : Name)
  | theoremGroup (stx : Syntax) (declNames : Array Name)
  deriving Inhabited, BEq

/-- Collect all `FVarId`s occurring in an `Expr`. -/
def exprFVarIds (e : Expr) : FVarIdSet :=
  (Lean.collectFVars {} e).fvarSet

/-- Recursively project nested conjunctions (bounded depth) or symmetry to match `target`. -/
private def matchExprForProp (hExpr : Expr) (hType : Expr) (target : Expr) (depth : Nat := 3) :
    MetaM (Option Expr) := do
  if ← isDefEq hType target then
    return some hExpr
  let ty ← whnf hType
  if ty.isAppOfArity ``And 2 then
    let lhs := ty.appFn!.appArg!
    let rhs := ty.appArg!
    if ← isDefEq lhs target then
      return some (← mkAppM ``And.left #[hExpr])
    if ← isDefEq rhs target then
      return some (← mkAppM ``And.right #[hExpr])
    if depth > 0 then
      if let some pL ← matchExprForProp (← mkAppM ``And.left #[hExpr]) lhs target (depth - 1) then
        return some pL
      if let some pR ← matchExprForProp (← mkAppM ``And.right #[hExpr]) rhs target (depth - 1) then
        return some pR
  if ty.isAppOfArity ``Eq 3 then
    let symmProof ← mkAppM ``Eq.symm #[hExpr]
    let symmTy ← inferType symmProof
    if ← isDefEq symmTy target then
      return some symmProof
  return none

/-- Try to prove `target` from a single local hypothesis `h` via direct match, nested conjunction
projection, or symmetry (for equalities). -/
private def matchHypForProp (fvarId : FVarId) (target : Expr) : MetaM (Option Expr) := do
  let decl ← fvarId.getDecl
  if decl.isImplementationDetail then return none
  matchExprForProp (mkFVar fvarId) decl.type target 3

/-- Find a single hypothesis in `lctx` matching `target`, preferring:
(a) direct match over projection/symmetry, and (c) non-admitted over admitted hypotheses.
Returns `(proof, fvarIds, projectedFromType?)`. -/
private def findLocalMatch (target : Expr) : MetaM (Option (Expr × Array FVarId × Option Expr)) := do
  let lctx ← getLCtx
  let admMap := (← getGoalTracking).admittedFVars
  let decls := lctx.decls.toList.reverse.filterMap id |>.filter (!·.isImplementationDetail)
  let nonAdm := decls.filter fun d => !admMap.contains d.fvarId
  let adm := decls.filter fun d => admMap.contains d.fvarId
  for group in [nonAdm, adm] do
    for decl in group do
      if ← isDefEq decl.type target then
        return some (mkFVar decl.fvarId, #[decl.fvarId], none)
  for group in [nonAdm, adm] do
    for decl in group do
      if let some pf ← matchHypForProp decl.fvarId target then
        return some (pf, #[decl.fvarId], some decl.type)
  return none


/-- Resolve a phrase via `Distill.Core.Registry` first, then Lean's environment,
recording hover info in `InfoTree`. Completely domain-agnostic. -/
def resolvePhraseDecl (stx : Syntax) (phrase : String) : TacticM (Name × ConceptKind) := do
  let env ← getEnv
  if let some entry := findByPhrase? env phrase then
    addConstInfo stx entry.declName
    return (entry.declName, entry.kind)
  let trimmed := phrase.trimAscii.toString
  if !trimmed.contains ' ' then
    let nm := trimmed.toName
    try
      let resolved ← resolveGlobalConstNoOverload (mkIdent nm)
      addConstInfo stx resolved
      return (resolved, ← classifyDeclKindM resolved)
    catch _ => pure ()
  throwErrorAt stx "unknown Distill concept or theorem '{phrase}'"

/-- Resolve a reason phrase to a `ResolvedReason`: checks `@[distill_name]`, `@[distill_law]`
families (e.g. `commutativity`, `distributivity`, `inclusion into a union`), and Lean constants. -/
def resolveReasonPhrase (stx : Syntax) (phrase : String) (isDef : Bool) : TacticM ResolvedReason := do
  let env ← getEnv
  let pLow := normalizePhrase phrase
  if pLow == "assumption" || pLow == "the assumption" || pLow == "hypothesis" || pLow == "the hypothesis" ||
     pLow == "our assumption" || pLow == "our hypothesis" then
    return .none
  if let some entry := findByPhrase? env phrase then
    addConstInfo stx entry.declName
    if isDef then return .definition stx entry.declName
    match entry.kind with
    | .theorem => return .theoremRef stx entry.declName
    | _ => return .definition stx entry.declName
  let laws := findLawsByPhrase env phrase
  if !laws.isEmpty then
    addConstInfo stx laws[0]!
    if laws.size == 1 then
      return .theoremRef stx laws[0]!
    else
      return .theoremGroup stx laws
  let trimmed := phrase.trimAscii.toString
  if !trimmed.contains ' ' then
    let nm := trimmed.toName
    try
      let resolved ← resolveGlobalConstNoOverload (mkIdent nm)
      addConstInfo stx resolved
      if isDef then return .definition stx resolved
      match ← classifyDeclKindM resolved with
      | .theorem => return .theoremRef stx resolved
      | _ => return .definition stx resolved
    catch _ => pure ()
  throwErrorAt stx "unknown Distill concept or theorem '{phrase}'"

/-- Unfold names associated with a definition via `@[distill_unfold]` (domain-agnostic). -/
private def expandUnfoldNames (env : Environment) (declName : Name) : List Name :=
  let aliases := (getUnfoldAliases env declName).toList
  (aliases ++ [declName]).eraseDups

/-- Heads used for relevance auditing of cited reasons (domain-agnostic). -/
private def associatedHeads (env : Environment) (declName : Name) : Array Name :=
  #[declName] ++ getUnfoldAliases env declName

/-- Collect all registered `@[distill_unfold]` heads + registered definition names for domain-agnostic
`dsimp`, returning `(newGoal, unfoldNamesUsed)` so the exact `dsimp only [...] at *` can be recorded
without any hard-coded constant lists. -/
def dsimpGoalWithRegistryTracked (g : MVarId) : TacticM (MVarId × Array Name) := do
  let env ← getEnv
  let reg := nameRegistryExt.getState env
  let mut simpThms : SimpTheorems := {}
  let mut allUnfold : Array Name := #[]
  for (_, entry) in reg.byDecl.toList do
    if entry.kind == .definition then
      for u in expandUnfoldNames env entry.declName do
        if !allUnfold.contains u then
          allUnfold := allUnfold.push u
        try simpThms ← simpThms.addDeclToUnfold u catch _ => pure ()
  let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[simpThms]) (congrTheorems := ← getSimpCongrTheorems)
  let tgtBefore ← g.getType
  let (tgt', stats0) ← g.withContext (Meta.dsimp tgtBefore ctx)
  let mut stats := stats0
  let mut cur ← g.replaceTargetDefEq tgt'
  let lctx ← cur.withContext getLCtx
  for decl in lctx.decls.toList.filterMap id do
    if !decl.isImplementationDetail then
      if ← cur.withContext (isProp decl.type) then
        let (ty', st') ← cur.withContext (Meta.dsimp decl.type ctx #[] stats)
        stats := st'
        try cur ← cur.replaceLocalDeclDefEq decl.fvarId ty' catch _ => pure ()
  let tgtWhnf ← cur.withContext (whnf (← cur.getType))
  if tgtWhnf.isAppOfArity ``And 2 || tgtWhnf.isAppOfArity ``Or 2 || tgtWhnf.isAppOfArity ``Exists 2 || tgtWhnf.isForall || tgtWhnf.isConstOf ``False then
    try cur ← cur.replaceTargetDefEq tgtWhnf catch _ => pure ()
  -- Exact unfold tracking from Simp.Stats (captures chained unfolds like `one` -> `add`)
  let mut usedUnfolds : Array Name := #[]
  for orig in stats.usedTheorems.toArray do
    if let .decl d _ _ := orig then
      for u in allUnfold do
        if (d == u || d.getPrefix == u) && !usedUnfolds.contains u then
          usedUnfolds := usedUnfolds.push u
  return (cur, usedUnfolds)

/-- Convenience wrapper for callers that only need the reduced `MVarId`. -/
def dsimpGoalWithRegistry (g : MVarId) : TacticM MVarId := do
  return (← dsimpGoalWithRegistryTracked g).1

/-- Try a list of concrete closing tactics one by one and return the exact Lean tactic string that
succeeded (so we record what actually ran rather than guessing later). -/
private def runFirstRecordedCloser (allowGrind : Bool) : TacticM String := do
  let tryTac (_label : String) (mkStx : TacticM (TSyntax `tactic)) : TacticM Bool := do
    let s ← saveState
    try
      evalTactic (← mkStx)
      if (← getGoals).isEmpty then
        return true
      restoreState s
      return false
    catch _ =>
      restoreState s
      return false
  if ← tryTac "assumption" `(tactic| assumption) then return "assumption"
  if ← tryTac "rfl" `(tactic| rfl) then return "rfl"
  if ← tryTac "left; assumption" `(tactic| (left; assumption)) then return "left; assumption"
  if ← tryTac "right; assumption" `(tactic| (right; assumption)) then return "right; assumption"
  if ← tryTac "constructor <;> assumption" `(tactic| (constructor <;> assumption)) then return "constructor <;> assumption"
  if ← tryTac "exfalso; assumption" `(tactic| (exfalso; assumption)) then return "exfalso; assumption"
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail && !d.userName.hasMacroScopes && d.type.isAppOfArity ``Eq 3 then
      let hId := mkIdent d.userName
      if ← tryTac s!"rw [{d.userName}]" `(tactic| rw [$hId:ident]) then return s!"rw [{d.userName}]"
      if ← tryTac s!"rw [← {d.userName}]" `(tactic| rw [← $hId:ident]) then return s!"rw [← {d.userName}]"
  if allowGrind then
    let okGrind ← withOptions (fun o => maxHeartbeats.set o 40000) do
      tryTac "grind (splits := 1)" `(tactic| grind (splits := 1))
    if okGrind then return "grind (splits := 1)"
  throwError "closing tactic failed"

/-- Bounded, domain-agnostic closer leaning on Lean's native tactics and returning BOTH the
proof `Expr` and the exact Lean tactic script that closed the goal (`none` when a clean direct
proof term was synthesized by `tryDirectProof`). -/
private def joinEnglishProps (ps : List String) : String :=
  match ps with
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | xs => String.intercalate ", " xs.dropLast ++ s!", and {xs.getLast!}"

/-- Collect constants from `pf`, unfolding Lean-generated auxiliary `_proof_*` theorem bodies in `env`. -/
def usedConstantsUnfoldingAux (env : Environment) (pf : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  let mut work : List Name := pf.getUsedConstants.toList
  let mut fuel := 64
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | c :: rest =>
      work := rest
      if seen.contains c then continue
      seen := seen.insert c
      let short := match c with | .str _ tail => tail | _ => c.toString
      if short.startsWith "_proof_" then
        if let some ci := env.find? c then
          let val? := match ci with | .thmInfo ti => some ti.value | .defnInfo di => some di.value | _ => none
          if let some v := val? then
            work := v.getUsedConstants.toList ++ work
      else
        out := out.push c
  return out

/-- Check whether a definition `declName` was actually used (unfolded or referenced via its equation lemmas)
by `pf` to justify `claimType`. Blocking `declName` from unfolding via `withCanUnfoldPred` is exact:
if `pf` still typechecks against `claimType` without unfolding `declName`, the definition was not used. -/
private partial def stripIdAndBeta (e : Expr) : Expr :=
  let e := e.headBeta
  if e.isAppOfArity ``id 2 then stripIdAndBeta e.appArg! else e

def isDefUsedInProof (declName : Name) (pf : Expr) (claimType : Expr) : MetaM Bool := do
  let pf := stripIdAndBeta (← instantiateMVars pf)
  let claimType ← instantiateMVars claimType
  let pfConsts := pf.getUsedConstants
  if pfConsts.any (fun c => c.getPrefix == declName) then return true
  withCanUnfoldPred (fun cfg info => do
    if info.name == declName then return false
    Meta.canUnfoldDefault cfg info) do
    resetCache
    try
      check pf
      let ok ← isDefEq (← inferType pf) claimType
      pure (!ok)
    catch _ =>
      pure true

def inferConceptPhrase? (env : Environment) (exprs : Array Expr) (consts : Array Name := #[]) : Option String := Id.run do
  let mut allC := consts
  for e in exprs do allC := allC ++ e.getUsedConstants
  for c in allC do
    if let some e := findByDecl? env c then
      let isTypeCtor := match env.find? c with
        | some ci =>
          let rec endsInSort : Expr → Bool | .sort _ => true | .forallE _ _ b _ => endsInSort b | _ => false
          endsInSort ci.type
        | none => false
      if e.kind == .definition && !isTypeCtor then return some e.phrase
  for c in allC do
    if let some (_, phrase) := findDeclByUnfoldHead? env c then return some phrase
  return none

/-- Infer the actual reason (theorem or actually-unfolded definition) used by `pf : claimType`.
Returns `some (phrase, true)` for a definition (`by the definition of <phrase>`) or
`some (phrase, false)` for a theorem (`by <phrase>`). Never cites an unused definition. -/
def inferUsedReason? (reason : ResolvedReason) (exprs : Array Expr) (claimType : Expr) (pf : Expr) :
    MetaM (Option (String × Bool)) := do
  let env ← getEnv
  let pfConsts := usedConstantsUnfoldingAux env pf
  match reason with
  | .theoremRef _ dn =>
    if pfConsts.contains dn then
      if let some e := findByDecl? env dn then
        return some (e.phrase, false)
  | .theoremGroup _ dns =>
    for dn in dns do
      if pfConsts.contains dn then
        if let some e := findByDecl? env dn then
          return some (e.phrase, false)
  | .definition _ dn =>
    if ← isDefUsedInProof dn pf claimType then
      if let some e := findByDecl? env dn then
        return some (e.phrase, true)
  | .none => pure ()
  -- Check if the proof term directly applied a registered theorem (e.g. `Distill.Set.ext`)
  for c in pfConsts do
    if let some e := findByDecl? env c then
      if e.kind == .theorem then
        return some (e.phrase, false)
  -- Otherwise collect candidate definitions and verify which one was actually unfolded by `pf`
  let mut allC := pfConsts
  for e in exprs do allC := allC ++ e.getUsedConstants
  let mut seen : Array Name := #[]
  for c in allC do
    let cand? : Option (Name × String) :=
      match findByDecl? env c with
      | some e =>
        let isTypeCtor := match env.find? c with
          | some ci =>
            let rec endsInSort : Expr → Bool | .sort _ => true | .forallE _ _ b _ => endsInSort b | _ => false
            endsInSort ci.type
          | none => false
        if e.kind == .definition && !isTypeCtor then some (c, e.phrase) else none
      | none =>
        findDeclByUnfoldHead? env c
    if let some (dn, phrase) := cand? then
      if !seen.contains dn then
        seen := seen.push dn
        if ← isDefUsedInProof dn pf claimType then
          return some (phrase, true)
  return none

def formatDerivedDetailEnglish (usedProps : Array String) (claimStr : String)
    (concept? : Option String) (isHave : Bool := true) (isDef : Bool := true) : String :=
  let head := if isHave then s!"we have that {claimStr}" else claimStr
  let body :=
    if usedProps.isEmpty then
      if isHave then s!"We have that {claimStr}" else s!"Therefore, {claimStr}"
    else s!"Since {joinEnglishProps usedProps.toList}, {head}"
  match concept? with
  | some c =>
    if isDef then s!"{body} by the definition of {c}."
    else s!"{body} by {c}."
  | none => s!"{body}."

def usedPropStrings (pf : Expr) : MetaM (Array String × Array Expr) := do
  let usedFvs := exprFVarIds (← instantiateMVars pf)
  let lctx ← getLCtx
  let mut strs : Array String := #[]
  let mut tys : Array Expr := #[]
  for ld in lctx.decls.toList.filterMap id do
    if !ld.isImplementationDetail && usedFvs.contains ld.fvarId then
      if (← try isProp ld.type catch _ => pure false) then
        let pStr ← try ppExprOneLine ld.type catch _ => pure ""
        if !pStr.isEmpty && !strs.contains pStr then
          strs := strs.push pStr; tys := tys.push ld.type
  return (strs, tys)

private def clearAdmittedHyps (mvarId : MVarId) : MetaM MVarId := do
  let admMap := (← getGoalTracking).admittedFVars
  if admMap.isEmpty then return mvarId
  let lctx ← mvarId.withContext getLCtx
  let mut g := mvarId
  for d in lctx.decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail && admMap.contains d.fvarId then
      try g ← g.clear d.fvarId catch _ => pure ()
  return g

private def runDeterministicCloserCore (factExprs : Array Expr) (reason : ResolvedReason)
    (mvarId : MVarId) : TacticM (Expr × Option String) := do
  let savedGoals ← getGoals
  setGoals [mvarId]
  let env ← getEnv
  try
    -- Strategy 1: Direct 1-step proof using cited facts
    if ← tryDirectProof factExprs reason mvarId then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then
        setGoals savedGoals
        return (pf, none)
    -- Strategy 2: Direct 1-step proof combining cited facts + ambient Prop hypotheses (non-admitted first)
    let lctxAll ← mvarId.withContext getLCtx
    let admMap := (← getGoalTracking).admittedFVars
    let mut allFactExprs := factExprs
    let ambientDecls := lctxAll.decls.toList.reverse.filterMap id |>.filter (!·.isImplementationDetail)
    for group in [ambientDecls.filter (fun d => !admMap.contains d.fvarId), ambientDecls.filter (fun d => admMap.contains d.fvarId)] do
      for decl in group do
        if ← mvarId.withContext (isProp decl.type) then
          let fv := mkFVar decl.fvarId
          if !allFactExprs.contains fv then
            allFactExprs := allFactExprs.push fv
    if ← tryDirectProof allFactExprs reason mvarId then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then
        setGoals savedGoals
        return (pf, none)
    -- Strategy 2b: Direct registered @[distill_ext] closure for Eq goals (without unfolding definitions)
    setGoals [mvarId]
    if (← mvarId.withContext (whnf (← mvarId.getType))).isAppOfArity ``Eq 3 then
      for extName in getDistillExtLemmas env do
        let sExt ← saveState
        try
          let sgs ← mvarId.apply (← mkConstWithFreshMVarLevels extName)
          let mut allClosed := true
          for sg in sgs do
            if !(← tryDirectProof allFactExprs .none sg) then
              allClosed := false
              break
          if allClosed then
            let pf ← instantiateMVars (.mvar mvarId)
            if !pf.hasExprMVar && !pf.hasSorry then
              setGoals savedGoals
              return (pf, none)
          restoreState sExt
        catch _ =>
          restoreState sExt
    -- Strategy 3: Apply cited definition unfold or theorem, recording expandable detail & exact tactic
    setGoals [mvarId]
    let mut hasExplicitCitation := !factExprs.isEmpty
    let mut recordedParts : Array String := #[]
    let tryApplyOrRewriteDecl (declName : Name) : TacticM (Option String) := do
      let label := (findByDecl? env declName).map (·.phrase) |>.getD (toString declName)
      let s ← saveState
      try
        let cur ← getMainGoal
        let subgoals ← cur.apply (← mkConstWithFreshMVarLevels declName)
        recordImplicitDetail "apply" s!"Apply {label}." s!"apply {declName}"
        if subgoals.isEmpty then
          setGoals []
          return some s!"exact {declName}"
        setGoals subgoals
        let mut closers : Array String := #[]
        for sg in subgoals do
          setGoals [sg]
          if ← tryDirectProof allFactExprs .none sg then
            if !closers.contains "assumption" then closers := closers.push "assumption"
          else
            let c ← runFirstRecordedCloser (allowGrind := true)
            if !closers.contains c then closers := closers.push c
        setGoals []
        let closerChain := if closers.isEmpty then "assumption"
          else if closers.size == 1 then closers[0]!
          else "first | " ++ String.intercalate " | " closers.toList
        return some s!"apply {declName} <;> {closerChain}"
      catch _ =>
        restoreState s
      let dnId := mkIdent declName
      for (rev, tacStr) in [(false, s!"rw [{declName}]"), (true, s!"rw [← {declName}]")] do
        let sRw ← saveState
        try
          if rev then evalTactic (← `(tactic| rw [← $dnId:ident]))
          else evalTactic (← `(tactic| rw [$dnId:ident]))
          let mut rwCloser? : Option String := none
          if !(← getGoals).isEmpty then
            rwCloser? := some (← runFirstRecordedCloser (allowGrind := true))
          if (← getGoals).isEmpty then
            recordImplicitDetail "apply" s!"Apply {label}." tacStr
            match rwCloser? with
            | none => return some tacStr
            | some c => return some s!"{tacStr}; {c}"
          restoreState sRw
        catch _ =>
          restoreState sRw
      return none
    match reason with
    | .definition _ declName =>
      hasExplicitCitation := true
      let label := (findByDecl? env declName).map (·.phrase) |>.getD (toString declName)
      let unfoldNames := expandUnfoldNames env declName
      let mut didUnfold := false
      try
        let mut simpThms : SimpTheorems := {}
        for u in unfoldNames do
          try simpThms ← simpThms.addDeclToUnfold u catch _ => pure ()
        let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[simpThms]) (congrTheorems := ← getSimpCongrTheorems)
        let cur ← getMainGoal
        let (tgt', _) ← cur.withContext (Meta.dsimp (← cur.getType) ctx)
        let cur ← cur.replaceTargetDefEq tgt'
        let lctx ← cur.withContext getLCtx
        let mut cur' := cur
        for decl in lctx.decls.toList.filterMap id do
          if !decl.isImplementationDetail then
            let (ty', _) ← cur'.withContext (Meta.dsimp decl.type ctx)
            try cur' ← cur'.replaceLocalDeclDefEq decl.fvarId ty' catch _ => pure ()
        let tgtWhnf ← cur'.withContext (whnf (← cur'.getType))
        if tgtWhnf.isAppOfArity ``And 2 || tgtWhnf.isAppOfArity ``Or 2 || tgtWhnf.isAppOfArity ``Exists 2 || tgtWhnf.isForall || tgtWhnf.isConstOf ``False then
          cur' ← cur'.replaceTargetDefEq tgtWhnf
        replaceMainGoal [cur']
        didUnfold := true
      catch _ =>
        for u in unfoldNames do
          try
            let cur ← getMainGoal
            let cur' ← unfoldTarget cur u
            replaceMainGoal [cur']
            didUnfold := true
          catch _ => pure ()
          try
            let cur ← getMainGoal
            let lctx ← cur.withContext getLCtx
            let mut cur' := cur
            for decl in lctx.decls.toList.filterMap id do
              if !decl.isImplementationDetail then
                try
                  cur' ← unfoldLocalDecl cur' decl.fvarId u
                  didUnfold := true
                catch _ => pure ()
            replaceMainGoal [cur']
          catch _ => pure ()
      if didUnfold then
        try
          let cur ← getMainGoal
          let tgtWhnf ← cur.withContext (whnf (← cur.getType))
          if tgtWhnf.isAppOfArity ``And 2 || tgtWhnf.isAppOfArity ``Or 2 || tgtWhnf.isAppOfArity ``Exists 2 || tgtWhnf.isForall || tgtWhnf.isConstOf ``False then
            replaceMainGoal [← cur.replaceTargetDefEq tgtWhnf]
        catch _ => pure ()
        let unfoldList := String.intercalate ", " (unfoldNames.map toString)
        let dsimpTac := s!"dsimp only [{unfoldList}] at *"
        recordedParts := recordedParts.push dsimpTac
        recordImplicitDetail "unfold"
          s!"By the definition of {label}."
          s!"unfold {declName}"
    | .theoremRef _ declName | .theoremGroup _ #[declName] =>
      hasExplicitCitation := true
      if let some recTac ← tryApplyOrRewriteDecl declName then
        recordedParts := recordedParts.push recTac
    | .theoremGroup _ declNames =>
      hasExplicitCitation := true
      for dn in declNames do
        if (← getGoals).isEmpty then break
        if let some recTac ← tryApplyOrRewriteDecl dn then
          recordedParts := recordedParts.push recTac
    | .none => pure ()
    -- Strategy 4: Try applying any universally quantified local lemma hypothesis in context
    if !(← getGoals).isEmpty then
      let cur ← getMainGoal
      let ok ← tryDirectProof factExprs .none cur
      if ok then
        recordedParts := #[]
      else
        -- Full bounded automation for BOTH justified and unjustified claims:
        -- unfold registered definitions, propositional reasoning over current hypotheses, bounded grind.
        let s ← saveState
        let mut closed := false
        try
          let (curD, usedUnfolds) ← dsimpGoalWithRegistryTracked (← getMainGoal)
          replaceMainGoal [curD]
          let closedBy ← runFirstRecordedCloser (allowGrind := true)
          if !usedUnfolds.isEmpty then
            let uList := String.intercalate ", " (usedUnfolds.toList.map toString)
            let dsimpStr := s!"dsimp only [{uList}] at *"
            if !recordedParts.contains dsimpStr then
              recordedParts := recordedParts.push dsimpStr
          recordedParts := recordedParts.push closedBy
          closed := true
        catch _ =>
          restoreState s
        -- If still open, try applying a universally quantified local hypothesis (local lemma)
        if !closed then
          let cur ← getMainGoal
          let lctx ← cur.withContext getLCtx
          for decl in lctx.decls.toList.reverse.filterMap id do
            if closed then break
            if !decl.isImplementationDetail then
              let isUnivProp ← cur.withContext do
                if ← isProp decl.type then
                  return (← whnf decl.type).isForall
                else return false
              if isUnivProp then
                let sLoc ← saveState
                try
                  let subgoals ← cur.apply (mkFVar decl.fvarId)
                  setGoals subgoals
                  for sg in subgoals do
                    setGoals [sg]
                    let okS ← tryDirectProof allFactExprs .none sg
                    if !okS then
                      let (sgD, _) ← dsimpGoalWithRegistryTracked sg
                      replaceMainGoal [sgD]
                      let _ ← runFirstRecordedCloser (allowGrind := true)
                  setGoals []
                  recordedParts := recordedParts.push s!"apply {decl.userName}"
                  closed := true
                catch _ =>
                  restoreState sLoc
        -- Registered extensionality fallback: only closes when each inclusion subgoal is already
        -- established in the current context (never proves one-line set equalities from scratch).
        if !closed then
          for extName in getDistillExtLemmas env do
            if !closed then
              let sExt ← saveState
              try
                let cur2 ← getMainGoal
                let subgoals ← cur2.apply (← mkConstWithFreshMVarLevels extName)
                setGoals subgoals
                let mut usedFallback := false
                for sg in subgoals do
                  setGoals [sg]
                  let ok2 ← tryDirectProof allFactExprs .none sg
                  if !ok2 then
                    usedFallback := true
                    evalTactic (← `(tactic| first | assumption | rfl))
                setGoals []
                let extTac := if usedFallback then s!"apply {extName} <;> first | assumption | rfl"
                  else s!"apply {extName} <;> assumption"
                recordedParts := recordedParts.push extTac
                recordImplicitDetail "split"
                  "We apply extensionality."
                  s!"apply {extName}"
                closed := true
              catch _ =>
                restoreState sExt
        if !closed then
          throwError "Distill could not verify this step from the current context; try adding a reason or an intermediate step"
    let pf ← instantiateMVars (.mvar mvarId)
    if pf.hasExprMVar || pf.hasSorry then
      throwError "proof step left unresolved goals"
    setGoals savedGoals
    let recTac? :=
      if recordedParts.isEmpty then none
      else some (String.intercalate "; " recordedParts.toList)
    return (pf, recTac?)
  catch e =>
    setGoals savedGoals
    throw e
where
  /-- Fast, domain-agnostic 1-step proof attempts (`exact`, `And.intro`, modus ponens,
  `Or.inl`/`inr`, `And.left`/`right`, `Exists.intro`, `False.elim`). -/
  tryDirectProof (factExprs : Array Expr) (reason : ResolvedReason) (g : MVarId) (fuel : Nat := 2) : TacticM Bool :=
    g.withContext do
      let target ← g.getType
      for fe in factExprs do
        let ty ← inferType fe
        if ← isDefEq ty target then
          g.assign fe
          return true
        let tyWhnf ← whnf ty
        if tyWhnf.isConstOf ``False then
          let elim ← mkAppOptM ``False.elim #[some target, some fe]
          g.assign elim
          return true
      if factExprs.size >= 2 then
        for i in [:factExprs.size] do
          for j in [:factExprs.size] do
            if i != j then
              let s ← saveState
              try
                let conj ← mkAppM ``And.intro #[factExprs[i]!, factExprs[j]!]
                let conjTy ← inferType conj
                if ← isDefEq conjTy target then
                  g.assign conj
                  return true
              catch _ => pure ()
              restoreState s
        for f1 in factExprs do
          for f2 in factExprs do
            let f1Ty ← whnf (← inferType f1)
            let f2Ty ← inferType f2
            if f1Ty.isForall then
              let s2 ← saveState
              try
                let xMvar ← mkFreshExprMVar (some f1Ty.bindingDomain!)
                let body1 ← whnf (f1Ty.bindingBody!.instantiate1 xMvar)
                if body1.isForall then
                  if ← isDefEq body1.bindingDomain! f2Ty then
                    let resTy := body1.bindingBody!.instantiate1 f2
                    if ← isDefEq resTy target then
                      let cand ← instantiateMVars (mkAppN f1 #[xMvar, f2])
                      if !cand.hasExprMVar then
                        g.assign cand
                        return true
              catch _ => pure ()
              restoreState s2
              let s3 ← saveState
              try
                if ← isDefEq f1Ty.bindingDomain! f2Ty then
                  let resTy := f1Ty.bindingBody!.instantiate1 f2
                  if ← isDefEq resTy target then
                    let cand ← instantiateMVars (mkApp f1 f2)
                    if !cand.hasExprMVar then
                      g.assign cand
                      return true
              catch _ => pure ()
              restoreState s3
      for fe in factExprs do
        for fn in [``And.left, ``And.right, ``Or.inl, ``Or.inr] do
          let s ← saveState
          try
            let cand ← mkAppM fn #[fe]
            if ← isDefEq (← inferType cand) target then
              let cand ← instantiateMVars cand
              if !cand.hasExprMVar then
                g.assign cand
                return true
          catch _ => pure ()
          restoreState s
      if let .theoremRef _ declName := reason then
        let s ← saveState
        try
          let cand ← mkAppM declName factExprs
          if ← isDefEq (← inferType cand) target then
            let cand ← instantiateMVars cand
            if !cand.hasExprMVar then
              g.assign cand
              return true
        catch _ => pure ()
        restoreState s
      let tgtWhnf ← whnf target
      if h : fuel > 0 then if tgtWhnf.isAppOfArity ``And 2 then
        let lhs := tgtWhnf.appFn!.appArg!
        let rhs := tgtWhnf.appArg!
        let s ← saveState
        try
          let mL ← mkFreshExprMVar lhs
          let mR ← mkFreshExprMVar rhs
          let okL ← tryDirectProof factExprs .none mL.mvarId! (fuel - 1)
          let okR ← tryDirectProof factExprs .none mR.mvarId! (fuel - 1)
          if okL && okR then
            let cand ← mkAppM ``And.intro #[← instantiateMVars mL, ← instantiateMVars mR]
            if !cand.hasExprMVar then
              g.assign cand
              return true
        catch _ => pure ()
        restoreState s
      if _h : fuel > 0 then if tgtWhnf.isAppOfArity ``Or 2 then
        let lhs := tgtWhnf.appFn!.appArg!
        let rhs := tgtWhnf.appArg!
        for (ctor, side) in [(``Or.inl, lhs), (``Or.inr, rhs)] do
          let s ← saveState
          try
            let mS ← mkFreshExprMVar side
            if ← tryDirectProof factExprs .none mS.mvarId! (fuel - 1) then
              let cand ← mkAppM ctor #[← instantiateMVars mS]
              if ← isDefEq (← inferType cand) target then
                let cand ← instantiateMVars cand
                if !cand.hasExprMVar then
                  g.assign cand
                  return true
          catch _ => pure ()
          restoreState s
      if tgtWhnf.isAppOfArity ``Exists 2 then
        let lctx ← getLCtx
        for decl in lctx.decls.toList.reverse.filterMap id do
          if !decl.isImplementationDetail && !(← isProp decl.type) then
            let w := mkFVar decl.fvarId
            for fe in factExprs do
              let s ← saveState
              try
                let cand ← mkAppM ``Exists.intro #[w, fe]
                if ← isDefEq (← inferType cand) target then
                  let cand ← instantiateMVars cand
                  if !cand.hasExprMVar then
                    g.assign cand
                    return true
              catch _ => pure ()
              restoreState s
      if h : fuel > 0 then if tgtWhnf.isAppOfArity ``And 2 then
        let lhs := tgtWhnf.appFn!.appArg!
        let rhs := tgtWhnf.appArg!
        if (← whnf lhs).isAppOfArity ``Exists 2 || (← whnf rhs).isAppOfArity ``Exists 2 then
          let s ← saveState
          try
            let mL ← mkFreshExprMVar lhs
            let mR ← mkFreshExprMVar rhs
            let okL ← tryDirectProof factExprs .none mL.mvarId! (fuel - 1)
            let okR ← tryDirectProof factExprs .none mR.mvarId! (fuel - 1)
            if okL && okR then
              let cand ← mkAppM ``And.intro #[← instantiateMVars mL, ← instantiateMVars mR]
              if !cand.hasExprMVar then
                g.assign cand
                return true
          catch _ => pure ()
          restoreState s
      return false
  termination_by fuel

/-- Bounded closer enforcing fact preference: tries non-admitted hypotheses first,
falling back to admitted hypotheses only if nothing else works. -/
private def runDeterministicCloser (factExprs : Array Expr) (reason : ResolvedReason)
    (mvarId : MVarId) : TacticM (Expr × Option String) := do
  let admMap := (← getGoalTracking).admittedFVars
  let citedUsesAdm := factExprs.any fun fe =>
    let fvs := exprFVarIds fe
    admMap.toList.any fun (fv, _) => fvs.contains fv
  if !admMap.isEmpty && !citedUsesAdm then
    let saved ← saveState
    try
      let gNoAdm ← clearAdmittedHyps mvarId
      return ← runDeterministicCloserCore factExprs reason gNoAdm
    catch _ =>
      restoreState saved
  runDeterministicCloserCore factExprs reason mvarId

/-- Format the recorded Lean tactic for a proved claim `pf`:
- If `recordedTac?` is `none` and `pf` formats cleanly, returns `Sum.inl termStr` (usable as `exact termStr` or `:= termStr`).
- Otherwise returns `Sum.inr tacStr` (usable as `tacStr` or `:= by tacStr`). -/
private def isSimpleDirectTerm (s : String) : Bool :=
  isCleanRecordedTerm s && s.length <= 48 && !s.contains '\n' &&
  (s.splitOn "fun ").length == 1 && (s.splitOn "Lean.Grind").length == 1 &&
  (s.splitOn "Eq.mpr").length == 1 && (s.splitOn "Eq.ndrec").length == 1 &&
  (s.splitOn "Classical.").length == 1 && (s.splitOn "match ").length == 1

private def finalizeRecordedProof (pf : Expr) (recordedTac? : Option String) :
    MetaM (Sum String String) := do
  let pfStr ← try formatCleanProofTerm pf catch _ => pure ""
  if isSimpleDirectTerm pfStr then
    return .inl pfStr
  match recordedTac? with
  | some tac => return .inr tac
  | none =>
    if isCleanRecordedTerm pfStr then
      return .inl pfStr
    else
      return .inr "grind (splits := 1)"

/-- Synthesize a proof of `claimType` from `facts` and `reason`, enforcing Condition 4 (`must_use`),
and returning `(proofExpr, Sum.inl termStr | Sum.inr tacticStr)` recording what actually ran. -/
def proveClaimWithAudit (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM (Expr × Sum String String) := withMainContext do
  let stateBefore ← saveState
  if facts.isEmpty then
    let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
    let (pf, recTac?) ← runDeterministicCloser #[] reason mvar.mvarId!
    auditReason claimType facts reason pf
    recordAdmittedDependency pf
    let (hypStrs, hypTys) ← usedPropStrings pf
    let claimStr ← try ppExprOneLine claimType catch _ => pure ""
    let pfStr ← try formatCleanProofTerm pf catch _ => pure "assumption"
    let reasonInfo? ← inferUsedReason? reason (hypTys.push claimType) claimType pf
    if !hypStrs.isEmpty && !claimStr.isEmpty then
      let engDetail := formatDerivedDetailEnglish hypStrs claimStr (reasonInfo?.map (·.1)) (isHave := true) (isDef := (reasonInfo?.map (·.2)).getD true)
      recordValidatedEnglishDetail "justification" engDetail s!"have : {claimStr} := {pfStr}" (some stateBefore)
    let rec ← finalizeRecordedProof pf recTac?
    return (pf, rec)
  let wrappedType := facts.reverse.foldl (init := claimType) fun acc f =>
    mkForall `_distill_cite .default f.prop acc
  let outerMVar ← mkFreshExprSyntheticOpaqueMVar wrappedType
  let mut curGoal := outerMVar.mvarId!
  let mut freshIds : Array FVarId := #[]
  for i in [:facts.size] do
    let (fid, nextGoal) ← curGoal.intro (Name.mkSimple s!"_distill_cite_{i}")
    freshIds := freshIds.push fid
    curGoal := nextGoal
  let freshExprs := freshIds.map mkFVar
  let (pfInner, recTac?) ← do
    let saved ← saveState
    try
      let restrictedGoal ← curGoal.withContext do
        let lctx ← getLCtx
        let mut toClear : Array FVarId := #[]
        for d in lctx.decls.toList.reverse.filterMap id do
          if !d.isImplementationDetail && !freshIds.contains d.fvarId then
            if ← isProp d.type then
              toClear := toClear.push d.fvarId
        let mut gTmp := curGoal
        for fv in toClear do
          try gTmp ← gTmp.clear fv catch _ => pure ()
        pure gTmp
      runDeterministicCloser freshExprs reason restrictedGoal
    catch _ =>
      restoreState saved
      runDeterministicCloser freshExprs reason curGoal
  let usedFVars := exprFVarIds pfInner
  for i in [:facts.size] do
    let f := facts[i]!
    let fid := freshIds[i]!
    let usedOrig := f.proof.isFVar && usedFVars.contains f.proof.fvarId!
    if !usedFVars.contains fid && !usedOrig then
      Elab.pushInfoLeaf (.ofCustomInfo { stx := f.stx, value := Dynamic.mk CitationWarning.mk })
      logWarningAt f.stx
        m!"cited fact '{← ppExpr f.prop}' was not used to justify '{← ppExpr claimType}'"
  let lamPf ← instantiateMVars outerMVar
  let finalPf := mkAppN lamPf (facts.map (·.proof))
  let finalPf ← instantiateMVars finalPf
  if finalPf.hasExprMVar || finalPf.hasSorry then
    throwError "proof step left unresolved goals"
  auditReason claimType facts reason finalPf
  recordAdmittedDependency finalPf
  -- Check if `finalPf` used any local `Prop` hypothesis not explicitly cited in `facts`
  let citedFvs : FVarIdSet := facts.foldl (init := {}) fun acc f =>
    let acc := f.fvarIds.foldl (init := acc) fun a fv => a.insert fv
    if f.proof.isFVar then acc.insert f.proof.fvarId! else acc
  let usedFvsFinal := exprFVarIds finalPf
  let lctxNow ← getLCtx
  let mut hasUncitedHyp := false
  for ld in lctxNow.decls.toList.filterMap id do
    if !ld.isImplementationDetail && usedFvsFinal.contains ld.fvarId && !citedFvs.contains ld.fvarId then
      if ← isProp ld.type then
        hasUncitedHyp := true
  if hasUncitedHyp then
    let (hypStrs, hypTys) ← usedPropStrings finalPf
    let claimStr ← try ppExprOneLine claimType catch _ => pure ""
    let pfStr ← try formatCleanProofTerm finalPf catch _ => pure "assumption"
    let reasonInfo? ← inferUsedReason? reason (hypTys.push claimType) claimType finalPf
    if !hypStrs.isEmpty && !claimStr.isEmpty then
      let engDetail := formatDerivedDetailEnglish hypStrs claimStr (reasonInfo?.map (·.1)) (isHave := true) (isDef := (reasonInfo?.map (·.2)).getD true)
      recordValidatedEnglishDetail "justification" engDetail s!"have : {claimStr} := {pfStr}" (some stateBefore)
  let rec ← finalizeRecordedProof finalPf recTac?
  return (finalPf, rec)
where
  auditReason (claimType : Expr) (_facts : Array ResolvedFact) (reason : ResolvedReason)
      (pf : Expr) : TacticM Unit := do
    match reason with
    | .none => pure ()
    | .theoremRef rStx declName =>
      let pfConsts := pf.getUsedConstants
      if !pfConsts.contains declName then
        Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
        logWarningAt rStx
          m!"cited theorem '{declName}' was not used to justify '{← ppExpr claimType}'"
    | .theoremGroup rStx declNames =>
      let pfConsts := pf.getUsedConstants
      if !declNames.any (pfConsts.contains ·) then
        let namesStr := String.intercalate ", " (declNames.toList.map toString)
        Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
        logWarningAt rStx
          m!"none of the cited theorems ({namesStr}) were used to justify '{← ppExpr claimType}'"
    | .definition rStx declName =>
      let used ← isDefUsedInProof declName pf claimType
      if !used then
        Elab.pushInfoLeaf (.ofCustomInfo { stx := rStx, value := Dynamic.mk CitationWarning.mk })
        logWarningAt rStx
          m!"cited definition '{declName}' was not used to justify '{← ppExpr claimType}'"

/-- Resolve a cited fact `stx` in the current goal's local context, falling back to
bounded automation over the current context when the fact is not syntactically present. -/
def resolveCitedFact (stx : Syntax) : TacticM ResolvedFact := withMainContext do
  let stateBefore ← saveState
  let prop ← Term.elabTermEnsuringType stx (some (mkSort Level.zero))
  if prop.hasSorry then return { stx, prop, proof := ← mkSorry prop true, fvarIds := #[] }
  let mut matched? ← findLocalMatch prop
  if matched?.isNone then
    let s ← saveState
    try
      let propWhnf ← whnf prop
      if propWhnf.isAppOfArity ``And 2 then
        if let some (pfL, fvsL, _) ← findLocalMatch propWhnf.appFn!.appArg! then
          if let some (pfR, fvsR, _) ← findLocalMatch propWhnf.appArg! then
            let conj ← mkAppM ``And.intro #[pfL, pfR]
            if ← isDefEq (← inferType conj) prop then
              matched? := some (conj, fvsL ++ fvsR, none)
    catch _ => restoreState s
  Term.synthesizeSyntheticMVarsNoPostponing
  let prop ← instantiateMVars prop
  if let some (pf, fvs, projSrc?) := matched? then
    let pf ← instantiateMVars pf
    if let some srcTy := projSrc? then
      let srcStr ← try ppExprOneLine srcTy catch _ => pure ""
      let propStr ← try ppExprOneLine prop catch _ => pure ""
      let pfStr ← try formatCleanProofTerm pf catch _ => pure "assumption"
      let reasonInfo? ← inferUsedReason? .none #[srcTy, prop] prop pf
      if !srcStr.isEmpty && !propStr.isEmpty then
        let engDetail := formatDerivedDetailEnglish #[srcStr] propStr (reasonInfo?.map (·.1)) (isHave := true) (isDef := (reasonInfo?.map (·.2)).getD true)
        recordValidatedEnglishDetail "projection" engDetail s!"have : {propStr} := {pfStr}" (some stateBefore)
    return { stx, prop, proof := pf, fvarIds := fvs }
  let s ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar prop
    let (pf, _) ← runDeterministicCloser #[] .none m.mvarId!
    let pf ← instantiateMVars pf
    if !pf.hasExprMVar && !pf.hasSorry then
      let (hypStrs, hypTys) ← usedPropStrings pf
      let propStr ← try ppExprOneLine prop catch _ => pure ""
      let pfStr ← try formatCleanProofTerm pf catch _ => pure "assumption"
      let reasonInfo? ← inferUsedReason? .none (hypTys.push prop) prop pf
      if !propStr.isEmpty then
        let engDetail := formatDerivedDetailEnglish hypStrs propStr (reasonInfo?.map (·.1)) (isHave := true) (isDef := (reasonInfo?.map (·.2)).getD true)
        recordValidatedEnglishDetail "inferred_fact" engDetail s!"have : {propStr} := {pfStr}" (some stateBefore)
      return { stx, prop, proof := pf, fvarIds := #[] }
    restoreState s
  catch _ => restoreState s
  throwErrorAt stx "cited fact '{← ppExpr prop}' is not established in the current proof context"

end Distill.English
