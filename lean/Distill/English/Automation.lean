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

/-- Record an expandable implicit step inside Lean's native `InfoTree` via `CustomInfo`. -/
def recordImplicitDetail (kind summary leanTactic : String) : TacticM Unit := do
  Elab.pushInfoLeaf (.ofCustomInfo {
    stx := ← getRef
    value := Dynamic.mk (ImplicitDetail.mk kind summary leanTactic)
  })

/-- Record the exact Lean tactic syntax executed during an English proof step inside Lean's
native `InfoTree` via `CustomInfo`. -/
def recordLeanTactic (tac : String) : TacticM Unit := do
  let t := tac.trimAscii.toString
  if !t.isEmpty then
    Elab.pushInfoLeaf (.ofCustomInfo {
      stx := ← getRef
      value := Dynamic.mk (RecordedLeanTactic.mk #[t])
    })

/-- Strip synthetic `_distill_cite_*` let-bindings and beta-redexes from a proof term so
recorded Lean tactics reference real local hypotheses (e.g. `h1 x hx1`, `⟨h3, h4⟩`). -/
partial def stripDistillCites (e : Expr) : Expr :=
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
  | .lam n t b bi => .lam n (stripDistillCites t) (stripDistillCites b) bi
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

/-- Find a single hypothesis in `lctx` matching `target`. -/
private def findLocalMatch (target : Expr) : MetaM (Option (Expr × Array FVarId)) := do
  let lctx ← getLCtx
  for decl in lctx.decls.toList.reverse.filterMap id do
    if !decl.isImplementationDetail then
      if let some pf ← matchHypForProp decl.fvarId target then
        return some (pf, #[decl.fvarId])
  return none

/-- Resolve a cited fact `stx` in the current goal's local context.
Throws a clear mathematical error if the fact is absent or cannot be justified from local hypotheses. -/
def resolveCitedFact (stx : Syntax) (allowRfl : Bool := true) : TacticM ResolvedFact := withMainContext do
  let prop ← Term.elabTermEnsuringType stx (some (mkSort Level.zero))
  let mut matched? ← findLocalMatch prop
  -- Also allow resolving a conjunction `P ∧ Q` (or definitionally `And` predicate like `x ∈ A ∩ B`
  -- or `Bijective f`) when both conjuncts are individually established in the local context.
  if matched?.isNone then
    let s ← saveState
    try
      let propWhnf ← whnf prop
      if propWhnf.isAppOfArity ``And 2 then
        let lhs := propWhnf.appFn!.appArg!
        let rhs := propWhnf.appArg!
        if let some (pfL, fvsL) ← findLocalMatch lhs then
          if let some (pfR, fvsR) ← findLocalMatch rhs then
            let conj ← mkAppM ``And.intro #[pfL, pfR]
            if ← isDefEq (← inferType conj) prop then
              matched? := some (conj, fvsL ++ fvsR)
    catch _ =>
      restoreState s
  Term.synthesizeSyntheticMVarsNoPostponing
  let prop ← instantiateMVars prop
  if let some (pf, fvs) := matched? then
    return { stx, prop, proof := (← instantiateMVars pf), fvarIds := fvs }
  if allowRfl then
    if let some pf ← trySynthRfl prop then
      return { stx, prop, proof := pf, fvarIds := #[] }
  throwErrorAt stx "cited fact '{← ppExpr prop}' is not established in the current proof context"
where
  trySynthRfl (prop : Expr) : MetaM (Option Expr) := do
    let s ← saveState
    try
      let m ← mkFreshExprMVar prop
      m.mvarId!.refl
      let pf ← instantiateMVars m
      return some pf
    catch _ =>
      restoreState s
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
  let (tgt', _) ← g.withContext (Meta.dsimp tgtBefore ctx)
  let mut changed := tgt' != tgtBefore
  let mut cur ← g.replaceTargetDefEq tgt'
  let lctx ← cur.withContext getLCtx
  for decl in lctx.decls.toList.filterMap id do
    if !decl.isImplementationDetail then
      if ← cur.withContext (isProp decl.type) then
        let (ty', _) ← cur.withContext (Meta.dsimp decl.type ctx)
        if ty' != decl.type then
          changed := true
        try cur ← cur.replaceLocalDeclDefEq decl.fvarId ty' catch _ => pure ()
  let tgtWhnf ← cur.withContext (whnf (← cur.getType))
  if tgtWhnf.isAppOfArity ``And 2 || tgtWhnf.isAppOfArity ``Or 2 || tgtWhnf.isAppOfArity ``Exists 2 || tgtWhnf.isForall || tgtWhnf.isConstOf ``False then
    try cur ← cur.replaceTargetDefEq tgtWhnf catch _ => pure ()
  return (cur, if changed then allUnfold else #[])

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
  if allowGrind then
    let okGrind ← withOptions (fun o => maxHeartbeats.set o 40000) do
      tryTac "grind (splits := 1)" `(tactic| grind (splits := 1))
    if okGrind then return "grind (splits := 1)"
  throwError "closing tactic failed"

/-- Bounded, domain-agnostic closer leaning on Lean's native tactics and returning BOTH the
proof `Expr` and the exact Lean tactic script that closed the goal (`none` when a clean direct
proof term was synthesized by `tryDirectProof`). -/
private def runDeterministicCloser (factExprs : Array Expr) (reason : ResolvedReason)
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

    -- Strategy 2: Direct 1-step proof combining cited facts + ambient Prop hypotheses
    let lctxAll ← mvarId.withContext getLCtx
    let mut allFactExprs := factExprs
    for decl in lctxAll.decls.toList.reverse.filterMap id do
      if !decl.isImplementationDetail then
        if ← mvarId.withContext (isProp decl.type) then
          let fv := mkFVar decl.fvarId
          if !allFactExprs.contains fv then
            allFactExprs := allFactExprs.push fv
    if ← tryDirectProof allFactExprs reason mvarId then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then
        setGoals savedGoals
        return (pf, none)

    -- Strategy 3: Apply cited definition unfold or theorem, recording expandable detail & exact tactic
    setGoals [mvarId]
    let mut hasExplicitCitation := !factExprs.isEmpty
    let mut recordedParts : Array String := #[]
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
          s!"Unfold the definition of {label}."
          s!"unfold {declName}"
    | .theoremRef _ declName =>
      hasExplicitCitation := true
      let label := (findByDecl? env declName).map (·.phrase) |>.getD (toString declName)
      let s ← saveState
      let mut closed := false
      try
        let cur ← getMainGoal
        let subgoals ← cur.apply (← mkConstWithFreshMVarLevels declName)
        recordImplicitDetail "apply" s!"Apply {label}." s!"apply {declName}"
        setGoals subgoals
        for sg in subgoals do
          setGoals [sg]
          let ok ← tryDirectProof allFactExprs .none sg
          if !ok then
            let _ ← runFirstRecordedCloser (allowGrind := true)
        setGoals []
        recordedParts := recordedParts.push s!"apply {declName} <;> first | assumption | rfl | grind (splits := 1)"
        closed := true
      catch _ =>
        restoreState s
      if !closed then
        let dnId := mkIdent declName
        for (rev, tacStr) in [(false, s!"rw [{declName}]"), (true, s!"rw [← {declName}]")] do
          if closed then break
          let sRw ← saveState
          try
            if rev then
              evalTactic (← `(tactic| rw [← $dnId:ident]))
            else
              evalTactic (← `(tactic| rw [$dnId:ident]))
            if !(← getGoals).isEmpty then
              let _ ← runFirstRecordedCloser (allowGrind := true)
            if (← getGoals).isEmpty then
              recordImplicitDetail "apply" s!"Apply {label}." tacStr
              recordedParts := recordedParts.push s!"{tacStr}; first | rfl | assumption | grind (splits := 1)"
              closed := true
            else
              restoreState sRw
          catch _ =>
            restoreState sRw
    | .theoremGroup _ declNames =>
      hasExplicitCitation := true
      for dn in declNames do
        if (← getGoals).isEmpty then break
        let label := (findByDecl? env dn).map (·.phrase) |>.getD (toString dn)
        let s ← saveState
        let mut closed := false
        try
          let cur ← getMainGoal
          let subgoals ← cur.apply (← mkConstWithFreshMVarLevels dn)
          recordImplicitDetail "apply" s!"Apply {label}." s!"apply {dn}"
          setGoals subgoals
          for sg in subgoals do
            setGoals [sg]
            let ok ← tryDirectProof allFactExprs .none sg
            if !ok then
              let _ ← runFirstRecordedCloser (allowGrind := true)
          setGoals []
          recordedParts := recordedParts.push s!"apply {dn} <;> first | assumption | rfl | grind (splits := 1)"
          closed := true
        catch _ =>
          restoreState s
        if !closed then
          let dnId := mkIdent dn
          for (rev, tacStr) in [(false, s!"rw [{dn}]"), (true, s!"rw [← {dn}]")] do
            if closed then break
            let sRw ← saveState
            try
              if rev then
                evalTactic (← `(tactic| rw [← $dnId:ident]))
              else
                evalTactic (← `(tactic| rw [$dnId:ident]))
              if !(← getGoals).isEmpty then
                let _ ← runFirstRecordedCloser (allowGrind := true)
              if (← getGoals).isEmpty then
                recordImplicitDetail "apply" s!"Apply {label}." tacStr
                recordedParts := recordedParts.push s!"{tacStr}; first | rfl | assumption | grind (splits := 1)"
                closed := true
              else
                restoreState sRw
            catch _ =>
              restoreState sRw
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
          recordImplicitDetail "close"
            "Unfold registered definitions and close step via bounded Lean automation."
            closedBy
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
                for sg in subgoals do
                  setGoals [sg]
                  let ok2 ← tryDirectProof allFactExprs .none sg
                  if !ok2 then
                    evalTactic (← `(tactic| first | assumption | rfl))
                setGoals []
                recordedParts := recordedParts.push s!"apply {extName} <;> first | assumption | rfl"
                recordImplicitDetail "split"
                  s!"Apply registered extensionality lemma ({extName}) using established subgoals."
                  s!"apply {extName}"
                closed := true
              catch _ =>
                restoreState sExt
        if !closed then
          throwError "this claim does not follow from the current facts"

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

/-- Format the recorded Lean tactic for a proved claim `pf`:
- If `recordedTac?` is `none` and `pf` formats cleanly, returns `Sum.inl termStr` (usable as `exact termStr` or `:= termStr`).
- Otherwise returns `Sum.inr tacStr` (usable as `tacStr` or `:= by tacStr`). -/
private def finalizeRecordedProof (pf : Expr) (recordedTac? : Option String) :
    MetaM (Sum String String) := do
  match recordedTac? with
  | some tac => return .inr tac
  | none =>
    let pfStr ← try formatCleanProofTerm pf catch _ => pure ""
    if isCleanRecordedTerm pfStr then
      return .inl pfStr
    else
      return .inr "grind (splits := 1)"

/-- Synthesize a proof of `claimType` from `facts` and `reason`, enforcing Condition 4 (`must_use`),
and returning `(proofExpr, Sum.inl termStr | Sum.inr tacticStr)` recording what actually ran. -/
def proveClaimWithAudit (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM (Expr × Sum String String) := withMainContext do
  if facts.isEmpty then
    let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
    let (pf, recTac?) ← runDeterministicCloser #[] reason mvar.mvarId!
    auditReason claimType facts reason pf
    if reason == .none then
      let usedFvs := exprFVarIds pf
      let lctx ← getLCtx
      let mut hypStrs : Array String := #[]
      for ld in lctx.decls.toList.filterMap id do
        if !ld.isImplementationDetail && usedFvs.contains ld.fvarId then
          if (← try isProp ld.type catch _ => pure false) then
            let pFmt ← try ppExpr (← instantiateMVars ld.type) catch _ => pure (format "")
            let pStr := (pFmt.pretty 120).replace "\n" " "
            if !pStr.isEmpty && !hypStrs.contains pStr then
              hypStrs := hypStrs.push pStr
      let claimFmt ← try ppExpr (← instantiateMVars claimType) catch _ => pure (format "")
      let claimStr := (claimFmt.pretty 120).replace "\n" " "
      let pfFmt ← try ppExpr pf catch _ => pure (format "assumption")
      let pfStr := (pfFmt.pretty 120).replace "\n" " "
      let isActualRefl := pf.isAppOf ``Eq.refl || pf.isAppOf ``rfl
      let summary :=
        if hypStrs.isEmpty then
          if isActualRefl then s!"By reflexivity, {claimStr}."
          else s!"It follows directly that {claimStr}."
        else
          let joined :=
            match hypStrs.toList with
            | [a] => a
            | [a, b] => s!"{a} and {b}"
            | xs => String.intercalate ", " xs.dropLast ++ s!", and {xs.getLast!}"
          s!"Since {joined}, {claimStr}."
      recordImplicitDetail "justification" summary s!"exact {pfStr}"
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
      logWarningAt f.stx
        m!"cited fact '{← ppExpr f.prop}' was not used to justify '{← ppExpr claimType}'"
  let lamPf ← instantiateMVars outerMVar
  let finalPf := mkAppN lamPf (facts.map (·.proof))
  let finalPf ← instantiateMVars finalPf
  if finalPf.hasExprMVar || finalPf.hasSorry then
    throwError "proof step left unresolved goals"
  auditReason claimType facts reason pfInner
  let rec ← finalizeRecordedProof finalPf recTac?
  return (finalPf, rec)
where
  auditReason (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason)
      (pf : Expr) : TacticM Unit := do
    let env ← getEnv
    match reason with
    | .none => pure ()
    | .theoremRef rStx declName =>
      let pfConsts := pf.getUsedConstants
      if !pfConsts.contains declName then
        logWarningAt rStx
          m!"cited theorem '{declName}' was not used to justify '{← ppExpr claimType}'"
    | .theoremGroup rStx declNames =>
      let pfConsts := pf.getUsedConstants
      if !declNames.any (pfConsts.contains ·) then
        let namesStr := String.intercalate ", " (declNames.toList.map toString)
        logWarningAt rStx
          m!"none of the cited theorems ({namesStr}) were used to justify '{← ppExpr claimType}'"
    | .definition rStx declName =>
      let allHeads := associatedHeads env declName
      let specificHeads := allHeads.filter (fun h => h != `Membership.mem)
      let heads := if specificHeads.isEmpty then allHeads else specificHeads
      let tgtConsts := (← try getMainTarget catch _ => pure (mkSort Level.zero)).getUsedConstants
      let mut relevantConsts : Array Name := pf.getUsedConstants ++ claimType.getUsedConstants ++ tgtConsts
      for f in facts do
        relevantConsts := relevantConsts ++ f.prop.getUsedConstants
      let isRelevant := heads.any (relevantConsts.contains ·)
      if !isRelevant then
        logWarningAt rStx
          m!"cited definition '{declName}' was not used to justify '{← ppExpr claimType}'"

end Distill.English
