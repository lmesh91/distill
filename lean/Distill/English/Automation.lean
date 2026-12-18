import Lean
import Distill.Core.Registry

/-!
# Distill English Automation & `must_use` Justification Audit

Implements Mathlib-free, sound proof-step closing in Lean 4.36.0 with explicit justification
discipline:
- Every cited fact is verified to be present/provable in the current local context; an **absent
  or false** cited fact is an **error**.
- Every cited definition or theorem is resolved via `Distill.Core.Registry` or the Lean
  environment, recording `addConstInfo` in `InfoTree` for interactive hover.
- Each cited fact is bound to its own fresh `FVarId` before synthesis so **Condition 4 (`must_use`)**
  accurately detects unused conjunction projections (`Because P and Q, we have that P.`) and unused
  `rfl` facts (`Because 1 = 1, we have that P.`), emitting a warning (`logWarningAt`).
- Cited definitions and theorems (`ResolvedReason`) are also audited for relevance/usage.
- Every return path verifies `!pf.hasExprMVar && !pf.hasSorry`.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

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
  deriving Inhabited

/-- Collect all `FVarId`s occurring in an `Expr`. -/
def exprFVarIds (e : Expr) : FVarIdSet :=
  (Lean.collectFVars {} e).fvarSet

/-- Try to prove `target` from a single local hypothesis `h` via direct match, conjunction
projection, or symmetry (for equalities). -/
private def matchHypForProp (fvarId : FVarId) (target : Expr) : MetaM (Option Expr) := do
  let decl ← fvarId.getDecl
  if decl.isImplementationDetail then return none
  let hExpr := mkFVar fvarId
  if ← isDefEq decl.type target then
    return some hExpr
  -- Try `And.left` / `And.right`
  let ty ← whnf decl.type
  if ty.isAppOfArity ``And 2 then
    let lhs := ty.appFn!.appArg!
    let rhs := ty.appArg!
    if ← isDefEq lhs target then
      return some (← mkAppM ``And.left #[hExpr])
    if ← isDefEq rhs target then
      return some (← mkAppM ``And.right #[hExpr])
  -- Try `Eq.symm`
  if ty.isAppOfArity ``Eq 3 then
    let symmProof ← mkAppM ``Eq.symm #[hExpr]
    let symmTy ← inferType symmProof
    if ← isDefEq symmTy target then
      return some symmProof
  return none

/-- Resolve a cited fact `stx` in the current goal's local context.
Throws a clear mathematical error if the fact is absent or cannot be justified from local hypotheses. -/
def resolveCitedFact (stx : Syntax) (allowRfl : Bool := true) : TacticM ResolvedFact := withMainContext do
  -- Allow postponing polymorphic typeclass instances (e.g. `∅` in `x ∈ ∅`) so matching against
  -- a concrete local hypothesis `hx : x ∈ (∅ : Set α)` can instantiate the metavariable first.
  let prop ← Term.elabTermEnsuringType stx (some (mkSort Level.zero))
  let lctx ← getLCtx
  -- 1. Direct or projection match against local hypotheses (newest first)
  let mut matched? : Option (Expr × Array FVarId) := none
  for decl in lctx.decls.toList.reverse.filterMap id do
    if !decl.isImplementationDetail then
      if let some pf ← matchHypForProp decl.fvarId prop then
        matched? := some (pf, #[decl.fvarId])
        break
  Term.synthesizeSyntheticMVarsNoPostponing
  let prop ← instantiateMVars prop
  if let some (pf, fvs) := matched? then
    return { stx, prop, proof := (← instantiateMVars pf), fvarIds := fvs }
  -- 2. Try `rfl` for definitional equalities like `x = x` (when permitted)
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

/-- Resolve a phrase (e.g. `"subset"`, `"intersection"`, `"set extensionality"`,
`"set-builder notation"`, `"subset property of intersection"`) via `Distill.Core.Registry` first,
then Lean's environment, recording hover info in `InfoTree`. -/
def resolvePhraseDecl (stx : Syntax) (phrase : String) : TacticM (Name × ConceptKind) := do
  let env ← getEnv
  let norm := phrase.trimAscii.toString.toLower
  -- Standard textbook aliases for core set concepts
  let lookupPhrase :=
    if norm == "set extensionality" then "extensionality"
    else if norm == "set-builder notation" || norm == "set builder notation" || norm == "set-builder" then "set"
    else phrase
  if let some entry := findByPhrase? env lookupPhrase then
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

/-- Expand a definition together with standard set/container typeclass projections so both
built-in and user-extended `@[distill_name]` definitions unfold cleanly. -/
private def expandUnfoldNames (declName : Name) : List Name :=
  if declName == `Distill.Set.Subset then
    [`HasSubset.Subset, `Distill.Set.Subset]
  else if declName == `Distill.Set.Intersection then
    [`Inter.inter, `Distill.Set.Intersection, `Membership.mem]
  else if declName == `Distill.Set.Union then
    [`Union.union, `Distill.Set.Union, `Membership.mem]
  else
    [declName, `Membership.mem, `HasSubset.Subset, `Inter.inter, `Union.union,
     `SDiff.sdiff, `EmptyCollection.emptyCollection, `Compl.compl]

/-- Typeclass heads associated with a definition (used for relevance auditing of cited reasons). -/
private def associatedHeads (declName : Name) : Array Name :=
  if declName == `Distill.Set.Subset then #[`Distill.Set.Subset, `HasSubset.Subset]
  else if declName == `Distill.Set.Intersection then #[`Distill.Set.Intersection, `Inter.inter]
  else if declName == `Distill.Set.Union then #[`Distill.Set.Union, `Union.union]
  else #[declName]

/-- Try to close the current main goal using a compact, deterministic, Mathlib-free set of tactics
operating on `factExprs` first, then unfolding + ambient context if needed. -/
private def runDeterministicCloser (factExprs : Array Expr) (reason : ResolvedReason)
    (mvarId : MVarId) : TacticM Expr := do
  let savedGoals ← getGoals
  setGoals [mvarId]
  try
    -- Strategy 1: Direct application / exact / conjunction / disjunction / Exists / False.elim on cited facts
    let closed ← tryDirectProof factExprs reason mvarId
    if closed then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then
        setGoals savedGoals
        return pf

    -- Strategy 2: Direct proof combining cited facts (preferred first) + ambient Prop hypotheses
    let lctxAll ← mvarId.withContext getLCtx
    let mut allFactExprs := factExprs
    for decl in lctxAll.decls.toList.reverse.filterMap id do
      if !decl.isImplementationDetail then
        if ← mvarId.withContext (isProp decl.type) then
          let fv := mkFVar decl.fvarId
          if !allFactExprs.contains fv then
            allFactExprs := allFactExprs.push fv
    let closedWithCtx ← tryDirectProof allFactExprs reason mvarId
    if closedWithCtx then
      let pf ← instantiateMVars (.mvar mvarId)
      if !pf.hasExprMVar && !pf.hasSorry then
        setGoals savedGoals
        return pf

    -- Strategy 3: Unfolding + deterministic closers (`grind` / propositional rules)
    setGoals [mvarId]
    match reason with
    | .definition _ declName =>
      let unfoldNames := expandUnfoldNames declName
      for u in unfoldNames do
        try
          let cur ← getMainGoal
          let cur' ← unfoldTarget cur u
          replaceMainGoal [cur']
        catch _ => pure ()
        try
          let cur ← getMainGoal
          let lctx ← cur.withContext getLCtx
          let mut cur' := cur
          for decl in lctx.decls.toList.filterMap id do
            if !decl.isImplementationDetail then
              try cur' ← unfoldLocalDecl cur' decl.fvarId u catch _ => pure ()
          replaceMainGoal [cur']
        catch _ => pure ()
    | .theoremRef _ declName =>
      let s ← saveState
      try
        let cur ← getMainGoal
        let subgoals ← cur.apply (← mkConstWithFreshMVarLevels declName)
        setGoals subgoals
        for sg in subgoals do
          setGoals [sg]
          let ok ← tryDirectProof allFactExprs .none sg
          if !ok then
            evalTactic (← `(tactic| first | assumption | grind))
        setGoals []
      catch _ =>
        restoreState s
    | .none => pure ()

    if !(← getGoals).isEmpty then
      let cur ← getMainGoal
      let ok ← tryDirectProof factExprs .none cur
      if !ok then
        let s ← saveState
        try
          evalTactic (← `(tactic| grind))
        catch _ =>
          restoreState s
          try
            evalTactic (← `(tactic| (try dsimp only [HasSubset.Subset, Inter.inter, Union.union, Membership.mem] at *); first | grind | assumption | rfl | (left; assumption) | (right; assumption) | (constructor <;> assumption) | (intro _ h; exact h) | (exfalso; assumption)))
          catch _ =>
            restoreState s
            -- Try `Set.ext` when closing a set equality from established mutual inclusions
            let sExt ← saveState
            try
              let cur2 ← getMainGoal
              let subgoals ← cur2.apply (← mkConstWithFreshMVarLevels `Distill.Set.ext)
              setGoals subgoals
              for sg in subgoals do
                setGoals [sg]
                let ok2 ← tryDirectProof allFactExprs .none sg
                if !ok2 then
                  evalTactic (← `(tactic| first | assumption | grind))
              setGoals []
            catch _ =>
              restoreState sExt
              throwError "could not establish the claimed step from the given facts"

    let pf ← instantiateMVars (.mvar mvarId)
    if pf.hasExprMVar || pf.hasSorry then
      throwError "proof step left unresolved goals"
    setGoals savedGoals
    return pf
  catch e =>
    setGoals savedGoals
    throw e
where
  /-- Fast, exact proof attempts for common set-theory, existential & propositional steps. -/
  tryDirectProof (factExprs : Array Expr) (reason : ResolvedReason) (g : MVarId) (fuel : Nat := 2) : TacticM Bool :=
    g.withContext do
      let target ← g.getType
      -- 1. Single cited fact matches directly or derives `False.elim` (e.g. `x ∈ ∅`)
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
      -- 2. Any pair of cited facts combines via `And.intro` (e.g. `x ∈ A` and `x ∈ B` ⊢ `x ∈ A ∩ B`)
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
        -- 3. Modus ponens / subset application: `hCA : C ⊆ A` and `hx : x ∈ C` ⊢ `x ∈ A`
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
      -- 4. Single cited fact + `Or.inl` / `Or.inr` / `And.left` / `And.right`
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
      -- 5. Direct theorem application with cited facts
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
      -- 6. Existential introduction from local witnesses and facts (`∃ x, P x` or `(∃ x, P x) ∧ (∃ y, Q y)`)
      let tgtWhnf ← whnf target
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

/-- Synthesize a proof of `claimType` from `facts` and `reason`, enforcing Condition 4 (`must_use`):
- Absent/false cited facts already threw an error in `resolveCitedFact`.
- Each cited fact is bound to a fresh distinct `FVarId` during synthesis so unused conjunction
  projections (`Because P and Q, we have that P.`) and unused `rfl` facts (`Because 1 = 1, ...`)
  are accurately caught and reported with `logWarningAt`.
- Cited definitions and theorems are also audited for relevance/usage. -/
def proveClaimWithAudit (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM Expr := withMainContext do
  if facts.isEmpty then
    let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
    let pf ← runDeterministicCloser #[] reason mvar.mvarId!
    auditReason claimType facts reason pf
    return pf
  -- Bind each cited fact to its own fresh `FVarId` via a wrapper forall goal: `P1 → ... → Pn → claimType`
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
  let pfInner ← runDeterministicCloser freshExprs reason curGoal
  -- Condition 4: warn on any cited fact whose fresh FVarId does not appear in `pfInner`
  let usedFVars := exprFVarIds pfInner
  for i in [:facts.size] do
    let f := facts[i]!
    let fid := freshIds[i]!
    if !usedFVars.contains fid then
      logWarningAt f.stx
        m!"cited fact '{← ppExpr f.prop}' was not used to justify '{← ppExpr claimType}'"
  let lamPf ← instantiateMVars outerMVar
  let finalPf := mkAppN lamPf (facts.map (·.proof))
  let finalPf ← instantiateMVars finalPf
  if finalPf.hasExprMVar || finalPf.hasSorry then
    throwError "proof step left unresolved goals"
  auditReason claimType facts reason pfInner
  return finalPf
where
  auditReason (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason)
      (pf : Expr) : TacticM Unit := do
    match reason with
    | .none => pure ()
    | .theoremRef rStx declName =>
      let pfConsts := pf.getUsedConstants
      if !pfConsts.contains declName then
        logWarningAt rStx
          m!"cited theorem '{declName}' was not used to justify '{← ppExpr claimType}'"
    | .definition rStx declName =>
      let heads := associatedHeads declName
      let mut relevantConsts : Array Name := pf.getUsedConstants ++ claimType.getUsedConstants
      for f in facts do
        relevantConsts := relevantConsts ++ f.prop.getUsedConstants
      let isRelevant := heads.any (relevantConsts.contains ·)
      if !isRelevant && heads.size > 1 then
        logWarningAt rStx
          m!"cited definition '{declName}' was not used to justify '{← ppExpr claimType}'"

end Distill.English
