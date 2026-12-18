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
- Proofs are synthesized in a **restricted context** (using only the cited facts + cited
  definition/theorem when explicit citations are given) via deterministic closers
  (`exact`, `apply`, `And`/`Or` rules, `simp only`, `grind`).
- **Condition 4 (`must_use`)**: After synthesis, the proof term is audited via `Lean.collectFVars`.
  A cited fact that is present in context but unused in the synthesized proof term emits a
  **warning** (`logWarningAt`), never silently ignored and never falsely failing a valid proof.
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
def resolveCitedFact (stx : Syntax) : TacticM ResolvedFact := withMainContext do
  let prop ← elabTermEnsuringType stx (mkSort Level.zero)
  let prop ← instantiateMVars prop
  let lctx ← getLCtx
  -- 1. Direct or projection match against local hypotheses (newest first)
  let mut matched? : Option (Expr × Array FVarId) := none
  for decl in lctx.decls.toList.reverse.filterMap id do
    if !decl.isImplementationDetail then
      if let some pf ← matchHypForProp decl.fvarId prop then
        matched? := some (pf, #[decl.fvarId])
        break
  if let some (pf, fvs) := matched? then
    return { stx, prop, proof := pf, fvarIds := fvs }
  -- 2. Try `rfl` for definitional equalities like `x = x`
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

/-- Resolve a phrase (e.g. `"subset"`, `"intersection"`, `"subset property of intersection"`)
via `Distill.Core.Registry` first, then Lean's environment, recording hover info in `InfoTree`. -/
def resolvePhraseDecl (stx : Syntax) (phrase : String) : TacticM (Name × ConceptKind) := do
  let env ← getEnv
  if let some entry := findByPhrase? env phrase then
    addConstInfo stx entry.declName
    return (entry.declName, entry.kind)
  -- Fallback: try direct Lean identifier resolution (e.g. `Set.ext`, `subset_inter`)
  let trimmed := phrase.trimAscii.toString
  if !trimmed.contains ' ' then
    let nm := trimmed.toName
    try
      let resolved ← resolveGlobalConstNoOverload (mkIdent nm)
      addConstInfo stx resolved
      return (resolved, classifyDeclKind env resolved)
    catch _ => pure ()
  throwErrorAt stx "unknown Distill concept or theorem '{phrase}'"

/-- Try to close the current main goal using a compact, deterministic, Mathlib-free set of tactics
operating ONLY on the explicitly permitted local hypotheses and optional theorem/definition. -/
private def runDeterministicCloser (facts : Array ResolvedFact) (reason : ResolvedReason)
    (mvarId : MVarId) : TacticM Expr := do
  let savedGoals ← getGoals
  setGoals [mvarId]
  try
    let mut factExprs : Array Expr := #[]
    for f in facts do
      factExprs := factExprs.push f.proof

    -- Strategy 1: Direct application / exact / conjunction / disjunction / subset elimination
    let closed ← tryDirectProof factExprs reason mvarId
    if closed then
      let pf ← instantiateMVars (.mvar mvarId)
      setGoals savedGoals
      return pf

    -- Strategy 2: Restricted `grind` (Lean 4.36.0 built-in congruence + logic + unfolding)
    -- If facts were cited, clear unrelated Prop hypotheses so `grind` cannot smuggle uncited facts!
    let mut g := mvarId
    if !facts.isEmpty then
      let keepFVars : Std.HashSet FVarId :=
        facts.foldl (init := {}) fun acc f => f.fvarIds.foldl (·.insert ·) acc
      let lctx ← g.withContext getLCtx
      let mut toClear : Array FVarId := #[]
      for decl in lctx.decls.toList.reverse.filterMap id do
        if !decl.isImplementationDetail && !keepFVars.contains decl.fvarId then
          if ← g.withContext (isProp decl.type) then
            toClear := toClear.push decl.fvarId
      -- Clear unrelated Prop hypotheses safely (skipping any with forward dependencies)
      for fv in toClear do
        try g ← g.clear fv catch _ => pure ()

    setGoals [g]
    -- Unfold cited definition if provided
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
          let ok ← tryDirectProof factExprs .none sg
          if !ok then
            evalTactic (← `(tactic| assumption))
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
            evalTactic (← `(tactic| first | assumption | rfl | (constructor <;> assumption) | (left; assumption) | (right; assumption) | (intro _ h; exact h)))
          catch _ =>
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
  /-- Expand Distill's `Set` definitions together with their typeclass projections. -/
  expandUnfoldNames (declName : Name) : List Name :=
    if declName == `Distill.Set.Subset then
      [`HasSubset.Subset, `Distill.Set.Subset]
    else if declName == `Distill.Set.Intersection then
      [`Inter.inter, `Distill.Set.Intersection, `Membership.mem]
    else if declName == `Distill.Set.Union then
      [`Union.union, `Distill.Set.Union, `Membership.mem]
    else
      [declName]

  /-- Fast, exact proof attempts for common set-theory & propositional steps. -/
  tryDirectProof (factExprs : Array Expr) (reason : ResolvedReason) (g : MVarId) : TacticM Bool :=
    g.withContext do
      let target ← g.getType
      -- 1. Single cited fact matches directly
      for fe in factExprs do
        let ty ← inferType fe
        if ← isDefEq ty target then
          g.assign fe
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
            -- 3a. Universal implication `∀ x, P x → Q x` applied to `f2 : P a`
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
              -- 3b. Direct implication `P → Q` applied to `f2 : P`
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
      return false

/-- Synthesize a proof of `claimType` from `facts` and `reason`, enforcing Condition 4 (`must_use`):
- Absent/false cited facts already threw an error in `resolveCitedFact`.
- Any cited fact whose `FVarId` does not appear in the synthesized proof term emits a warning. -/
def proveClaimWithAudit (claimType : Expr) (facts : Array ResolvedFact) (reason : ResolvedReason) :
    TacticM Expr := withMainContext do
  let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
  let pf ← runDeterministicCloser facts reason mvar.mvarId!
  -- Condition 4: warn on present-but-unused cited facts
  let usedFVars := exprFVarIds pf
  for f in facts do
    if !f.fvarIds.isEmpty && !f.fvarIds.any (usedFVars.contains ·) then
      logWarningAt f.stx
        m!"cited fact '{← ppExpr f.prop}' was not used to justify '{← ppExpr claimType}'"
  return pf

end Distill.English
