import Lean
import Distill.Core.Registry
import Distill.English.Syntax
import Distill.English.Automation

/-!
# Distill English Tactics (`@[tactic dt*]`)

Elaborates Distill's controlled-English proof steps directly inside Lean's `TacticM`, so
English and Lean tactics coexist seamlessly in any proof block and share Lean's kernel,
`InfoTree`, `TacticInfo`, and proof-state management.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Extract the flat list of `Syntax` terms from a `distill_fact_list` node. -/
partial def extractFactList (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``dflList then
    let head := stx[0]
    let tailOpt := stx[1]
    if tailOpt.isNone then #[head]
    else #[head] ++ extractFactTail tailOpt[0]
  else #[]
where
  extractFactTail (s : Syntax) : Array Syntax :=
    if s.isOfKind ``dftAnd then #[s[1]]
    else if s.isOfKind ``dftCommaAnd then #[s[2]]
    else if s.isOfKind ``dftComma then #[s[1]] ++ extractFactTail s[2]
    else #[]

/-- Extract the normalized English phrase from a null-node of `distill_phrase_word` children. -/
def phraseNodeToString (wordsNode : Syntax) : String :=
  let parts := wordsNode.getArgs.map fun w => (w.reprint.getD "").trimAscii.toString
  String.intercalate " " parts.toList

/-- Resolve an optional `distill_reason` syntax node (wrapped in an optional null node). -/
def resolveReasonOpt (reasonOpt : Syntax) : TacticM ResolvedReason := do
  if reasonOpt.isNone then return .none
  let r := reasonOpt[0]
  if r.isOfKind ``drDefOf then
    let phrase := phraseNodeToString r[4]
    let (declName, _) ← resolvePhraseDecl r phrase
    return .definition r declName
  else if r.isOfKind ``drDefOfNoThe then
    let phrase := phraseNodeToString r[3]
    let (declName, _) ← resolvePhraseDecl r phrase
    return .definition r declName
  else if r.isOfKind ``drByPhrase then
    let phrase := phraseNodeToString r[1]
    let (declName, kind) ← resolvePhraseDecl r phrase
    match kind with
    | .theorem => return .theoremRef r declName
    | _ => return .definition r declName
  else
    return .none

/-- Collect unbound free identifier names in `stx` that are neither in the current `lctx`
nor declared constants in `env` (used to auto-generalize `if x ∈ C, x ∈ A ∩ B` into
`∀ x, x ∈ C → x ∈ A ∩ B`). -/
private partial def collectUnboundIdents (stx : Syntax) : TermElabM (Array Name) := do
  let lctx ← getLCtx
  let env ← getEnv
  let mut found : Array Name := #[]
  let rec go (s : Syntax) (acc : Array Name) : Array Name :=
    match s with
    | .ident _ _ val _ =>
      let nm := val.eraseMacroScopes
      if nm.isAnonymous || nm.isInternal || acc.contains nm then acc
      else if lctx.usesUserName nm then acc
      else if env.contains nm then acc
      else if nm.isAtomic then acc.push nm else acc
    | .node _ _ args =>
      args.foldl (init := acc) fun a child => go child a
    | _ => acc
  for nm in go stx #[] do
    let resolved ← try
      pure !(← resolveGlobalName nm).isEmpty
    catch _ => pure false
    if !resolved then
      found := found.push nm
  return found

/-- Convert a `distill_prop` syntax node into a Lean `term` syntax, auto-generalizing
unbound variables in `if P, Q` into `∀ x, P → Q`. -/
partial def distillPropToTerm (p : Syntax) : TermElabM (TSyntax `term) := do
  if p.isOfKind ``dpIfComma then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsTerm ← distillPropToTerm p[3]
    let body ← `($lhs → $rhsTerm)
    let unbound ← collectUnboundIdents body
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpIfCommaThen then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsTerm ← distillPropToTerm p[4]
    let body ← `($lhs → $rhsTerm)
    let unbound ← collectUnboundIdents body
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpAnd then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← distillPropToTerm p[2]
    `($lhs ∧ $rhsT)
  else if p.isOfKind ``dpOr then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsT ← distillPropToTerm p[3]
    `($lhs ∨ $rhsT)
  else if p.isOfKind ``dpTerm then
    return ⟨p[0]⟩
  else
    throwErrorAt p "unsupported Distill proposition syntax"

/-- Elaborate a `distill_prop` syntax node into a `Prop` `Expr`. -/
def elabDistillProp (stx : Syntax) : TacticM Expr := withMainContext do
  let termStx ← distillPropToTerm stx
  let prop ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
  instantiateMVars prop

/-- Generate a clean fresh local hypothesis name avoiding shadowing. -/
private def mkFreshHypName (base : String := "h") : MetaM Name := do
  let lctx ← getLCtx
  let mut idx := 1
  while lctx.usesUserName (Name.mkSimple s!"{base}{idx}") do
    idx := idx + 1
  return Name.mkSimple s!"{base}{idx}"

/-! ## Tactic Elaborators -/

/-- `By the definition of <concept>, it suffices to show that <prop>.` -/
@[tactic dtBySuffices] def elabDtBySuffices : Tactic := fun stx =>
  withMainContext do
    let wordsNode := stx[4]
    let propStx := stx[11]
    let phrase := phraseNodeToString wordsNode
    let (declName, _) ← resolvePhraseDecl wordsNode phrase
    let newGoalType ← elabDistillProp propStx
    let g ← getMainGoal
    let target ← g.getType
    if ← isDefEq target newGoalType then
      let g' ← g.replaceTargetDefEq newGoalType
      replaceMainGoal [g']
    else
      let implType := mkForall `h .default newGoalType target
      let pf ← proveClaimWithAudit implType #[] (.definition wordsNode declName)
      let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalType
      g.assign (mkApp pf newGoal)
      replaceMainGoal [newGoal.mvarId!]

/-- `It suffices to show that <prop>.` -/
@[tactic dtSuffices] def elabDtSuffices : Tactic := fun stx =>
  withMainContext do
    let propStx := stx[5]
    let newGoalType ← elabDistillProp propStx
    let g ← getMainGoal
    let target ← g.getType
    if ← isDefEq target newGoalType then
      let g' ← g.replaceTargetDefEq newGoalType
      replaceMainGoal [g']
    else
      throwError "goal '{← ppExpr target}' does not definitionally match '{← ppExpr newGoalType}'"

/-- `Let x ∈ C.` — introduces `x` and hypothesis `hx : x ∈ C` from a goal `∀ x, x ∈ C → ...`. -/
@[tactic dtLetMem] def elabDtLetMem : Tactic := fun stx =>
  withMainContext do
    let xId : Ident := ⟨stx[1]⟩
    let setTerm : TSyntax `term := ⟨stx[3]⟩
    let g ← getMainGoal
    let target ← g.getType
    let targetWhnf ← whnf target
    if !targetWhnf.isForall then
      throwError "cannot introduce '{xId.getId} ∈ ...': current goal '{← ppExpr target}' is not a universal statement or subset inclusion"
    let (_, g1) ← g.intro xId.getId
    g1.withContext do
      let memStx ← `($xId ∈ $setTerm)
      let expectedMem ← Tactic.elabTermEnsuringType memStx (mkSort Level.zero)
      let expectedMem ← instantiateMVars expectedMem
      let t1 ← g1.getType
      let t1Whnf ← whnf t1
      if !t1Whnf.isArrow then
        throwError "cannot assume '{← ppExpr expectedMem}': goal after introducing '{xId.getId}' is '{← ppExpr t1}', not an implication"
      let dom := t1Whnf.bindingDomain!
      if !(← isDefEq dom expectedMem) then
        throwError "expected membership assumption '{← ppExpr dom}', but proof wrote '{← ppExpr expectedMem}'"
      let hypName ← mkFreshHypName s!"h{xId.getId}"
      let (_, g2) ← g1.intro hypName
      replaceMainGoal [g2]

/-- `Let x.` / `Let x : T.` -/
@[tactic dtLetVar] def elabDtLetVar : Tactic := fun stx =>
  withMainContext do
    let xId : Ident := ⟨stx[1]⟩
    let tyOpt := stx[2]
    let g ← getMainGoal
    let target ← g.getType
    let targetWhnf ← whnf target
    if !targetWhnf.isForall then
      throwError "cannot introduce '{xId.getId}': current goal '{← ppExpr target}' is not universally quantified"
    if !tyOpt.isNone then
      let tyStx := tyOpt[1]
      let expectedTy ← Tactic.elabTerm tyStx none
      if !(← isDefEq targetWhnf.bindingDomain! expectedTy) then
        throwError "expected type '{← ppExpr targetWhnf.bindingDomain!}', got '{← ppExpr expectedTy}'"
    let (_, g') ← g.intro xId.getId
    replaceMainGoal [g']

/-- `Suppose that P [and Q].` / `Assume that P [and Q].` -/
@[tactic dtAssume] def elabDtAssume : Tactic := fun stx =>
  withMainContext do
    let items := extractFactList stx[2]
    let mut g ← getMainGoal
    for item in items do
      g ← g.withContext do
        let expected ← Tactic.elabTermEnsuringType item (mkSort Level.zero)
        let expected ← instantiateMVars expected
        let t ← g.getType
        let tWhnf ← whnf t
        if !tWhnf.isArrow then
          -- If already established in local context, treat as a valid context restatement
          let _ ← resolveCitedFact item
          return g
        if !(← isDefEq tWhnf.bindingDomain! expected) then
          throwErrorAt item "expected assumption '{← ppExpr tWhnf.bindingDomain!}', but proof wrote '{← ppExpr expected}'"
        let hypName ← mkFreshHypName "h"
        let (_, g') ← g.intro hypName
        return g'
    replaceMainGoal [g]

/-- Shared implementation for forward derivation / goal-closing English steps. -/
private def elabForwardStep (factStxs : Array Syntax) (propStx : Syntax)
    (reasonOpt : Syntax) (allowPostClose : Bool := false) : TacticM Unit := do
  if (← getGoals).isEmpty then
    if allowPostClose then return ()
    else throwError "no goals to be solved"
  withMainContext do
    let resolvedFacts ← factStxs.mapM resolveCitedFact
    let resolvedReason ← resolveReasonOpt reasonOpt
    let claimType ← elabDistillProp propStx
    let pf ← proveClaimWithAudit claimType resolvedFacts resolvedReason
    let g ← getMainGoal
    let target ← g.getType
    if ← isDefEq claimType target then
      g.assign pf
      replaceMainGoal []
    else
      let hypName ← mkFreshHypName "h"
      let g1 ← g.assert hypName claimType pf
      let (_, g2) ← g1.intro1P
      replaceMainGoal [g2]

@[tactic dtBecauseHave] def elabDtBecauseHave : Tactic := fun stx =>
  elabForwardStep (extractFactList stx[2]) stx[7] stx[8]

@[tactic dtSinceDirect] def elabDtSinceDirect : Tactic := fun stx =>
  elabForwardStep (extractFactList stx[2]) stx[4] stx[5]

@[tactic dtWeHave] def elabDtWeHave : Tactic := fun stx =>
  elabForwardStep #[] stx[3] stx[4]

@[tactic dtTherefore] def elabDtTherefore : Tactic := fun stx =>
  elabForwardStep #[] stx[1] stx[2] (allowPostClose := true)

private def introMemCore (xId : Ident) (setTerm : TSyntax `term) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    let target ← g.getType
    let targetWhnf ← whnf target
    if !targetWhnf.isForall then
      throwError "cannot introduce '{xId.getId} ∈ ...': current goal '{← ppExpr target}' is not a universal statement or subset inclusion"
    let (_, g1) ← g.intro xId.getId
    g1.withContext do
      let memStx ← `($xId ∈ $setTerm)
      let expectedMem ← Tactic.elabTermEnsuringType memStx (mkSort Level.zero)
      let expectedMem ← instantiateMVars expectedMem
      let t1 ← g1.getType
      let t1Whnf ← whnf t1
      if !t1Whnf.isArrow then
        throwError "cannot assume '{← ppExpr expectedMem}': goal after introducing '{xId.getId}' is '{← ppExpr t1}', not an implication"
      let dom := t1Whnf.bindingDomain!
      if !(← isDefEq dom expectedMem) then
        throwError "expected membership assumption '{← ppExpr dom}', but proof wrote '{← ppExpr expectedMem}'"
      let hypName ← mkFreshHypName s!"h{xId.getId}"
      let (_, g2) ← g1.intro hypName
      replaceMainGoal [g2]

@[tactic dtLetArbOf] def elabDtLetArbOf : Tactic := fun stx =>
  introMemCore ⟨stx[1]⟩ ⟨stx[7]⟩

@[tactic dtTakeMem] def elabDtTakeMem : Tactic := fun stx =>
  introMemCore ⟨stx[4]⟩ ⟨stx[6]⟩

@[tactic dtLetArbSuchThat] def elabDtLetArbSuchThat : Tactic := fun stx =>
  introMemCore ⟨stx[1]⟩ ⟨stx[10]⟩

@[tactic dtLetArbAndAssume] def elabDtLetArbAndAssume : Tactic := fun stx =>
  introMemCore ⟨stx[1]⟩ ⟨stx[11]⟩

@[tactic dtBecauseFollows] def elabDtBecauseFollows : Tactic := fun stx =>
  elabForwardStep (extractFactList stx[2]) stx[7] stx[8]

@[tactic dtByDefClaim] def elabDtByDefClaim : Tactic := fun stx =>
  withMainContext do
    let wordsNode := stx[4]
    let propStx := stx[6]
    let phrase := phraseNodeToString wordsNode
    let (declName, _) ← resolvePhraseDecl wordsNode phrase
    let claimType ← elabDistillProp propStx
    let pf ← proveClaimWithAudit claimType #[] (.definition wordsNode declName)
    let g ← getMainGoal
    let target ← g.getType
    if ← isDefEq claimType target then
      g.assign pf
      replaceMainGoal []
    else
      let hypName ← mkFreshHypName "h"
      let g1 ← g.assert hypName claimType pf
      let (_, g2) ← g1.intro1P
      replaceMainGoal [g2]

@[tactic dtThenClaim] def elabDtThenClaim : Tactic := fun stx =>
  elabForwardStep #[] stx[1] stx[2] (allowPostClose := true)

@[tactic dtInParticular] def elabDtInParticular : Tactic := fun stx =>
  elabForwardStep #[] stx[3] stx[4] (allowPostClose := true)

@[tactic dtSinceArbitrary] def elabDtSinceArbitrary : Tactic := fun stx => do
  if (← getGoals).isEmpty then return ()
  elabForwardStep #[] stx[7] mkNullNode (allowPostClose := true)

@[tactic dtShowBothInclusions] def elabDtShowBothInclusions : Tactic := fun _ =>
  withMainContext do
    let g ← getMainGoal
    let subgoals ← g.apply (← mkConstWithFreshMVarLevels `Distill.Set.ext)
    replaceMainGoal subgoals

@[tactic dtCaseSuppose] def elabDtCaseSuppose : Tactic := fun stx =>
  withMainContext do
    let propStx := stx[4]
    let branchProp ← elabDistillProp propStx
    let g ← getMainGoal
    let lctx ← getLCtx
    -- If branchProp is already in context, we're already inside the split branch
    for d in lctx.decls.toList.reverse.filterMap id do
      if !d.isImplementationDetail then
        if ← isDefEq d.type branchProp then
          return ()
    -- Otherwise find an `Or` hypothesis `h : P ∨ Q` matching `branchProp` and split via `Or.elim`
    for d in lctx.decls.toList.reverse.filterMap id do
      if !d.isImplementationDetail then
        let ty ← whnf d.type
        if ty.isAppOfArity ``Or 2 then
          let lhs := ty.appFn!.appArg!
          let rhs := ty.appArg!
          if (← isDefEq lhs branchProp) || (← isDefEq rhs branchProp) then
            let subgoals ← g.cases d.fvarId
            replaceMainGoal (subgoals.toList.map (·.mvarId))
            return ()
    throwError "no disjunction hypothesis found to split on '{← ppExpr branchProp}'"

end Distill.English
