import Lean
import Distill.Core.Registry
import Distill.English.Syntax
import Distill.English.Automation

/-!
# Distill English Tactics (`@[tactic dt*]`)

Elaborates Distill's controlled-English proof steps directly inside Lean's `TacticM`, so
English and Lean tactics coexist seamlessly in any proof block and share Lean's kernel,
`InfoTree`, `TacticInfo`, and proof-state management.

Compositional design:
- Canonical spike tactics (`dtBySuffices`, `dtSuffices`, `dtLetMem`, `dtLetVar`, `dtAssume`,
  `dtBecauseHave`, `dtSinceDirect`, `dtWeHave`, `dtTherefore`) preserve exact AST shapes.
- `dtSentence` elaborates any combination of `(distill_discourse)*`, `distill_clause`, and
  `(distill_link distill_clause)*` through three small, orthogonal helpers (`elabDiscourse`,
  `elabClause`, `elabDtSentence`).
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Tracks the most recently closed goal `MVarId` and recently closed subgoal types
(e.g. `A ⊆ B` after closing the first half of `A = B`) so trailing English restatements
like `, so x ∈ A.` or `Thus A ∪ B ⊆ B ∪ A.` verify cleanly without weakening soundness. -/
private initialize lastClosedGoalRef : IO.Ref (Option MVarId) ← IO.mkRef none
private initialize pendingSubgoalsRef : IO.Ref (Array (MVarId × Expr)) ← IO.mkRef #[]
private initialize closedSubgoalTypesRef : IO.Ref (Array Expr) ← IO.mkRef #[]

private def recordSplitSubgoals (sgs : List MVarId) : TacticM Unit := do
  let mut arr ← pendingSubgoalsRef.get
  for sg in sgs do
    let ty ← sg.withContext (instantiateMVars (← sg.getType))
    arr := arr.push (sg, ty)
  pendingSubgoalsRef.set arr

private def recordGoalClosed (g : MVarId) : TacticM Unit := do
  lastClosedGoalRef.set (some g)
  -- Move any pending subgoal that is now assigned into `closedSubgoalTypesRef`
  let pending ← pendingSubgoalsRef.get
  let mut stillPending : Array (MVarId × Expr) := #[]
  let mut closed ← closedSubgoalTypesRef.get
  for (sg, ty) in pending do
    if ← sg.isAssigned then
      closed := closed.push ty
    else
      stillPending := stillPending.push (sg, ty)
  pendingSubgoalsRef.set stillPending
  closedSubgoalTypesRef.set closed

private def matchesClosedSubgoal (claimType : Expr) : TacticM Bool := do
  let closed ← closedSubgoalTypesRef.get
  for ty in closed.reverse do
    try
      if ← isDefEq claimType ty then
        return true
    catch _ => pure ()
  return false

/-- Extract the flat list of `Syntax` terms from a `distill_fact_list` node. -/
partial def extractFactList (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``dflList then
    let head := stx[0]
    let tailOpt := stx[2]
    if tailOpt.isNone then #[head]
    else #[head] ++ extractFactTail tailOpt[0]
  else #[]
where
  extractFactTail (s : Syntax) : Array Syntax :=
    if s.isOfKind ``dftAnd then
      let rest := if s.getNumArgs > 2 && !s[2].isNone then extractFactTail s[2][0] else #[]
      #[s[1]] ++ rest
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
private partial def collectUnboundIdents (stx : Syntax) (bound : Array Name := #[]) :
    TermElabM (Array Name) := do
  let lctx ← getLCtx
  let env ← getEnv
  let mut found : Array Name := #[]
  let rec go (s : Syntax) (acc : Array Name) : Array Name :=
    match s with
    | .ident _ _ val _ =>
      let nm := val.eraseMacroScopes
      if nm.isAnonymous || nm.isInternal || bound.contains nm || acc.contains nm then acc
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
    if !resolved && !found.contains nm then
      found := found.push nm
  return found

/-- Convert a `distill_prop` syntax node into a Lean `term` syntax, auto-generalizing
unbound variables in `if P, Q` into `∀ x, P → Q`. -/
partial def distillPropToTerm (p : Syntax) (bound : Array Name := #[]) : TermElabM (TSyntax `term) := do
  if p.isOfKind choiceKind && p.getNumArgs > 0 then
    return ← distillPropToTerm p[0] bound
  if p.isOfKind ``dpIfComma then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsTerm ← distillPropToTerm p[3]
    let body ← `($lhs → $rhsTerm)
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpIfCommaThen then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsTerm ← distillPropToTerm p[4]
    let body ← `($lhs → $rhsTerm)
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpForEvery then
    let xId : Ident := ⟨p[2]⟩
    let body ← distillPropToTerm p[4] (bound.push xId.getId)
    `(∀ $xId, $body)
  else if p.isOfKind ``dpExistsSuchThat then
    let xId : Ident := ⟨p[4]⟩
    let body ← distillPropToTerm p[7] (bound.push xId.getId)
    `(∃ $xId:ident, $body)
  else if p.isOfKind ``dpExistsIn then
    let setTerm : TSyntax `term := ⟨p[5]⟩
    let xId := mkIdent `x
    `(∃ $xId:ident, $xId ∈ $setTerm)
  else if p.isOfKind ``dpExistsAnd then
    let setTerm : TSyntax `term := ⟨p[5]⟩
    let xId := mkIdent `x
    let lhs ← `(∃ $xId:ident, $xId ∈ $setTerm)
    let rhs ← distillPropToTerm p[7]
    `($lhs ∧ $rhs)
  else if p.isOfKind ``dpBelongsBoth then
    let xId : Ident := ⟨p[0]⟩
    let s1 : TSyntax `term := ⟨p[4]⟩
    let s2 : TSyntax `term := ⟨p[6]⟩
    `($xId ∈ $s1 ∧ $xId ∈ $s2)
  else if p.isOfKind ``dpBelongsSimul then
    let xId : Ident := ⟨p[0]⟩
    let s1 : TSyntax `term := ⟨p[4]⟩
    let s2 : TSyntax `term := ⟨p[6]⟩
    let s3 : TSyntax `term := ⟨p[9]⟩
    `($xId ∈ $s1 ∧ $xId ∈ $s2 ∧ $xId ∈ $s3)
  else if p.isOfKind ``dpBelongsWhenever then
    let xId : Ident := ⟨p[0]⟩
    let s : TSyntax `term := ⟨p[3]⟩
    let lhs ← `($xId ∈ $s)
    let rhsT ← distillPropToTerm p[5] bound
    let body ← `($rhsT → $lhs)
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpBelongsTo then
    let xId : Ident := ⟨p[0]⟩
    let s : TSyntax `term := ⟨p[3]⟩
    `($xId ∈ $s)
  else if p.isOfKind ``dpImplies then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← distillPropToTerm p[2]
    let body ← `($lhs → $rhsT)
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpWhenever then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← distillPropToTerm p[2]
    let body ← `($rhsT → $lhs)
    let unbound ← collectUnboundIdents body bound
    unbound.reverse.foldlM (init := body) fun acc nm => do
      let id := mkIdent nm
      `(∀ $id, $acc)
  else if p.isOfKind ``dpBothHold then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhs : TSyntax `term := ⟨p[2]⟩
    `($lhs ∧ $rhs)
  else if p.isOfKind ``dpTripleAnd then
    let t1 : TSyntax `term := ⟨p[0]⟩
    let t2 : TSyntax `term := ⟨p[2]⟩
    let t3 ← distillPropToTerm p[5] bound
    `($t1 ∧ $t2 ∧ $t3)
  else if p.isOfKind ``dpAnd then
    let lhs : TSyntax `term := ⟨p[0]⟩
    let rhsT ← distillPropToTerm p[3] bound
    `($lhs ∧ $rhsT)
  else if p.isOfKind ``dpOr then
    let lhs : TSyntax `term := ⟨p[1]⟩
    let rhsT ← distillPropToTerm p[3]
    `($lhs ∨ $rhsT)
  else if p.isOfKind ``dpTermHolds then
    return ⟨p[0]⟩
  else if p.isOfKind ``dpTerm then
    return ⟨p[0]⟩
  else
    throwErrorAt p "unsupported Distill proposition syntax ({p.getKind})"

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

/-- Try applying any registered `@[distill_ext]` lemma to split an equality goal (domain-agnostic). -/
private def applyRegisteredExt (g : MVarId) : TacticM (Option (List MVarId)) := do
  let env ← getEnv
  for extName in getDistillExtLemmas env do
    let s ← saveState
    try
      let subgoals ← g.apply (← mkConstWithFreshMVarLevels extName)
      recordSplitSubgoals subgoals
      recordImplicitDetail "split"
        s!"Apply registered extensionality lemma ({extName})."
        s!"apply {extName}"
      return some subgoals
    catch _ =>
      restoreState s
  return none

/-- Shared membership introduction helper (`Let x ∈ C.`, `Let x be an arbitrary element of C.`, etc.).
Handles both introducing a new element from a `∀ x, x ∈ S → ...` goal AND unpacking an existing
`∃ x, x ∈ S` hypothesis when `Fix such a witness x ∈ A` is used. -/
private def introMemCore (xId : Ident) (setTerm : TSyntax `term) (allowExistsElim : Bool := false) :
    TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    let target ← g.getType
    let targetWhnf ← whnf target
    let (g, targetWhnf) ←
      if targetWhnf.isAppOfArity ``Eq 3 then
        match ← applyRegisteredExt g with
        | some subgoals =>
          replaceMainGoal subgoals
          let g0 ← getMainGoal
          pure (g0, ← g0.withContext (whnf (← g0.getType)))
        | none => pure (g, targetWhnf)
      else pure (g, targetWhnf)
    if targetWhnf.isForall then
      let (_, g1) ← g.intro xId.getId
      g1.withContext do
        let t1 ← g1.getType
        let t1Whnf ← whnf t1
        let (g1, t1Whnf, extraSubgoals) ←
          if t1Whnf.isAppOfArity ``Iff 2 then
            let sgs ← g1.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
            recordImplicitDetail "split"
              "Split biconditional (↔) into forward and reverse implications."
              "constructor"
            match sgs with
            | gFwd :: rest =>
              let tFwd ← gFwd.withContext (whnf (← gFwd.getType))
              pure (gFwd, tFwd, rest)
            | [] => pure (g1, t1Whnf, [])
          else
            pure (g1, t1Whnf, [])
        if !t1Whnf.isArrow then
          throwError "cannot assume membership: goal after introducing '{xId.getId}' is '{← ppExpr t1}', not an implication"
        let dom := t1Whnf.bindingDomain!
        let expectedSetTy? : Option Expr ←
          if dom.isAppOf ``Membership.mem && dom.getAppNumArgs >= 4 then
            let args := dom.getAppArgs
            try some <$> inferType args[3]! catch _ => pure none
          else
            pure none
        let expectedMem ←
          match expectedSetTy? with
          | some setTy =>
            let sExpr ← Tactic.elabTermEnsuringType setTerm setTy
            let xFVar ← Term.elabTerm xId none
            let memExpr ← mkAppM ``Membership.mem #[sExpr, xFVar]
            instantiateMVars memExpr
          | none =>
            let memStx ← `($xId ∈ $setTerm)
            let m ← Tactic.elabTermEnsuringType memStx (mkSort Level.zero)
            instantiateMVars m
        if !(← isDefEq dom expectedMem) then
          throwError "expected membership assumption '{← ppExpr dom}', but proof wrote '{← ppExpr expectedMem}'"
        let hypName ← mkFreshHypName s!"h{xId.getId}"
        let (_, g2) ← g1.intro hypName
        replaceMainGoal (g2 :: extraSubgoals)
      return ()
    -- When `allowExistsElim` is true (e.g. `Fix such a witness x ∈ A`), unpack an `∃ x, x ∈ S` hyp
    if allowExistsElim then
      let lctx ← getLCtx
      for d in lctx.decls.toList.reverse.filterMap id do
        if !d.isImplementationDetail then
          let ty ← whnf d.type
          if ty.isAppOfArity ``Exists 2 then
            let hNm ← mkFreshHypName s!"h{xId.getId}"
            let subgoals ← g.cases d.fvarId #[{ explicit := true, varNames := [xId.getId, hNm] }]
            let mvars := subgoals.toList.map (·.mvarId)
            replaceMainGoal mvars
            return ()
    throwError "cannot introduce '{xId.getId} ∈ ...': current goal '{← ppExpr target}' is not a universal statement or subset inclusion"

/-- Split an `Or` hypothesis matching `branchProp`, or confirm `branchProp` is already in context. -/
private def enterOrBranch (branchProp : Expr) : TacticM Bool := withMainContext do
  let g ← getMainGoal
  let lctx ← getLCtx
  -- Already inside the split branch?
  for d in lctx.decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail then
      if ← isDefEq d.type branchProp then
        return true
  -- Find an `Or` hypothesis (or `And` projection containing an `Or`) matching `branchProp` and split it
  for d in lctx.decls.toList.reverse.filterMap id do
    if !d.isImplementationDetail then
      let ty ← whnf d.type
      if ty.isAppOfArity ``And 2 then
        let lhsTy ← whnf ty.appFn!.appArg!
        let rhsTy ← whnf ty.appArg!
        if lhsTy.isAppOfArity ``Or 2 || rhsTy.isAppOfArity ``Or 2 then
          let proj ← if lhsTy.isAppOfArity ``Or 2 then mkAppM ``And.left #[mkFVar d.fvarId] else mkAppM ``And.right #[mkFVar d.fvarId]
          let projTy ← inferType proj
          let orTy ← whnf projTy
          let lhs := orTy.appFn!.appArg!
          let rhs := orTy.appArg!
          let matchesLhs ← isDefEq lhs branchProp
          let matchesRhs ← isDefEq rhs branchProp
          if matchesLhs || matchesRhs then
            let hOr ← mkFreshHypName "hor"
            let g1 ← g.assert hOr projTy proj
            let (fOr, g2) ← g1.intro1P
            let subgoals ← g2.cases fOr
            let mvars := subgoals.toList.map (·.mvarId)
            if !matchesLhs && matchesRhs && mvars.length == 2 then
              replaceMainGoal [mvars[1]!, mvars[0]!]
            else
              replaceMainGoal mvars
            return true
      if ty.isAppOfArity ``Or 2 then
        let lhs := ty.appFn!.appArg!
        let rhs := ty.appArg!
        let matchesLhs ← isDefEq lhs branchProp
        let matchesRhs ← isDefEq rhs branchProp
        if matchesLhs || matchesRhs then
          let subgoals ← g.cases d.fvarId
          let mvars := subgoals.toList.map (·.mvarId)
          if !matchesLhs && matchesRhs && mvars.length == 2 then
            replaceMainGoal [mvars[1]!, mvars[0]!]
          else
            replaceMainGoal mvars
          return true
  return false

/-- Verify a post-close concluding restatement (`Since x was arbitrary, we conclude that P.` /
`Therefore, P.`) so arbitrary false claims like `Therefore, False.` are ALWAYS rejected. -/
private def verifyPostCloseRestatement (propStx : Syntax) (reason : ResolvedReason) : TacticM Unit := do
  let termStx ← distillPropToTerm propStx
  let claimType ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
  let claimType ← instantiateMVars claimType
  let mvar ← mkFreshExprSyntheticOpaqueMVar claimType
  let savedGoals ← getGoals
  setGoals [mvar.mvarId!]
  try
    let _ ← proveClaimWithAudit claimType #[] reason
    setGoals savedGoals
  catch _ =>
    setGoals [mvar.mvarId!]
    try
      let cur ← getMainGoal
      let cur ← cur.withContext do
        let tgtWhnf ← whnf (← cur.getType)
        let mut g ← cur.replaceTargetDefEq tgtWhnf
        let lctx ← g.withContext getLCtx
        for decl in lctx.decls.toList.filterMap id do
          if !decl.isImplementationDetail then
            if ← g.withContext (isProp decl.type) then
              let dWhnf ← g.withContext (whnf decl.type)
              try g ← g.replaceLocalDeclDefEq decl.fvarId dWhnf catch _ => pure ()
        return g
      replaceMainGoal [cur]
      let closeOne (g0 : MVarId) : TacticM Unit := do
        let g0 ← dsimpGoalWithRegistry g0
        let t0 ← g0.withContext (whnf (← g0.getType))
        let mut gU ← g0.replaceTargetDefEq t0
        if t0.isForall then
          let (_, g1) ← gU.intro1
          let t1 ← g1.withContext (whnf (← g1.getType))
          if t1.isArrow then
            let (_, g2) ← g1.intro1
            gU := g2
          else
            gU := g1
        let tW ← gU.withContext (whnf (← gU.getType))
        if tW.isAppOfArity ``And 2 || tW.isAppOfArity ``Or 2 || tW.isForall then
          try gU ← gU.replaceTargetDefEq tW catch _ => pure ()
        let lctxU ← gU.withContext getLCtx
        for d in lctxU.decls.toList.filterMap id do
          if !d.isImplementationDetail then
            if ← gU.withContext (isProp d.type) then
              let dW ← gU.withContext (whnf d.type)
              if dW.isAppOfArity ``And 2 || dW.isAppOfArity ``Or 2 || dW.isForall then
                try gU ← gU.replaceLocalDeclDefEq d.fvarId dW catch _ => pure ()
        setGoals [gU]
        evalTactic (← `(tactic| first | grind | assumption | rfl | (left; assumption) | (right; assumption) | (constructor <;> assumption)))
      let curWhnf ← cur.withContext (whnf (← cur.getType))
      if curWhnf.isAppOfArity ``Eq 3 then
        match ← applyRegisteredExt cur with
        | some sgs =>
          for sg in sgs do closeOne sg
          setGoals []
        | none =>
          closeOne cur
      else
        closeOne cur
      let pf ← instantiateMVars mvar
      if pf.hasExprMVar || pf.hasSorry then
        throwError "unverified"
      setGoals savedGoals
    catch _ =>
      setGoals savedGoals
      throwErrorAt propStx "post-close conclusion '{← ppExpr claimType}' could not be verified"

/-- Shared implementation for forward derivation / goal-closing English steps. -/
private def elabForwardStep (factStxs : Array Syntax) (propStx : Syntax)
    (reason : ResolvedReason) (allowPostClose : Bool := false) : TacticM Unit := do
  let tryVerifyInLastClosed : TacticM Bool := do
    if !allowPostClose then return false
    let some closedG ← lastClosedGoalRef.get | return false
    closedG.withContext do
      try
        let termStx ← distillPropToTerm propStx
        let claim ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
        let claim ← instantiateMVars claim
        if ← isDefEq claim (← closedG.getType) then
          return true
        let m ← mkFreshExprSyntheticOpaqueMVar claim
        let savedG ← getGoals
        setGoals [m.mvarId!]
        let ok ← try
          let curD ← dsimpGoalWithRegistry m.mvarId!
          replaceMainGoal [curD]
          evalTactic (← `(tactic| first | assumption | rfl | (constructor <;> assumption) | grind (splits := 0)))
          pure true
        catch _ => pure false
        setGoals savedG
        return ok
      catch _ => return false
  if (← getGoals).isEmpty then
    if allowPostClose && factStxs.isEmpty then
      if ← tryVerifyInLastClosed then
        return ()
      verifyPostCloseRestatement propStx reason
      return ()
    else
      throwError "no goals to be solved"
  let _unused_marker : Unit := ()
  withMainContext do
    let savedMsgs := (← getThe Core.State).messages
    let (resolvedFacts, claimType) ←
      try
        let rf ← factStxs.mapM resolveCitedFact
        let ct ← elabDistillProp propStx
        let curMsgs := (← getThe Core.State).messages
        if curMsgs.toList.length > savedMsgs.toList.length && curMsgs.hasErrors then
          if ← tryVerifyInLastClosed then
            modifyThe Core.State fun st => { st with messages := savedMsgs }
            return ()
        pure (rf, ct)
      catch e =>
        if ← tryVerifyInLastClosed then
          modifyThe Core.State fun st => { st with messages := savedMsgs }
          return ()
        throw e
    if allowPostClose && factStxs.isEmpty && (← matchesClosedSubgoal claimType) then
      return ()
    let pf ← proveClaimWithAudit claimType resolvedFacts reason
    let g ← getMainGoal
    let target ← g.getType
    if ← isDefEq claimType target then
      g.assign pf
      replaceMainGoal []
      recordGoalClosed g
    else
      let hypName ← mkFreshHypName "h"
      let g1 ← g.assert hypName claimType pf
      let (_, g2) ← g1.intro1P
      replaceMainGoal [g2]

/-- Introduce one assumption `expected` from an implication goal, or confirm it is already in context. -/
private partial def assumeOneProp (item : Syntax) (expected : Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t ← g.getType
  let tWhnf ← whnf t
  if !tWhnf.isArrow then
    -- If `expected` is a conjunction, recursively check/split each conjunct
    let expWhnf ← whnf expected
    if expWhnf.isAppOfArity ``And 2 then
      assumeOneProp item expWhnf.appFn!.appArg!
      assumeOneProp item expWhnf.appArg!
      return ()
    -- Otherwise check if it's an `Or` branch or an established local hypothesis
    if ← enterOrBranch expected then
      return ()
    let _ ← resolveCitedFact item (allowRfl := false)
    return ()
  -- Goal is an implication `dom → body`
  let dom := tWhnf.bindingDomain!
  if ← isDefEq dom expected then
    let hypName ← mkFreshHypName "h"
    let (_, g') ← g.intro hypName
    replaceMainGoal [g']
    return ()
  -- If `expected` is a conjunction `P ∧ Q`, introduce `P` then `Q` across nested arrows `P → Q → ...`
  let expWhnf ← whnf expected
  if expWhnf.isAppOfArity ``And 2 then
    assumeOneProp item expWhnf.appFn!.appArg!
    assumeOneProp item expWhnf.appArg!
    return ()
  throwErrorAt item "expected assumption '{← ppExpr dom}', but proof wrote '{← ppExpr expected}'"

/-- Helper to split a goal via `Set.ext` (for `=`) or `Iff.intro` (for `↔`). -/
private def splitGoalExtOrIff : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tgtWhnf ← whnf (← g.getType)
  if tgtWhnf.isAppOfArity ``Eq 3 then
    match ← applyRegisteredExt g with
    | some subgoals => replaceMainGoal subgoals
    | none => throwError "no registered extensionality lemma applies to '{← ppExpr tgtWhnf}'"
  else if tgtWhnf.isAppOfArity ``Iff 2 then
    let subgoals ← g.apply (← mkConstWithFreshMVarLevels ``Iff.intro)
    recordImplicitDetail "split" "Split biconditional into two directions." "apply Iff.intro"
    replaceMainGoal subgoals
  else
    throwError "cannot split goal '{← ppExpr tgtWhnf}' into mutual inclusions or directions"

/-! ## Canonical Spike Tactic Elaborators -/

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

@[tactic dtLetMem] def elabDtLetMem : Tactic := fun stx =>
  introMemCore ⟨stx[1]⟩ ⟨stx[3]⟩

@[tactic dtLetVar] def elabDtLetVar : Tactic := fun stx =>
  withMainContext do
    let xId : Ident := ⟨stx[1]⟩
    let tyOpt := stx[2]
    let g ← getMainGoal
    let target ← g.getType
    let targetWhnf ← whnf target
    let (g, targetWhnf) ←
      if targetWhnf.isAppOfArity ``Eq 3 then
        match ← applyRegisteredExt g with
        | some subgoals =>
          replaceMainGoal subgoals
          let g0 ← getMainGoal
          pure (g0, ← g0.withContext (whnf (← g0.getType)))
        | none => pure (g, targetWhnf)
      else pure (g, targetWhnf)
    if !targetWhnf.isForall then
      throwError "cannot introduce '{xId.getId}': current goal '{← ppExpr target}' is not universally quantified"
    if !tyOpt.isNone then
      let tyStx := tyOpt[1]
      let expectedTy ← Tactic.elabTerm tyStx none
      if !(← isDefEq targetWhnf.bindingDomain! expectedTy) then
        throwError "expected type '{← ppExpr targetWhnf.bindingDomain!}', got '{← ppExpr expectedTy}'"
    let (_, g') ← g.intro xId.getId
    replaceMainGoal [g']

@[tactic dtAssume] def elabDtAssume : Tactic := fun stx =>
  withMainContext do
    let items := extractFactList stx[2]
    for item in items do
      let expected ← Tactic.elabTermEnsuringType item (mkSort Level.zero)
      assumeOneProp item (← instantiateMVars expected)

@[tactic dtBecauseHave] def elabDtBecauseHave : Tactic := fun stx => do
  let reason ← resolveReasonOpt stx[8]
  elabForwardStep (extractFactList stx[2]) stx[7] reason

@[tactic dtSinceArb] def elabDtSinceArb : Tactic := fun stx => do
  elabForwardStep #[] stx[6] .none (allowPostClose := true)

@[tactic dtSinceDirect] def elabDtSinceDirect : Tactic := fun stx => do
  let reason ← resolveReasonOpt stx[5]
  elabForwardStep (extractFactList stx[2]) stx[4] reason

@[tactic dtWeHave] def elabDtWeHave : Tactic := fun stx => do
  let reason ← resolveReasonOpt stx[4]
  elabForwardStep #[] stx[3] reason

@[tactic dtTherefore] def elabDtTherefore : Tactic := fun stx => do
  let reason ← resolveReasonOpt stx[3]
  elabForwardStep #[] stx[2] reason (allowPostClose := true)

/-! ## Compositional `dtSentence` Elaborator (`distill_discourse` + `distill_clause`) -/

/-- Process one `distill_discourse` prefix, returning any carried `ResolvedReason`. -/
private def elabDiscourse (d : Syntax) : TacticM ResolvedReason := do
  if d.isOfKind ``ddByDef || d.isOfKind ``ddByDefLower then
    let wordsNode := d[4]
    let phrase := phraseNodeToString wordsNode
    let (declName, _) ← resolvePhraseDecl wordsNode phrase
    return .definition wordsNode declName
  else if d.isOfKind ``ddByPhrase then
    let wordsNode := d[1]
    let phrase := phraseNodeToString wordsNode
    let (declName, kind) ← resolvePhraseDecl wordsNode phrase
    match kind with
    | .theorem => return .theoremRef wordsNode declName
    | _ => return .definition wordsNode declName
  else if d.isOfKind ``ddToShow then
    -- `To show P, ...`: if current goal is an equality or `↔` and `P` is one side, split it first
    if !(← getGoals).isEmpty then
      let propStx := d[2]
      let g ← getMainGoal
      let tgtWhnf ← g.withContext (whnf (← g.getType))
      if tgtWhnf.isAppOfArity ``Eq 3 || tgtWhnf.isAppOfArity ``Iff 2 then
        let desired ← elabDistillProp propStx
        if !(← g.withContext (isDefEq tgtWhnf desired)) then
          try splitGoalExtOrIff catch _ => pure ()
    return .none
  else if d.isOfKind ``ddDirection then
    -- `(⇒)` / `(⇐)`: split `↔` if not yet split
    if !(← getGoals).isEmpty then
      let g ← getMainGoal
      let tgtWhnf ← g.withContext (whnf (← g.getType))
      if tgtWhnf.isAppOfArity ``Iff 2 then
        splitGoalExtOrIff
    return .none
  else
    -- Pure discourse markers (`First,`, `Conversely,`, `For the forward inclusion,`, `Case 1:`, etc.)
    return .none

/-- Extract the claimed `distill_prop` from a simple bare/lead claim clause, if any. -/
private partial def extractClaimProp? (c : Syntax) : Option Syntax :=
  if c.isOfKind ``dscBareClaim then some c[2]
  else if c.isOfKind ``dscClause then extractClaimProp? c[0]
  else if c.isOfKind ``dcLeadClaim then some c[3]
  else if c.isOfKind ``dcCausal then some c[4]
  else none

/-- Elaborate a single `distill_clause` given an optional reason carried from a leading `By ...` prefix. -/
private partial def elabClause (c : Syntax) (prefixReason : ResolvedReason := .none) : TacticM Unit := do
  if c.isOfKind ``dcLetMem then
    let xId : Ident := ⟨c[5]⟩
    let setTerm : TSyntax `term := ⟨c[7]⟩
    let isFix := (c[0].reprint.getD "").trimAscii.toString.toLower == "fix" || !c[1].isNone
    introMemCore xId setTerm (allowExistsElim := isFix)
  else if c.isOfKind ``dcLetArbOf then
    introMemCore ⟨c[1]⟩ ⟨c[7]⟩
  else if c.isOfKind ``dcLetArbSuchThat then
    let x1 : Ident := ⟨c[1]⟩
    let x2 : Ident := ⟨c[8]⟩
    if x1.getId != x2.getId then
      throwErrorAt x2 "variable mismatch: introduced '{x1.getId}' but membership wrote '{x2.getId}'"
    introMemCore x1 ⟨c[10]⟩
  else if c.isOfKind ``dcLetArbAndAssume then
    let x1 : Ident := ⟨c[1]⟩
    let x2 : Ident := ⟨c[9]⟩
    if x1.getId != x2.getId then
      throwErrorAt x2 "variable mismatch: introduced '{x1.getId}' but membership wrote '{x2.getId}'"
    introMemCore x1 ⟨c[11]⟩
  else if c.isOfKind ``dcLetArbBare then
    withMainContext do
      let xId : Ident := ⟨c[1]⟩
      let g ← getMainGoal
      let tgtWhnf ← whnf (← g.getType)
      if tgtWhnf.isForall then
        let (_, g') ← g.intro xId.getId
        replaceMainGoal [g']
      else if tgtWhnf.isAppOfArity ``Eq 3 then
        splitGoalExtOrIff
        let g2 ← getMainGoal
        let (_, g3) ← g2.intro xId.getId
        replaceMainGoal [g3]
      else
        throwError "cannot introduce '{xId.getId}': goal '{← ppExpr tgtWhnf}' is not universally quantified"
  else if c.isOfKind ``dcAssumeProp then
    let propStx := c[3]
    let termStx ← distillPropToTerm propStx
    let expected ← elabDistillProp propStx
    let g ← getMainGoal
    let tgtWhnf ← g.withContext (whnf (← g.getType))
    if !tgtWhnf.isArrow then
      if ← enterOrBranch expected then
        return ()
    assumeOneProp termStx.raw expected
    let propInner := if propStx.isOfKind choiceKind && propStx.getNumArgs > 0 then propStx[0] else propStx
    if propInner.isOfKind ``dpExistsSuchThat then
      let xId : Ident := ⟨propInner[4]⟩
      let gNow ← getMainGoal
      let lctx ← gNow.withContext getLCtx
      for d in lctx.decls.toList.reverse.filterMap id do
        if !d.isImplementationDetail then
          let isEx ← gNow.withContext do
            let dWhnf ← whnf d.type
            if dWhnf.isAppOf ``Exists then
              isDefEq dWhnf (← whnf expected)
            else pure false
          if isEx then
            let hNm ← gNow.withContext (mkFreshHypName s!"h{xId.getId}")
            let hId := mkIdent d.userName
            let hNewId := mkIdent hNm
            evalTactic (← `(tactic| cases $hId:ident with | intro $xId:ident $hNewId:ident => ?_))
            recordImplicitDetail "unpack"
              s!"Unpack existential witness {xId.getId} from assumption."
              s!"rcases {d.userName} with ⟨{xId.getId}, {hNm}⟩"
            break
  else if c.isOfKind ``dcBothInclusions || c.isOfKind ``dcToProveEquality || c.isOfKind ``dcBothDirections || c.isOfKind ``dcWeApplyExt then
    splitGoalExtOrIff
  else if c.isOfKind ``dcShowConj then
    withMainContext do
      let g ← getMainGoal
      let tgtWhnf ← whnf (← g.getType)
      if tgtWhnf.isAppOfArity ``Eq 3 then
        splitGoalExtOrIff
      else if tgtWhnf.isAppOfArity ``And 2 then
        let subgoals ← g.apply (← mkConstWithFreshMVarLevels ``And.intro)
        replaceMainGoal subgoals
      else
        throwError "cannot split goal '{← ppExpr tgtWhnf}'"
  else if c.isOfKind ``dcSuffices then
    withMainContext do
      let propStx := c[5]
      let newGoalType ← elabDistillProp propStx
      let g ← getMainGoal
      let target ← g.getType
      if ← isDefEq target newGoalType then
        let g' ← g.replaceTargetDefEq newGoalType
        replaceMainGoal [g']
      else
        let implType := mkForall `h .default newGoalType target
        let pf ← proveClaimWithAudit implType #[] prefixReason
        let newGoal ← mkFreshExprSyntheticOpaqueMVar newGoalType
        g.assign (mkApp pf newGoal)
        replaceMainGoal [newGoal.mvarId!]
  else if c.isOfKind ``dcTwoCases || c.isOfKind ``dcBecauseTwoCases then
    -- Structural signpost before explicit `Case 1:` / `If P, ...`: verify an `Or` hypothesis exists
    withMainContext do
      let lctx ← getLCtx
      let hasOr ← lctx.decls.toList.filterMap id |>.anyM fun d => do
        if d.isImplementationDetail then return false
        let ty ← whnf d.type
        if ty.isAppOfArity ``Or 2 then return true
        if ty.isAppOfArity ``And 2 then
          return (← whnf ty.appFn!.appArg!).isAppOfArity ``Or 2 || (← whnf ty.appArg!).isAppOfArity ``Or 2
        return false
      if !hasOr then
        throwError "no disjunction hypothesis in context to split into two cases"
  else if c.isOfKind ``dcIfThen then
    let condStx := c[2]
    let bodyClause := c[5]
    withMainContext do
      let g ← getMainGoal
      let tgtWhnf ← whnf (← g.getType)
      -- Case A: Goal is `∀ x, x ∈ S → ...` (or `Eq` splittable via `@[distill_ext]`) and condition is `x ∈ S`
      if (tgtWhnf.isForall && !tgtWhnf.isArrow) || tgtWhnf.isAppOfArity ``Eq 3 then
        let condTerm ← distillPropToTerm condStx
        match condTerm.raw with
        | `($xId:ident ∈ $setTerm) =>
          introMemCore xId setTerm
          elabClause bodyClause prefixReason
          return ()
        | _ => pure ()
      -- Case B: Split or enter a matching `Or` hypothesis branch
      let condProp ← elabDistillProp condStx
      let entered ← enterOrBranch condProp
      if entered then
        elabClause bodyClause prefixReason
      else
        -- Case C: Goal is an implication `P → Q`
        assumeOneProp condStx condProp
        elabClause bodyClause prefixReason
  else if c.isOfKind ``dcOtherwise then
    elabClause c[2] prefixReason
  else if c.isOfKind ``dcEitherInCase then
    let p1Stx := c[1]
    let cl1 := c[6]
    let p2Stx := c[9]
    let cl2 := c[14]
    let p1 ← withMainContext do
      instantiateMVars (← Tactic.elabTermEnsuringType p1Stx (mkSort Level.zero))
    if !(← enterOrBranch p1) then
      throwErrorAt p1Stx "no disjunction hypothesis found for '{← ppExpr p1}'"
    elabClause cl1 prefixReason
    let p2 ← withMainContext do
      instantiateMVars (← Tactic.elabTermEnsuringType p2Stx (mkSort Level.zero))
    let _ ← enterOrBranch p2
    let beforeB2 ← getGoals
    elabClause cl2 prefixReason
    if c.getNumArgs > 15 then
      for pair in c[15].getArgs do
        if pair.getNumArgs >= 2 then
          let curG ← getGoals
          if curG.length < beforeB2.length then
            let closedG? := (← lastClosedGoalRef.get) <|> beforeB2.head?
            if let some closedG := closedG? then
              if let some propStx := extractClaimProp? pair[1] then
                let ok ← closedG.withContext do
                  try
                    let termStx ← distillPropToTerm propStx
                    let claim ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
                    isDefEq (← instantiateMVars claim) (← closedG.getType)
                  catch _ => pure false
                if ok then continue
          elabClause pair[1] .none
  else if c.isOfKind ``dcSinceArb then
    elabForwardStep #[] c[5] prefixReason (allowPostClose := true)
  else if c.isOfKind ``dcCausal then
    let facts := extractFactList c[1]
    let propStx := c[4]
    let trailReason ← resolveReasonOpt c[5]
    let reason := match trailReason with | .none => prefixReason | r => r
    elabForwardStep facts propStx reason (allowPostClose := true)
  else if c.isOfKind ``dcUsingWitness then
    elabForwardStep #[] c[4] prefixReason (allowPostClose := true)
  else if c.isOfKind ``dcApplyingAssumption then
    elabForwardStep #[] c[4] prefixReason (allowPostClose := true)
  else if c.isOfKind ``dcCombiningIncl then
    elabForwardStep #[] c[4] prefixReason (allowPostClose := true)
  else if c.isOfKind ``dcSetsEqual then
    if (← getGoals).isEmpty then
      return ()
    withMainContext do
      let g ← getMainGoal
      let tgt ← g.getType
      let pf ← proveClaimWithAudit tgt #[] prefixReason
      g.assign pf
      replaceMainGoal []
  else if c.isOfKind ``dcDone then
    if (← getGoals).isEmpty then return ()
    withMainContext do
      let g ← getMainGoal
      let pf ← proveClaimWithAudit (← g.getType) #[] prefixReason
      g.assign pf
      replaceMainGoal []
  else if c.isOfKind ``dcLeadClaim then
    let propStx := c[3]
    let trailReason ← resolveReasonOpt c[4]
    let reason := match trailReason with | .none => prefixReason | r => r
    elabForwardStep #[] propStx reason (allowPostClose := true)
  else if c.isOfKind ``dscClause then
    elabClause c[0] prefixReason
  else if c.isOfKind ``dscBareClaim then
    let byDefOpt := c[0]
    let modOpt := c[1]
    let propStx := c[2]
    let trailReason ← resolveReasonOpt c[3]
    let leadReason ←
      if byDefOpt.isNone then pure prefixReason
      else
        let wordsNode := byDefOpt[4]
        let phrase := (wordsNode.reprint.getD "").trimAscii.toString
        let (declName, _) ← resolvePhraseDecl wordsNode phrase
        pure (.definition wordsNode declName)
    let reason := match trailReason with | .none => leadReason | r => r
    -- If this is a bare `Case 1: x ∈ B.` (prop matches an `Or` branch), enter that branch!
    if !(← getGoals).isEmpty && byDefOpt.isNone && modOpt.isNone && trailReason matches .none then
      let savedMsgs := (← getThe Core.State).messages
      let maybeBranch? ← try
        let b ← elabDistillProp propStx
        let curMsgs := (← getThe Core.State).messages
        if curMsgs.toList.length > savedMsgs.toList.length && curMsgs.hasErrors then
          modifyThe Core.State fun st => { st with messages := savedMsgs }
          pure none
        else
          pure (some b)
      catch _ =>
        modifyThe Core.State fun st => { st with messages := savedMsgs }
        pure none
      if let some maybeBranch := maybeBranch? then
        let g ← getMainGoal
        let tgt ← g.getType
        if !(← g.withContext (isDefEq maybeBranch tgt)) then
          if ← enterOrBranch maybeBranch then
            return ()
    elabForwardStep #[] propStx reason (allowPostClose := true)
  else
    throwErrorAt c "unsupported Distill proof clause"



/-- Run linked follow-up clauses in a compound sentence. If a prior clause already closed the
active subgoal (e.g. `x ∈ A ∧ x ∈ A` closed `x ∈ A ∩ A`, followed by `, so x ∈ A ∩ A.`),
verify the trailing restatement against the closed subgoal's own local context so bound variables
like `x` remain in scope. -/
private def runLinkedPairs (linkedPairs : Array Syntax) (prevGoal? : Option MVarId)
    (prevGoalCount : Nat) : TacticM Unit := do
  let mut lastGoal? := prevGoal?
  let mut lastCount := prevGoalCount
  for pair in linkedPairs do
    if pair.getNumArgs >= 2 then
      let sub := pair[1]
      let curGoals ← getGoals
      if curGoals.length < lastCount then
        -- The previous clause closed the active subgoal; check if `sub` is a restatement of it
        let closedG? := (← lastClosedGoalRef.get) <|> lastGoal?
        if let some closedG := closedG? then
          if let some propStx := extractClaimProp? sub then
            let ok ← closedG.withContext do
              try
                let termStx ← distillPropToTerm propStx
                let claim ← Tactic.elabTermEnsuringType termStx (mkSort Level.zero)
                let claim ← instantiateMVars claim
                if ← isDefEq claim (← closedG.getType) then
                  return true
                let claimWhnf ← whnf claim
                return claimWhnf.isForall
              catch _ => pure false
            if ok then
              continue
      lastGoal? := curGoals.head?
      lastCount := curGoals.length
      elabClause sub .none

@[tactic dtSentencePrefixed] def elabDtSentencePrefixed : Tactic := fun stx => do
  let discourses := stx[0].getArgs
  let mainClause := stx[1]
  let linkedPairs := stx[2].getArgs
  let mut reason : ResolvedReason := .none
  for d in discourses do
    let r ← elabDiscourse d
    match r with
    | .none => pure ()
    | _ => reason := r
  let beforeGoals ← getGoals
  elabClause mainClause reason
  runLinkedPairs linkedPairs beforeGoals.head? beforeGoals.length

@[tactic dtSentence] def elabDtSentence : Tactic := fun stx => do
  let mainClause := stx[0]
  let linkedPairs := stx[1].getArgs
  if (← getGoals).isEmpty && !linkedPairs.isEmpty then
    let lastPair := linkedPairs.back!
    if lastPair.getNumArgs >= 2 then
      elabClause lastPair[1] .none
      return ()
  let beforeGoals ← getGoals
  elabClause mainClause .none
  runLinkedPairs linkedPairs beforeGoals.head? beforeGoals.length

end Distill.English
