import Distill.English.Obligations

/-!
# Objects that exist

- `Let k be such that n = 2 * k.` and `Choose x ∈ A such that P.` name something that exists. That it
  exists is a fact in scope, follows from what the sentence says, or is shown under it.
- `Take x = 3.` says what the goal asks for. `x` stands for `3` from then on.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- How to take a fact apart: the pattern, and the statement that it fits. -/
private structure Unpacking where
  pattern : String
  statement : Expr

/-- Take apart a fact of type `type` that says there are `objects` with at least the `facts`. -/
private def unpacking? (type : Expr) (objects : Array Name) (facts : Array Syntax) :
    TacticM (Option Unpacking) := do
  -- The fact can also say things that the writer leaves out.
  for count in [max 1 facts.size : facts.size + 5] do
    let found? ← withoutModifyingState <| Term.withoutErrToSorry <|
      ConnTree.withExistsParts? type objects count fun vars tree => do
        for fact in facts do
          let isPart ← tree.leaves.anyM fun part => do
            let saved ← saveState
            try
              if ← isDefEq part (← Tactic.elabTermEnsuringType fact (mkSort .zero)) then return true
            catch _ => pure ()
            restoreState saved
            return false
          if !isPart then return none
        let mut names := #[]
        for part in tree.leaves do names := names.push (← mkPropHypName part "h" names)
        let vars' := String.join (objects.toList.map (s!"{·}, "))
        let statement ← vars.foldrM (init := conjunction tree) fun x body => do
          mkAppM ``Exists #[← mkLambdaFVars #[x] body]
        return some { pattern := s!"⟨{vars'}{tree.pattern ", " "⟨" "⟩" names}⟩"
                      statement := ← instantiateMVars statement }
    if let some found := found? then return some found
  return none
where
  /-- What the parts say together. They can come from unfolding something. -/
  conjunction : ConnTree → Expr
    | .leaf type => type
    | .node _ left right => mkAnd (conjunction left) (conjunction right)

/-- The facts can now be read where they hold, which is what hovering over them needs. -/
private def showFacts (facts : Array Syntax) : TacticM Unit := withMainContext do
  for fact in facts do discard <| Tactic.elabTermEnsuringType fact (mkSort .zero)

/-- Take apart a proof of `u.statement`, which `h` is the only new hypothesis for. -/
private def unpackProof (ref : Syntax) (u : Unpacking) (pf : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let name := `_distill_exists
  let (_, g) ← (← g.assert name u.statement pf).intro1P
  replaceMainGoal [g]
  runWritten ref s!"obtain {u.pattern} := {name}"

/-- Mention the parts of a fact that the sentence leaves out, since they are now known too. -/
private def recordUnsaid (before : LocalContext) (facts : Array Syntax) : TacticM Unit :=
  withMainContext do
    let mut unsaid := #[]
    for d in ← getLCtx do
      if before.contains d.fvarId || d.isImplementationDetail || !(← isProp d.type) then continue
      let isSaid ← facts.anyM fun fact => withoutModifyingState do
        try isDefEq d.type (← Tactic.elabTermEnsuringType fact (mkSort .zero)) catch _ => pure false
      if !isSaid then unsaid := unsaid.push (← ppExprOneLine d.type, d.userName)
    for (fact, name) in unsaid do
      recordImplicitDetail .unpack s!"We also know that {fact}." s!"-- {name}"

/-- What a sentence without a source can be about: the known facts, the last one first. -/
private def knownFacts : TacticM (Array LocalDecl) := do
  let decls := (← getLCtx).decls.toArray.filterMap id
  (decls.filter (!·.isImplementationDetail)).reverse.filterM (isProp ·.type)

/-- `∃ x y, P ∧ Q` for the objects `x`, `y` and the facts `P`, `Q`. -/
private def existence (objects : Array Name) (facts : Array Syntax) : TacticM Expr := do
  let conjunction ← facts.pop.foldrM (init := (⟨facts.back!⟩ : Term)) fun fact rest =>
    `($(⟨fact⟩) ∧ $rest)
  let statement ← objects.foldrM (init := conjunction) fun x body => `(∃ $(mkIdent x):ident, $body)
  instantiateMVars (← Tactic.elabTermEnsuringType statement (mkSort .zero))

/-- Name objects that exist. The sentence can also be a claim that they do, which may be the goal. -/
private def obtain : AskingElab := fun ref move prefixReason steps => do
  let (objects, facts, sources, said, isClaim) ← match move with
    | .obtain objects facts sources said => pure (objects, facts, sources, said, false)
    | .exist objects facts sources said => pure (objects, facts, sources, said, true)
    | _ => throwUnsupportedSyntax
  let given ← match said.given? with
    | some given => resolveReasonOpt (mkNullNode #[given])
    | none => pure prefixReason
  let (reason, extra, followUps) ← inspectParens said.notes given
  let names := objects.map (·.getId.eraseMacroScopes)
  let resolved ← (sources ++ extra).mapM resolveCitedFact
  if isClaim then
    let isGoal ← withMainContext do isDefEq (← existence names facts) (← getMainTarget)
    if isGoal then
      let needed : Obligation := { claim := ← getMainTarget, facts := resolved, reason }
      needed.closeGoal ref steps
      return ← followUps.forM elabClause
  withMainContext do
    let before ← getLCtx
    let finish : TacticM Unit := do
      showFacts facts
      recordUnsaid before facts
      followUps.forM elabClause
    if steps.isEmpty && reason matches .none then
      -- Usually the sentence takes apart something that is already known.
      let known ← if resolved.isEmpty then
          pure ((← knownFacts).map fun d => (d.type, mkFVar d.fvarId))
        else pure (resolved.map fun f => (f.prop, f.pf))
      for (type, pf) in known do
        if let some u ← unpacking? type names facts then
          let lean ← formatCleanProofTerm pf
          unpackProof ref u pf
          let isExplicit := (← instantiateMVars type).consumeMData == u.statement
          recordAdmittedDependency pf
          let stated ← ppExprOneLine u.statement
          let type := if isExplicit then "" else s!" : {stated}"
          recordLeanTactic s!"obtain {u.pattern}{type} := {lean}"
          return ← finish
    if facts.isEmpty then
      throwErrorAt ref "nothing before this says that there is such an element"
    if !isClaim && steps.isEmpty && resolved.isEmpty then
      -- "Choose an element x of A" also begins a proof about every element of `A`.
      if let #[fact] := facts then
        if (← whnfR (← getMainTarget)).isForall || (← whnf (← getMainTarget)).isForall then
          if let `($x:ident ∈ $set) := fact then return ← introMemCore x set
    -- Otherwise it has to be shown that there is something like it.
    let claim ← existence names facts
    let needed : Obligation := { claim, facts := resolved, reason }
    let (pf, evidence) ← needed.prove ref steps
    let some u ← unpacking? claim names facts | throwErrorAt ref "this does not say what to choose"
    unpackProof ref u pf
    if pf.hasSorry then
      for d in ← withMainContext getLCtx do
        if !before.contains d.fvarId then markUnproved d.fvarId
    needed.record s!"obtain {u.pattern} : {← ppExprOneLine claim}" evidence
    finish

@[distill_clause Move.obtain] def elabObtain := obtain.clause
@[distill_indented_section Move.obtain] def elabObtainWithSteps := obtain.section
@[distill_clause Move.exist] def elabExist := obtain.clause
@[distill_indented_section Move.exist] def elabExistWithSteps := obtain.section

/-! ## Saying what exists -/

/-- `Take x = 3.` for a goal `∃ x, P x`. `x` is an abbreviation, so what is left can be said about
`x` or about `3`. -/
private def takeValue (x value : Syntax) : TacticM Unit := withMainContext do
  let name := x.getId.eraseMacroScopes
  let g ← getMainGoal
  let target ← whnf (← g.getType)
  if !target.isAppOfArity ``Exists 2 then
    throwErrorAt x "the goal {← ppExprOneLine (← g.getType)} does not say that something exists"
  let type := target.appFn!.appArg!
  let v ← instantiateMVars (← Tactic.elabTermEnsuringType value type)
  let lean ← ppExprOneLine v
  let isSame ← if v.isFVar then pure ((← v.fvarId!.getUserName) == name) else pure false
  let (v, g) ← if !isSame then
      let (fvar, g) ← (← g.define name type v).intro1P
      recordLeanTactic s!"let {name} : {← ppExprOneLine type} := {lean}"
      pure (mkFVar fvar, g)
    else pure (v, g)
  g.withContext do
    let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appArg! v).headBeta
    g.assign (mkApp4 (mkConst ``Exists.intro target.getAppFn.constLevels!) type target.appArg! v rest)
    replaceMainGoal [rest.mvarId!]
  recordLeanTactic s!"refine ⟨{name}, ?_⟩"

private def witness : AskingElab := fun ref move _ steps => do
  let .witness objects values works := move | throwUnsupportedSyntax
  for (x, v) in objects.zip values do takeValue x v
  if works || !steps.isEmpty then
    let claim ← (← getMainGoal).getType
    { claim : Obligation }.closeGoal ref steps

@[distill_clause Move.witness] def elabWitness := witness.clause
@[distill_indented_section Move.witness] def elabWitnessWithSteps := witness.section

end Distill.English
