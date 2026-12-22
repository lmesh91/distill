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

/-- Run a tactic that was written as text, so that what is recorded is what happened. -/
private def runWritten (ref : Syntax) (lean : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic lean with
  | .ok tactic => withEnableInfoTree false <| withoutRecover <| evalTactic tactic
  | .error e => throwErrorAt ref e

/-- The facts can now be read where they hold, which is what hovering over them needs. -/
private def showFacts (facts : Array Syntax) : TacticM Unit := withMainContext do
  for fact in facts do discard <| Tactic.elabTermEnsuringType fact (mkSort .zero)

/-- Take apart a proof of `u.statement`, which `h` is the only new hypothesis for. -/
private def unpackProof (ref : Syntax) (u : Unpacking) (proof : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let name := `_distill_exists
  let (_, g) ← (← g.assert name u.statement proof).intro1P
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

private def elabObtainWith (ref : Syntax) (move : Move Syntax SaidReason)
    (prefixReason : ResolvedReason) (steps : Array Syntax) : TacticM Unit := do
  let .obtain objects facts sources said := move | throwUnsupportedSyntax
  let given ← match said.given? with
    | some given => resolveReasonOpt (mkNullNode #[given])
    | none => pure prefixReason
  let (reason, extra, followUps) ← inspectParens said.notes given
  let names := objects.map (·.getId.eraseMacroScopes)
  let resolved ← (sources ++ extra).mapM resolveCitedFact
  withMainContext do
    let before ← getLCtx
    let finish : TacticM Unit := do
      showFacts facts
      recordUnsaid before facts
      followUps.forM elabClause
    if steps.isEmpty && reason matches .none then
      -- Usually the sentence takes apart something that is already known.
      let known ← if resolved.isEmpty then
          return (← knownFacts).map fun d => (d.type, mkFVar d.fvarId)
        else pure (resolved.map fun f => (f.prop, f.pf))
      for (type, proof) in known do
        if let some u ← unpacking? type names facts then
          let lean ← formatCleanProofTerm proof
          unpackProof ref u proof
          let isExplicit := (← instantiateMVars type).consumeMData == u.statement
          recordAdmittedDependency proof
          recordLeanTactic <| if isExplicit then s!"obtain {u.pattern} := {lean}"
            else s!"have {u.pattern} : {← ppExprOneLine u.statement} := {lean}"
          return ← finish
    if facts.isEmpty then
      throwErrorAt ref "nothing before this says that there is such an element"
    -- Otherwise it has to be shown that there is something like it.
    let conjunction ← facts.pop.foldrM (init := (⟨facts.back!⟩ : Term)) fun fact rest => `($(⟨fact⟩) ∧ $rest)
    let statement ← names.foldrM (init := conjunction) fun x body => `(∃ $(mkIdent x):ident, $body)
    let claim ← instantiateMVars (← Tactic.elabTermEnsuringType statement (mkSort .zero))
    let (proof, evidence) ← { claim, facts := resolved, reason : Obligation }.prove ref steps
    let some u ← unpacking? claim names facts | throwErrorAt ref "this does not say what to choose"
    unpackProof ref u proof
    if proof.hasSorry then
      let step := (← getGoalTracking).currentStepIdx
      for d in ← withMainContext getLCtx do
        if !before.contains d.fvarId then
          modifyGoalTracking fun gt => { gt with admittedFVars := gt.admittedFVars.insert d.fvarId step }
    recordWithEvidence s!"obtain {u.pattern} : {← ppExprOneLine claim}" evidence
    finish

@[distill_clause Move.obtain]
def elabObtain : ClauseElab := onMove fun ref move prefixReason =>
  elabObtainWith ref move prefixReason #[]

@[distill_indented_section Move.obtain]
def elabObtainWithProof : IndentedBlockElab := fun ref steps => do
  let some move := readHeader? (← getEnv) ref (fun
    | m@(.obtain ..) => some m
    | _ => none) | return ()
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  elabObtainWith ref move .none steps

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
  let isNew := !v.isFVar || (← v.fvarId!.getUserName) != name
  let (v, g) ← if isNew then
      let (fvar, g) ← (← g.define name type v).intro1P
      recordLeanTactic s!"let {name} : {← ppExprOneLine type} := {lean}"
      pure (mkFVar fvar, g)
    else pure (v, g)
  g.withContext do
    let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appArg! v).headBeta
    g.assign (mkApp4 (mkConst ``Exists.intro target.getAppFn.constLevels!) type target.appArg! v rest)
    replaceMainGoal [rest.mvarId!]
  recordLeanTactic s!"refine ⟨{name}, ?_⟩"

private def elabWitnessWith (ref : Syntax) (move : Move Syntax SaidReason) (steps : Array Syntax) :
    TacticM Unit := do
  let .witness objects values works := move | throwUnsupportedSyntax
  for (x, v) in objects.zip values do takeValue x v
  if !works && steps.isEmpty then return ()
  let g ← getMainGoal
  g.withContext do
    if steps.isEmpty then
      let (proof, evidence) ← { claim := ← g.getType : Obligation }.prove ref steps
      g.assign proof
      replaceMainGoal []
      recordGoalClosed g
      recordLeanTactic <| match evidence with
        | .term lean => s!"exact {lean}"
        | .tactic lean => lean
        | _ => "sorry"
    else
      let rest := (← getGoals).tail
      setGoals [g]
      if ← runBlockOrAdmit ref "This section does not finish" steps then recordGoalClosed g
      setGoals rest

@[distill_clause Move.witness]
def elabWitness : ClauseElab := onMove fun ref move _ => elabWitnessWith ref move #[]

@[distill_indented_section Move.witness]
def elabWitnessWithProof : IndentedBlockElab := fun ref steps => do
  let some move := readHeader? (← getEnv) ref (fun
    | m@(.witness ..) => some m
    | _ => none) | return ()
  if ← syncGoalTrackingDecl then introLeadingBindersAndArrows
  elabWitnessWith ref move steps

end Distill.English
