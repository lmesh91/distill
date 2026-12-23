import Distill.English.Obligations

/-!
# Objects that exist

- `Let k be such that n = 2 * k.` and `Choose x ∈ A such that P.` name something that exists. That it
  exists is a fact in scope, follows from what the sentence says, or is shown under it.
- `Take x = 3.` says what the goal asks for. `x` stands for `3` from then on.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

private def elabFact (fact : Term) : TacticM Expr := do
  instantiateMVars (← Tactic.elabTermEnsuringType fact (mkSort .zero))

/-- How to take a fact apart: the pattern, and the statement that it fits. -/
private structure Unpacking where
  pattern : String
  statement : Expr

/-- Take apart a fact of type `type` that says there are `objects` with at least the `facts`. -/
private def unpacking? (type : Expr) (objects : Array Name) (facts : Array Term) :
    TacticM (Option Unpacking) := do
  -- The fact can also say things that the writer leaves out.
  for count in [max 1 facts.size : facts.size + 5] do
    let found? ← withoutModifyingState <| Term.withoutErrToSorry <|
      ConnTree.withExistsParts? type objects count fun vars tree => do
        for fact in facts do
          let some fact ← observing? (elabFact fact) | return none
          if ← tree.leaves.anyM (isDefEq · fact) then continue
          for said in (ConnTree.ofVisible ``And fact).leaves do
            unless ← tree.leaves.anyM (isDefEq · said) do return none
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

/-- Take apart a proof of `u.statement`, which `h` is the only new hypothesis for. -/
private def unpackProof (ref : Syntax) (u : Unpacking) (pf : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let name := `_distill_exists
  let (_, g) ← (← g.assert name u.statement pf).intro1P
  replaceMainGoal [g]
  runWritten ref s!"obtain {u.pattern} := {name}"

/-- Mention the parts of a fact that the sentence leaves out, since they are now known too. -/
private def recordUnsaid (before : LocalContext) (facts : Array Term) : TacticM Unit :=
  withMainContext do
    -- Reading the facts here is also what hovering over them needs.
    let said ← facts.flatMapM fun fact => return (ConnTree.ofVisible ``And (← elabFact fact)).leaves
    for d in ← getLCtx do
      if before.contains d.fvarId || d.isImplementationDetail || !(← isProp d.type) then continue
      unless ← said.anyM fun fact => withoutModifyingState (isDefEq d.type fact) do
        let fact ← (← Formula.of d.type).asFact
        recordImplicitDetail .unpack (say "We also know that {fact}." [("fact", fact)]) s!"-- {d.userName}"

/-- What a sentence says exists. -/
private structure Existence where
  objects : Array Ident
  type? : Option Term := none
  facts : Array Term

/-- Read the objects and facts of a move. Without objects, the only fact is a phrase with both. -/
private def Existence.of (objects facts : Array Syntax) : TacticM Existence := withMainContext do
  if let (#[], #[phrase]) := (objects, facts) then
    let d ← introduced #[] phrase
    return { objects := d.names, type? := d.type?, facts := d.conditions }
  return { objects := objects.map (⟨·⟩), facts := ← facts.mapM (distillPropToTerm ·) }

private def Existence.names (e : Existence) : Array Name := e.objects.map (·.getId.eraseMacroScopes)

/-- `∃ x y, P ∧ Q` for the objects `x`, `y` and the facts `P`, `Q`. -/
private def Existence.claim (e : Existence) : TacticM Expr := withMainContext do
  let conjunction ← e.facts.pop.foldrM (init := e.facts.back?.getD (← `(True))) fun fact rest =>
    `($fact ∧ $rest)
  let type ← e.type?.getDM `(_)
  elabFact (← e.objects.foldrM (init := conjunction) fun x body => `(∃ $x:ident : $type, $body))

/-- What a sentence without a source can be about: the known facts, the last one first. -/
private def knownFacts : TacticM (Array LocalDecl) := do
  let decls := (← getLCtx).decls.toArray.filterMap id
  (decls.filter (!·.isImplementationDetail)).reverse.filterM (isProp ·.type)

/-- Name objects that exist. If no known fact says that they do, `claim?` has to be shown. -/
private def nameObjects (ref : Syntax) (e : Existence) (claim? : Option Expr)
    (sources : Array ResolvedFact) (reason : ResolvedReason) (steps : Array Syntax) :
    TacticM Unit := withMainContext do
  let before ← getLCtx
  if steps.isEmpty && reason matches .none then
    let known ← if sources.isEmpty then
        pure ((← knownFacts).map fun d => (d.type, mkFVar d.fvarId))
      else pure (sources.map fun f => (f.prop, f.pf))
    for (type, pf) in known do
      if let some u ← unpacking? type e.names e.facts then
        let lean ← formatCleanProofTerm pf
        unpackProof ref u pf
        let isExplicit := (← instantiateMVars type).consumeMData == u.statement
        recordAdmittedDependency pf
        let stated ← ppExprOneLine u.statement
        let type := if isExplicit then "" else s!" : {stated}"
        -- `obtain` would remove a fact with a name, and it can still be used.
        let tactic := if pf.isFVar then "have" else "obtain"
        recordLeanTactic s!"{tactic} {u.pattern}{type} := {lean}"
        return ← recordUnsaid before e.facts
  if e.facts.isEmpty then
    throwErrorAt ref "nothing before this says that there is such an element"
  let claim ← claim?.getDM e.claim
  let needed : Obligation := { claim, facts := sources, reason }
  let (pf, evidence) ← needed.prove ref steps
  let some u ← unpacking? claim e.names e.facts
    | throwErrorAt ref "this does not say what to choose"
  unpackProof ref u pf
  if pf.hasSorry then
    for d in ← withMainContext getLCtx do
      if !before.contains d.fvarId then markUnproved d.fvarId
  needed.record s!"obtain {u.pattern} : {← ppExprOneLine claim}" evidence
  recordUnsaid before e.facts

private def obtain : AskingElab := fun ref move prefixReason steps => do
  let .obtain objects facts sources said := move | throwUnsupportedSyntax
  let e ← Existence.of objects facts
  let (sources, reason, followUps) ← readReason sources said prefixReason
  -- "Choose an element x of A" also begins a proof about every element of `A`.
  let isUniversal ← withMainContext do return (← whnf (← getMainTarget)).isForall
  if isUniversal && facts.size == 1 && sources.isEmpty && steps.isEmpty then
    let isKnown ← withMainContext do
      (← knownFacts).anyM fun d => return (← unpacking? d.type e.names e.facts).isSome
    if !isKnown then
      return ← introduce #[if objects.isEmpty then .described #[] facts[0]! else .member facts[0]!]
  nameObjects ref e none sources reason steps
  followUps.forM elabClause

@[distill_clause Move.obtain] def elabObtain := obtain.clause
@[distill_indented_section Move.obtain] def elabObtainWithSteps := obtain.section

/-- A claim that something exists is what was to be shown, or else it names the objects. -/
private def claimExistence (ref : Syntax) (e : Existence) (claim : Expr) (sources : Array Syntax)
    (said : SaidReason) (prefixReason : ResolvedReason) (steps : Array Syntax) : TacticM Unit := do
  let (sources, reason, followUps) ← readReason sources said prefixReason
  if ← withMainContext do isDefEq claim (← getMainTarget) then
    let needed : Obligation := { claim, facts := sources, reason }
    needed.closeGoal ref steps
  else
    -- The claim is a fact as well, and can be used after the objects have names.
    if !(← withMainContext do (← knownFacts).anyM (isDefEq ·.type claim)) then
      let needed : Obligation := { claim, facts := sources, reason }
      let (pf, evidence) ← needed.prove ref steps
      let h ← withMainContext (mkFreshHypName)
      let (fvar, g) ← (← (← getMainGoal).assert h claim pf).intro1P
      replaceMainGoal [g]
      if pf.hasSorry then markUnproved fvar
      needed.record s!"have {h} : {← withMainContext (ppExprOneLine claim)}" evidence
    nameObjects ref e claim #[] .none #[]
  followUps.forM elabClause

/-- The objects that a claim names, if it says "there exists an x such that P" or "P for some x". -/
private def existenceIn? (claim : Syntax) : TacticM (Option (Existence × Expr)) := do
  if (← getGoals).isEmpty then return none
  let e ← if let some (facts, names) := factsAboutSome? claim then
      Existence.of (names.map (mkIdent ·)) facts
    else if let some (phrase, facts) := saidOfSome? claim then
      let some ⟨objects, type?, about⟩ ← observing? (Existence.of #[] #[phrase]) | return none
      pure { objects, type?, facts := about ++ (← facts.mapM (distillPropToTerm ·)) }
    else if (mainReading claim).isOfKind dpExists && (mainReading claim).getNumArgs == 2 then
      Existence.of #[] #[(mainReading claim)[1]]
    else return none
  let isNamed (x : Ident) := (claim.find? fun s => s.isIdent && s.getId == x.getId).isSome
  let lctx ← withMainContext getLCtx
  if e.facts.isEmpty || !e.objects.all isNamed || e.names.any lctx.usesUserName then return none
  let type ← elabDistillProp claim
  return if type.isAppOf ``Exists then some (e, type) else none

private def claim (ref : Syntax) (facts : Array Syntax) (claim : Syntax) (said : SaidReason)
    (prefixReason : ResolvedReason) : TacticM Unit := do
  match ← existenceIn? claim with
  | some (e, type) => claimExistence ref e type facts said prefixReason #[]
  | none => claimWithReason facts claim said prefixReason

@[distill_clause Move.claim]
def elabClaim : ClauseElab := onMove fun ref move prefixReason => do
  let .claim #[it] facts said _ _ := move | throwUnsupportedSyntax
  claim ref facts it said prefixReason

/-- A claim without any words that lead to it: "x ∈ A by the definition of intersection". -/
@[distill_clause dscBareClaim]
def elabBareClaim : ClauseElab := fun c prefixReason =>
  claim c #[] c[1] { given? := c[3][0]?, notes := c[4].getArgs } prefixReason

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

/-- After "Take n = 2", a part `n = 2` of what is left holds because of what `n` is. -/
private partial def dropKnownParts : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let some (p, q) := (← instantiateMVars (← g.getType)).and? | return
  let isKnown (e : Expr) : MetaM Bool := do
    let some (_, a, b) := (← zetaDeltaFVars e (← localValues e)).eq? | return false
    return a == b
  let (isLeft, isRight) := (← isKnown p, ← isKnown q)
  unless isLeft || isRight do return
  let rfl_ (e : Expr) : MetaM Expr := do
    let some (_, a, _) := e.eq? | unreachable!
    mkExpectedTypeHint (← mkEqRefl a) e
  let rest ← mkFreshExprSyntheticOpaqueMVar (if isLeft then q else p)
  if isLeft && isRight then
    g.assign (← mkAppM ``And.intro #[← rfl_ p, ← rfl_ q])
    replaceMainGoal []
    recordGoalClosed g
    return ← recordLeanTactic "exact ⟨rfl, rfl⟩"
  g.assign (← if isLeft then mkAppM ``And.intro #[← rfl_ p, rest] else mkAppM ``And.intro #[rest, ← rfl_ q])
  replaceMainGoal [rest.mvarId!]
  recordLeanTactic (if isLeft then "refine ⟨rfl, ?_⟩" else "refine ⟨?_, rfl⟩")
  dropKnownParts
where
  localValues (e : Expr) : MetaM (Array FVarId) :=
    (collectFVars {} e).fvarIds.filterM fun x => return (← x.getDecl).isLet

/-- "We claim that n = 2 works": each part of the goal holds for these values. -/
private def eachPartHolds : TacticM (String × Phrase) := do
  let lean := "and_intros <;> first | rfl | assumption | decide | omega"
  runWritten .missing lean
  return (lean, "Each part holds for this choice.")

private def witness : AskingElab := fun ref move _ steps => do
  let .witness objects values works := move | throwUnsupportedSyntax
  for (x, v) in objects.zip values do takeValue x v
  if !works && steps.isEmpty then dropKnownParts
  if works || !steps.isEmpty then
    let claim ← (← getMainGoal).getType
    { claim, solver? := some eachPartHolds : Obligation }.closeGoal ref steps

@[distill_clause Move.witness] def elabWitness := witness.clause
@[distill_indented_section Move.witness] def elabWitnessWithSteps := witness.section

end Distill.English
