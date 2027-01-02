import Distill.English.Automation
import Distill.English.Clauses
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
          if ← tree.leaves.anyM (says · fact) then continue
          for said in (ConnTree.ofVisible ``And fact).leaves do
            unless ← tree.leaves.anyM (says · said) do return none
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
  /-- Two equations are compared as they are written, since computing with their numbers can take long. -/
  says (part fact : Expr) : MetaM Bool :=
    let sameRelation := part.isAppOf ``Eq && fact.isAppOf ``Eq
    (if sameRelation then withReducibleAndInstances else id) (isDefEq part fact)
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
      let isSaid (type : Expr) : TacticM Bool := said.anyM fun fact => withoutModifyingState (isDefEq type fact)
      unless (← isSaid d.type) || (← (ConnTree.ofVisible ``And (← instantiateMVars d.type)).leaves.allM isSaid) do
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
    if !isDescription phrase then return ← named phrase
    let d ← introduced #[] phrase
    return { objects := d.names, type? := d.type?, facts := d.conditions }
  -- "Write b = 2 * y, where y is a positive integer"
  let objects ← if objects.isEmpty && facts.size > 1 && !facts.any isDescription then (·.map (mkIdent ·)) <$> newNames facts[0]! else pure (objects.map (⟨·⟩))
  return { objects, facts := ← facts.mapM (distillPropToTerm ·) }
where
  /-- The names that nothing has. A reader does not see the names of facts, so those can be used again. -/
  newNames (claim : Syntax) : TacticM (Array Name) := do
    let isFact (x : Name) : TacticM Bool := do
      let some d := (← getLCtx).findFromUserName? x | return false
      isProp d.type
    let mut names ← unknownNames claim
    for x in claim.topDown do
      if x.isIdent && !names.contains x.getId then if ← isFact x.getId then names := names.push x.getId
    return names
  /-- "n = 2 * k for some integer k" and "a = 2 * k and b = 2 * m" name what is new in them. -/
  named (claim : Syntax) : TacticM Existence := do
    if let some (phrase, facts) := saidOfSome? claim then
      let d := (← introduced #[] phrase).saying (← facts.mapM (distillPropToTerm ·))
      return { objects := d.names, type? := d.type?, facts := d.conditions }
    let names ← newNames claim
    if names.isEmpty then throwErrorAt claim "this does not name anything new"
    return { objects := names.map (mkIdent ·), facts := ← (extractFactList claim).mapM (distillPropToTerm ·) }

private def Existence.names (e : Existence) : Array Name := e.objects.map (·.getId.eraseMacroScopes)

/-- `∃ x y, P ∧ Q` for the objects `x`, `y` and the facts `P`, `Q`. -/
private def Existence.claim (e : Existence) : TacticM Expr := withMainContext do
  let conjunction ← e.facts.pop.foldrM (init := e.facts.back?.getD (← `(True))) fun fact rest =>
    `($fact ∧ $rest)
  let type ← e.type?.getDM `(_)
  let said ← e.objects.foldrM (init := conjunction) fun x body => `(∃ $x:ident : $type, $body)
  let claim ← elabFact said
  askInProof said (some (mkSort .zero)) claim
  return claim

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
    -- "Suppose, for contradiction, that there are a and b with P. Let a and b be such that P": the first of them has its name from there.
    let there := e.names.takeWhile before.usesUserName
    let isAbout (type : Expr) := there.all fun x => (before.findFromUserName? x).any (type.containsFVar ·.fvarId)
    let ways := if there.isEmpty || there.size == e.names.size then #[e.names] else #[e.names, e.names.extract there.size]
    for names in ways do for (type, pf) in known do
      unless names.size == e.names.size || isAbout type do continue
      if let some u ← unpacking? type names e.facts then
        -- "Let k be a natural number such that a = 2k", where the fact that `a` is even is about an integer
        if let (some said, some (``Exists, #[known, _])) := (e.type?, some u.statement.consumeMData.getAppFnArgs) then
          let fits ← withoutModifyingState (do
            try isDefEq (← Term.withoutErrToSorry (Term.elabType said)) known catch _ => pure true)
          unless fits do continue
        if names.size < e.names.size then for x in e.objects.extract 0 there.size do
          if let some d := before.findFromUserName? x.getId then Term.addTermInfo' x d.toExpr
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

/-- "Let k be an integer such that a = 2k", where nothing is to be shown for every `k`: there is such a number, since `a` is even. -/
def nameDescribed (ref : Syntax) (names : Array Syntax) (phrase : Syntax) : TacticM Unit := do
  let d ← withMainContext (introduced (names.map (⟨·⟩)) phrase)
  nameObjects ref { objects := d.names, type? := d.type?, facts := d.conditions } none #[] .none #[]
private def obtain : AskingElab := fun ref move prefixReason steps => do
  let .obtain objects facts sources said := move | throwUnsupportedSyntax
  -- "Let a, b ∈ ℤ" begins a proof about all of them.
  if let (#[], #[claim], #[]) := (objects, facts, sources) then
    if (mainReading claim).isOfKind dpObjects && steps.isEmpty then
      if ← withMainContext do return (← whnf (← getMainTarget)).isForall then return ← introduce #[.fact claim]
  let e ← Existence.of objects facts
  let (sources, reason, followUps) ← readReason sources said prefixReason
  -- "Suppose P, and let a ∈ A", and "Let x ∈ A and y ∈ B"
  if objects.isEmpty && sources.isEmpty && steps.isEmpty && !facts.any isDescription then
    if ← withMainContext do return (← whnf (← getMainTarget)).isForall then
      let claims := facts.flatMap fun fact => let said := mainReading fact; if said.isOfKind dpAnd then listItems said else #[said]
      let lctx ← withMainContext getLCtx
      -- "Let x ∈ A and x ∈ B" begins with an `x`, and then supposes something about it.
      let mut known : Array Name := #[]
      let mut begins : Option (Array (Intro Syntax)) := some #[]
      for said in claims do
        let isKnown (x : Ident) := lctx.usesUserName x.getId || known.contains x.getId
        let names : Array Ident := match Claim.of said with
          | .kind described => (namesInRelation described).map (⟨·⟩)
          | .formula formula => match formula with
            | `($x:ident ∈ $_) => #[x]
            | `($pair ∈ $_) => (namesOfPair? pair).getD #[]
            | _ => #[]
          | _ => #[]
        -- "Let n ∈ ℤ and n > 0": the second part is about what the first one introduces.
        if names.isEmpty && known.isEmpty || names.any (lctx.usesUserName ·.getId) then begins := none
        let isFact := names.isEmpty || said.isOfKind dpObjects || names.any isKnown
        begins := begins.map (·.push (if isFact then .fact said else .member said[0]))
        known := known ++ names.map (·.getId)
      let isThere ← withMainContext do
        (← knownFacts).anyM fun d => return (← unpacking? d.type e.names e.facts).isSome
      if let some items := begins then
        -- "For all x, y ∈ A" has both objects first, and then what is said of them. If the goal begins with something else, this is no "Let" for it.
        let before ← saveState
        try return ← introduce items catch error =>
          let members := items.filterMap fun | .member fact => some fact | _ => none
          undo before
          if members.size ≥ 2 then
            let objects : Array (Intro Syntax) := members.map (.object ·[0] none)
            let facts : Array (Intro Syntax) := items.map fun | .member fact => .fact (mkNode dpTerm #[fact, mkNullNode]) | item => item
            try return ← introduce (objects ++ facts) catch _ => undo before
          -- What is known says that there are such objects.
          unless isThere do throw error
  -- "Choose an element x of A" also begins a proof about every element of `A`.
  let isUniversal ← withMainContext do return (← whnf (← getMainTarget)).isForall
  if isUniversal && facts.size == 1 && (!objects.isEmpty || isDescription facts[0]!) && sources.isEmpty && steps.isEmpty then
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
    -- What it says of the objects is claimed, and not only supposed.
    let last? ← withMainContext do return (← getLCtx).lastDecl
    modifyGoalTracking fun gt => { gt with lastClaim? := last?.map (·.fvarId) }
  followUps.forM elabClause

/-- The objects that a claim names, if it says "there exists an x such that P" or "P for some x". -/
private def existenceIn? (claim : Syntax) : TacticM (Option (Existence × Expr)) := do
  if (← getGoals).isEmpty then return none
  -- In "for some x, y ∈ ℤ, P" only the types show that `y ∈ ℤ` is not the claim.
  let claim ← if hasReadings claim && [dpFor, dpExists].any (mainReading claim).isOfKind then
      withMainContext (chooseReading claim) else pure claim
  let e ← if let some (facts, names) := factsAboutSome? claim then
      Existence.of (names.map (mkIdent ·)) facts
    else if let some (phrase, facts) := saidOfSome? claim then
      let some d ← observing? (withMainContext (introduced #[] phrase)) | return none
      let d := d.saying (← facts.mapM (distillPropToTerm ·))
      pure { objects := d.names, type? := d.type?, facts := d.conditions }
    else if let .thereIs _ #[object] none := Claim.of (mainReading claim) then Existence.of #[] #[object]
    else return none
  let isNamed (x : Ident) := (claim.find? fun s => s.isIdent && s.getId == x.getId).isSome
  let lctx ← withMainContext getLCtx
  if e.facts.isEmpty || !e.objects.all isNamed || e.names.any lctx.usesUserName then return none
  let type ← elabDistillProp claim
  return if type.isAppOf ``Exists then some (e, type) else none

private def claim (ref : Syntax) (facts : Array Syntax) (claim : Syntax) (said : SaidReason)
    (prefixReason : ResolvedReason) : TacticM Unit := do
  -- "x = 2 * a for some a, and y = 2 * b for some b" is two claims that each name something.
  let reading := mainReading claim
  if reading.isOfKind dpAnd && !(← getGoals).isEmpty then
    let parts := listItems reading
    let isGoal ← withMainContext do
      let goal ← getMainTarget
      return (← observing? do isDefEq (← elabDistillProp claim) goal).getD false
    -- "n * n = 2 * k is even" says one thing after the other.
    let isSaidOfResult := reading.getNumArgs == 3 && reading[1].getNumArgs == 0 && reading[2].isOfKind dpSays
    if !isGoal && (isSaidOfResult || (← parts.anyM fun part => return (← existenceIn? part).isSome)) then
      for part in parts do claimOne ref facts part said prefixReason
      return
  claimOne ref facts claim said prefixReason
where claimOne (ref : Syntax) (facts : Array Syntax) (claim : Syntax) (said : SaidReason)
    (prefixReason : ResolvedReason) : TacticM Unit := do
  -- "Then m + 1 is an integer, so m + 1 ≤ m."
  if !(← getGoals).isEmpty then if ← onlySaysType claim then return ← noteClaim (mkConst ``True)
  match ← existenceIn? claim with
  | some (e, type) =>
    noteClaim type
    claimExistence ref e type facts said prefixReason #[]
  | none => claimWithReason facts claim said prefixReason

@[distill_clause Move.claim]
def elabClaim : ClauseElab := onMove fun ref move prefixReason => do
  let .claim #[it] facts said _ _ := move | throwUnsupportedSyntax
  claim ref facts it said prefixReason

/-- A claim without any words that lead to it: "x ∈ A by the definition of intersection". -/
@[distill_clause dscBareClaim]
def elabBareClaim : ClauseElab := fun c prefixReason =>
  claim c (if c[5].getNumArgs == 0 then #[] else (c[5].getArgs.back?.elim #[] extractFactList)) c[1] { given? := c[3][0]?, notes := c[4].getArgs } prefixReason

/-- "The same holds for b": the last claim, with `b` in place of the one object of its kind. -/
scoped syntax (name := dcSameFor)
  (&"The " <|> &"the ") &"same " ((&"holds " <|> (&"is " &"true ")) <|> ((&"argument " <|> &"reasoning ") (&"applies " <|> &"works ")))
  (&"for " <|> &"to ") formulaParser : distill_clause

@[distill_clause dcSameFor] def elabSameFor : ClauseElab := fun ref _ => do
  if (← getGoals).isEmpty then throwErrorAt ref "nothing is left to show"
  withMainContext do
    let some d := (← getGoalTracking).lastClaim?.bind (← getLCtx).find?
      | throwErrorAt ref "it is not clear what holds. Say it"
    let said ← instantiateMVars d.type
    let other ← Term.withoutErrToSorry <| Term.withSynthesize <| Tactic.elabTerm ref.getArgs.back! none
    let type ← inferType other
    let places ← (collectFVars {} said).fvarIds.filterM fun x => do
      return !(← x.getDecl).isImplementationDetail && (← withReducible (isDefEq (← x.getType) type))
    let #[x] := places | throwErrorAt ref "it is not clear what {other} takes the place of. Say what holds for it"
    if other == .fvar x then throwErrorAt ref "that was the last claim already"
    let claim := said.replaceFVar (.fvar x) other
    let shown ← (← Formula.of claim).asClaim
    let found ← proveClaimWithAudit claim #[] .none
    applyOrAssertClaim claim found
    recordImplicitDetail .detail (say "This says that {claim}." [("claim", shown)]) "-- the same" (claims := #[claim])

/-! ## Counterexamples -/

/-- "We give a counterexample." says that something exists for which the claim fails. -/
scoped syntax (name := dcCounterexample)
  ((((&"Here " &"is ") <|> (&"There " &"is ") <|> (&"We " distill_adverb* (&"give " <|> &"provide " <|> &"present " <|> &"exhibit " <|> &"construct ")))
    &"a " &"counterexample")
  <|> ((&"This " <|> (&"The " (&"statement " <|> &"claim "))) &"is " (&"false" <|> (&"not " &"true")))) : distill_clause

@[distill_clause dcCounterexample] def elabCounterexample : ClauseElab := fun ref _ => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let some all ← negated? target | throwErrorAt ref "the goal does not say that something is false"
  let .forallE _ T _ _ ← whnfR all | throwErrorAt ref "the goal does not say that something is false for some object"
  if ← isProp T then throwErrorAt ref "the goal does not say that something is false for some object"
  -- `∃ x y, P ∧ ¬Q` for `¬∀ x y, P → Q`
  let claim? ← forallTelescope (← whnfR all) fun xs Q => do
    let mut body := mkNot Q
    for x in xs.reverse do
      let type ← inferType x
      if ← isProp type then
        if body.containsFVar x.fvarId! then return none
        body := mkAnd type body
      else body ← mkAppM ``Exists #[← mkLambdaFVars #[x] body]
    return some body
  let some claim := claim? | throwErrorAt ref "say what the counterexample is"
  let h ← mkFreshHypName "counterexample"
  let new ← mkFreshExprSyntheticOpaqueMVar claim
  let lean := "intro all; " ++ (← takeApartLean claim h.toString)
  let enough ← mkFreshExprSyntheticOpaqueMVar (mkForall h .default claim target)
  let goals ← getGoals
  setGoals [enough.mvarId!]
  runWritten ref s!"intro {h}; {lean}"
  setGoals goals
  g.assign (mkApp (← instantiateMVars enough) new)
  replaceMainGoal [new.mvarId!]
  recordLeanTactic s!"suffices {h} : {← ppExprOneLine claim} from (by {lean})"
where
  /-- `obtain ⟨x, y, p, q⟩ := h; exact q (all x y p)` -/
  takeApartLean (claim : Expr) (h : String) : MetaM String := do
    let mut e := claim
    let mut objects := #[]
    repeat
      if let some (_, rest) := e.and? then e := rest
      else if e.isAppOfArity ``Exists 2 then
        let .lam _ _ body _ := e.appArg! | break
        e := body
      else break
      objects := objects.push s!"x{objects.size + 1}"
    let all := objects
    return s!"obtain ⟨{", ".intercalate (all.push "q").toList}⟩ := {h}; exact q (all {" ".intercalate all.toList})"

/-! ## Saying what exists -/

/-- "We claim that n = 2 works": each part of the goal holds for these values. -/
private def eachPartHolds : TacticM (String × InWords) := do
  let lean := "and_intros <;> first | rfl | assumption | decide | omega"
  runWritten .missing lean
  return (lean, "Each part holds for this choice.")

@[distill_clause Move.define] def elabDefine : ClauseElab := onMove fun _ move _ => do
  let .define objects values := move | throwUnsupportedSyntax
  defineObjects objects values

/-- "The same argument works if P": in the goal that has `P`, everything else is as before. -/
private def sameCase : AskingElab := fun ref move _ steps => do
  let .sameCase fact := move | throwUnsupportedSyntax
  if (← getGoals).isEmpty then
    -- What came before can have shown this case as well. It still has to be one.
    let some closed := (← getGoalTracking).lastClosedGoal? | throwErrorAt ref "there is no case left to show"
    let isCase ← closed.withContext do
      let P ← instantiateMVars (← Term.withoutErrToSorry <| Tactic.elabTermEnsuringType (← distillPropToTerm fact) (mkSort .zero))
      return (← (← getLCtx).findDeclRevM? fun d => do
        if d.isImplementationDetail then return none
        let tree := ConnTree.ofVisible ``Or (← instantiateMVars d.type)
        if tree matches .leaf _ then return none
        return if ← tree.leaves.anyM fun leaf => withReducible (isDefEq leaf P) then some d else none).isSome
    if isCase then return
    throwErrorAt ref "there is no case left to show"
  let P ← withMainContext (elabDistillProp fact)
  let hasFact (g : MVarId) : TacticM Bool := g.withContext do
    return (← (← getLCtx).findDeclRevM? fun d => do
      return if !d.isImplementationDetail && (← withReducible (isDefEq d.type P)) then some d else none).isSome
  -- A fact that follows in another case does not make that the case where `P` holds.
  let goals ← getGoals
  let branches := (← getGoalTracking).caseBranchGoals
  let some g ← (goals.filter branches.contains).findM? hasFact | throwErrorAt ref "there is no case left where {← withMainContext (ppExprOneLine P)}"
  goToGoal (goals.idxOf g)
  let needed : Obligation := { claim := ← g.withContext (do instantiateMVars (← g.getType)) }
  needed.closeGoal ref steps

@[distill_clause Move.sameCase] def elabSameCase := sameCase.clause
@[distill_indented_section Move.sameCase] def elabSameCaseWithSteps := sameCase.section

private def witness : AskingElab := fun ref move _ steps => do
  let .witness objects values works facts := move | throwUnsupportedSyntax
  -- "Then (x, y) is a solution", where nothing is to be found: that is a claim about these numbers.
  if works && facts.isEmpty && steps.isEmpty && objects.all (·.getId.isAnonymous) && !(← getGoals).isEmpty then
    if ← withMainContext do return (← whnfR (← getMainTarget)).isConstOf ``False then
      let claim := mkNode dpProp #[mkNode dpTerm #[mkNode ``solutionTerm #[mkNullNode values, mkAtomFrom values[0]! "solution", mkAtom ""], mkNullNode]]
      return ← elabForwardStep #[] claim .none
  let (objects, values) ← inOrderOfGoal objects values
  for (x, v) in objects.zip values do takeValue x v
  if ← openCounterexample then
    -- "…, because 3 is not even" is a step after it.
    for fact in ← withMainContext (chooseFacts facts) do elabForwardStep #[] fact .none
    if works || !steps.isEmpty || (!facts.isEmpty && !(← getGoals).isEmpty) then
      let claim ← getMainTarget
      { claim : Obligation }.closeGoal ref steps
    return
  -- "…, since 2 + 3 * 2 = 4 * 2" is a step before it is seen that the values work.
  -- Whoever says why has said that they do.
  let works := works || !facts.isEmpty
  for fact in ← withMainContext (chooseFacts facts) do elabForwardStep #[] fact .none
  if (← getGoals).isEmpty then return
  -- "n = 5 works", when `n` has to be the only one, only says that it is one.
  if works && steps.isEmpty then
    let g ← getMainGoal
    let isUnique ← g.withContext do
      let some (p, q) := (← instantiateMVars (← g.getType)).and? | return none
      return if q.isForall then some (p, q) else none
    if let some (p, q) := isUnique then
      let needed : Obligation := { claim := p, solver? := some eachPartHolds }
      let (pf, evidence) ← needed.prove ref steps
      let h ← g.withContext (mkFreshHypName)
      needed.record s!"have {h} : {← g.withContext (ppExprOneLine p)}" evidence
      let rest ← g.withContext (mkFreshExprSyntheticOpaqueMVar q)
      g.assign (← g.withContext (mkAppM ``And.intro #[pf, rest]))
      replaceMainGoal [rest.mvarId!]
      modifyGoalTracking fun gt => { gt with owed := gt.owed.push q }
      recordLeanTactic s!"refine ⟨{h}, ?_⟩"
      return
  if !works && steps.isEmpty then dropKnownParts
  if works || !steps.isEmpty then
    let claim ← (← getMainGoal).getType
    { claim, solver? := some eachPartHolds : Obligation }.closeGoal ref steps

@[distill_clause Move.witness] def elabWitness := witness.clause
@[distill_indented_section Move.witness] def elabWitnessWithSteps := witness.section

end Distill.English
