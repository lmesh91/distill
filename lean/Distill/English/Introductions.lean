import Distill.English.Automation
import Distill.English.Construct
import Distill.English.KnownGoals
import Distill.English.Suppositions

/-!
# Introducing objects and assumptions

"Let n be an even integer", "Suppose f(a) = f(b)" and other clauses that introduce. The goal says which object is
which, and the step of an induction can still have an object without a name.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- In the step of an induction, call the object that the author has not named yet `name`, as `said` does. Returns
whether there is one. -/
def nameInductionObject (name : Name) (said : Syntax) : TacticM Bool := withMainContext do
  let some h := (← getUnassignedInductionObjects)[0]? | return false
  let old ← h.getUserName
  if old != name then
    let g ← (← getMainGoal).rename h name
    replaceMainGoal [g]
    recordLeanTactic s!"rename {← ppExprOneLine (← h.getType)} => {name}"
  -- Whoever names the number has begun the step.
  let begun ← getMainGoal
  modifyGoalTracking fun gt => { gt with
    awaitedCases := gt.awaitedCases.erase begun
    inductionGoals := gt.inductionGoals.map fun (g, isStep, objects) => (g, isStep, objects.filter (· != h)) }
  withMainContext (noteName said name (.fvar h) (isNew := true))
  return true
where
  getUnassignedInductionObjects : TacticM (Array FVarId) := do
    let lctx ← getLCtx
    return (← getGoalTracking).inductionGoals.flatMap (·.2.2) |>.filter lctx.contains

/-- "We proceed by strong induction on n. Let k be a natural number, and suppose that P m for every m < k." -/
private def nameStrongObject (name : Name) (type? : Option Syntax) : TacticM Bool := withMainContext do
  let lctx ← getLCtx
  let some x := (← getGoalTracking).strongObjects.reverse.find? lctx.contains | return false
  if lctx.usesUserName name then return false
  if let some type := type? then
    unless ← isDefEq (← x.getType) (← Term.withoutErrToSorry <| Tactic.elabTerm type none) do return false
  replaceMainGoal [← (← getMainGoal).rename x name]
  recordLeanTactic s!"rename {← ppExprOneLine (← x.getType)} => {name}"
  modifyGoalTracking fun gt => { gt with strongObjects := gt.strongObjects.filter (· != x) }
  return true

/-- The number of an induction has its type already, and the author can only be right or wrong about it. -/
def checkTypeOf (x : Name) (type : Syntax) (isInduction := true) : TacticM Unit := withMainContext do
  let known ← instantiateMVars (← getLocalDeclFromUserName x).type
  let said ← Term.withoutErrToSorry <| Tactic.elabTerm type none
  unless ← isDefEq known said do 
    let kind (t : Expr) : MessageData := if t.isConstOf ``Nat then "a natural number" else if t.isConstOf ``Int then "an integer" else m!"an element of {t}"
    throwErrorAt type "'{x}' is {kind known}{if isInduction then " in this induction" else ""}, and not {kind said}"

private def introduceObject (xId : Ident) (type? : Option Syntax) : TacticM Unit := do
  introduce
  -- Also if `x` was known already
  unless (← getGoals).isEmpty do withMainContext do
    if let some d := (← getLCtx).findFromUserName? xId.getId then Term.addTermInfo' xId d.toExpr
where introduce : TacticM Unit := do
  if ← nameInductionObject xId.getId xId then
    if let some type := type? then checkTypeOf xId.getId type
    return ()
  withMainContext do
    let g ← getMainGoal
    let goal := g
    -- "Let n ≥ 2", where `n` is known and the goal assumes that: `n` is no new object.
    if let .forallE _ T _ _ := (← instantiateMVars (← g.getType)).consumeMData then
      if let some d := (← getLCtx).findFromUserName? xId.getId then
        if (← isProp T) && !(← isProp d.type) then
          if let some type := type? then checkTypeOf xId.getId type (isInduction := false)
          return ()
    let (g, targetWhnf) ← unfoldEqViaExt g (← whnf (← g.getType))
    if !targetWhnf.isForall then
      -- "Let p be an even prime", when `p` is known: what is said of it has to be known too.
      if let some d := (← getLCtx).findFromUserName? xId.getId then
        let isSame ← match type? with
          | some type => isDefEq d.type (← Term.withoutErrToSorry <| Tactic.elabTerm type none)
          | none => pure true
        if isSame && !(← isProp d.type) then return ()
      if ← nameStrongObject xId.getId type? then return ()
      let left ← inWords (← goal.getType)
      throwError m!"this says nothing about all possible '{xId.getId}': it is left to show that {left}. To show something for every '{xId.getId}' on the \
        way there, say what, as in \"We claim that for every {xId.getId}, …\", and introduce '{xId.getId}' in indented steps under that"
    if let some type := type? then
      let expectedTy ← Term.withoutErrToSorry <| Tactic.elabTerm type none
      if !(← isDefEq targetWhnf.bindingDomain! expectedTy) then
        let domPp ← ppExpr targetWhnf.bindingDomain!
        throwError m!"expected type '{domPp}', got '{← ppExpr expectedTy}'"
    modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push goal }
    let (_, g') ← g.intro xId.getId
    replaceMainGoal [g']; recordMove `intro [("names", toString xId.getId)]

/-- "Suppose f(a) = f(b)" also introduces `a` and `b`, if the goal is about all objects. The goal says
which is which, so the names are the ones that make its first assumption the same as this one. -/
private def introduceNamesOf (propStx : Syntax) : TacticM Unit := withMainContext do
  let names ← unknownNames propStx
  if names.isEmpty || names.size > 4 then return
  if ← introduceWithFacts names then return
  -- "Assume that 3 divides 4 ^ k - 1" names the number in the step of an induction.
  if h : names.size = 1 then if ← nameInductionObject names[0] propStx then return
  let g ← getMainGoal
  modifyGoalTracking fun gt => { gt with generalGoals := gt.generalGoals.push g }
  let (count, isThere) ← forallTelescopeReducing (← g.getType) fun xs _ => do
    let areFacts ← xs.mapM fun x => do isProp (← inferType x)
    let count := areFacts.idxOf true
    return (count, areFacts.contains true)
  unless isThere && count == names.size do return
  -- The names can be in another order than in the goal.
  for order in permutations names.toList do
    let saved ← saveState
    try
      let (_, g') ← g.introN count order
      let fits ← g'.withContext do
        let prop ← Term.withoutErrToSorry <| Term.withSynthesize do
          Term.elabType (← distillPropToTerm propStx (unsaid := .fixed))
        let mut goal ← whnf (← g'.getType)
        if ← isDefEq goal.bindingDomain! prop then return true
        -- "Suppose R x y and R y z", where these are two assumptions
        for part in (ConnTree.ofVisible ``And (← instantiateMVars prop)).leaves do
          unless goal.isArrow do return false
          unless ← isDefEq goal.bindingDomain! part do return false
          goal ← whnf goal.bindingBody!
        return true
      if fits then
        replaceMainGoal [g']
        recordLeanTactic s!"intro {" ".intercalate (order.map toString)}"
        return
      undo saved
    catch _ => undo saved
where
  /-- "Suppose f and g are injective", if the goal is about all injective `f` and all injective `g`, in this order: it introduces both with what is said of
  each, by the names that they have there. What is supposed has to be just that. -/
  introduceWithFacts (names : Array Name) : TacticM Bool := do
    let isFact ← forallTelescopeReducing (← (← getMainGoal).getType) fun xs _ => xs.mapM fun x => do
      return (← x.fvarId!.getUserName, ← isProp (← inferType x))
    let some first := isFact.findIdx? (·.2) | return false
    let some last := isFact.findIdx? fun (x, isFact) => !isFact && x == names.back! | return false
    let objects := (isFact.extract 0 (last + 1)).filter (!·.2) |>.map (·.1)
    unless first < last && objects == names && (isFact[last + 1]?).any (·.2) do return false
    let saved ← saveState
    try
      let mut g ← getMainGoal
      let mut written := #[]
      let mut facts := #[]
      for (x, isFact) in isFact.extract 0 (last + 2) do
        let name ← if isFact then g.withContext (mkFreshHypName s!"h{written.back?.getD x}") else pure x
        let (h, g') ← g.intro name
        g := g'
        written := written.push name
        if isFact then facts := facts.push h
      let isSame ← g.withContext do
        let said ← Term.withoutErrToSorry <| Term.withSynthesize do Term.elabType (← distillPropToTerm propStx (unsaid := .fixed))
        let parts := (ConnTree.ofVisible ``And (← instantiateMVars said)).leaves
        if parts.size != facts.size then return false
        (parts.zip facts).allM fun (part, h) => do isDefEq part (← h.getType)
      if isSame then
        replaceMainGoal [g]
        recordLeanTactic s!"intro {" ".intercalate (written.toList.map toString)}"
        return true
    catch _ => pure ()
    undo saved
    return false
  permutations : List Name → List (List Name)
    | [] => [[]]
    | x :: xs => (permutations xs).flatMap (everywhere x)
  everywhere (x : Name) : List Name → List (List Name)
    | [] => [[x]]
    | y :: ys => (x :: y :: ys) :: (everywhere x ys).map (y :: ·)

/-- A pattern that takes "there is an x such that P and Q" apart and keeps the names in it. -/
partial def patternOfFact (type : Expr) (used : Array Name) : MetaM (String × Array Name) := do
  let type := (← instantiateMVars type).consumeMData
  if type.isAppOfArity ``Exists 2 then
    let .lam x T body _ := type.appArg!.consumeMData | return ("_", used)
    return ← withLocalDeclD x T fun v => do
      let (rest, used) ← patternOfFact (body.instantiate1 v) used
      return (s!"⟨{x}, {rest}⟩", used)
  if let some (p, q) := type.and? then
    let (first, used) ← patternOfFact p used
    let (second, used) ← patternOfFact q used
    return (s!"⟨{first}, {second}⟩", used)
  let h ← mkPropHypName type "h" used
  return (toString h, used.push h)

partial def introduceFact (propStx : Syntax) (canBeCase := false) : TacticM Unit := do
  -- "Assume P k for some k ≥ 0" names the number in the step of an induction, and `k ≥ 0` has to be true.
  if let some (phrase, facts) := saidOfSome? propStx then
    if let some d ← observing? (withMainContext (introduced #[] phrase)) then
      let ofNumber (x : Ident) : TacticM Unit := do
        if let some type := d.type? then checkTypeOf x.getId type
        for condition in d.conditions do
          let claim ← withMainContext do instantiateMVars (← Tactic.elabTermEnsuringType condition (mkSort Level.zero))
          discard <| withMainContext (proveClaimWithAudit claim #[] .none)
        for fact in facts do introduceFact fact
      if let #[x] := d.names then if ← nameInductionObject x.getId propStx then return ← ofNumber x
  introduceNamesOf propStx
  introLeadingAmbientBinders
  let termStx ← distillPropToTerm propStx
  let expected ← elabDistillProp propStx
  let introducedFv? ← assumeOneProp termStx.raw expected canBeCase
  let said := mainReading propStx
  -- "Suppose that n = 2 * k for some integer k"
  if Claim.of said matches .thereIs .. then
    let some xId := (← namesIntroduced propStx)[0]? | return
    let gNow ← getMainGoal
    let unpackFVar (fv : FVarId) : TacticM Bool := do
      let isEx ← gNow.withContext do
        let dWhnf ← whnf (← fv.getDecl).type
        pure (dWhnf.isAppOf ``Exists && (← isDefEq dWhnf (← whnf expected)))
      if !isEx then return false
      let d ← gNow.withContext fv.getDecl
      let hNm ← gNow.withContext (mkFreshHypName s!"h{xId.getId}")
      let subgoals ← gNow.cases fv #[{ explicit := true, varNames := [xId.getId, hNm] }]
      replaceMainGoal (subgoals.toList.map (·.mvarId))
      recordMove `obtain [("names", s!"{xId.getId}, {hNm}"), ("proof", toString d.userName)]
      -- The sentence itself names the object, so there is nothing to add for a reader.
      return true
    if !(← match introducedFv? with | some fv => unpackFVar fv | none => pure false) then
      for d in (← gNow.withContext getLCtx).decls.toList.reverse.filterMap id do
        if !d.isImplementationDetail && (← unpackFVar d.fvarId) then break
  -- "Suppose that b = a * k for some integer k and c = b * j for some integer j", also if the goal says "a divides b and b divides c"
  else if said.isOfKind dpAnd && (listItems said).any fun item => (saidOfSome? item).isSome || (mainReading item).isOfKind dpExists then withMainContext do
    let some d ← (← getLCtx).findDeclRevM? fun d => do
      return if !d.isImplementationDetail && (← isProp d.type) && (← instantiateMVars d.type).consumeMData.isAppOfArity ``And 2 && (← isDefEq d.type expected)
        then some d else none
      | return
    let (pattern, _) ← patternOfFact expected #[]
    let lean := s!"obtain {pattern} := {d.userName}"
    let .ok tactic := Parser.runParserCategory (← getEnv) `tactic lean | return
    let fact ← (← Formula.of expected).asFact (allInWords := true)
    withEnableInfoTree false <| withoutRecover <| evalTactic tactic
    recordLeanTactic lean
    recordImplicitDetail .unpack (say "Here we use that {fact}." [("fact", fact)]) lean

/-- Take phrases such as "an even integer n" apart into objects and facts. -/
def introductions (items : Array (Intro Syntax)) (isForAll := false) : TermElabM (Array (Intro Syntax)) :=
  items.flatMapM fun
    | .described names phrase => described (names.map (⟨·⟩)) phrase
    | .fact fact => do
      -- "Suppose that for some x and y, P" begins a proof about all `x` and `y` with `P`.
      if isForAll then if let some (phrase, facts) := saidOfSome? fact then
        let d ← introducedByName #[] phrase
        let lctx ← getLCtx
        unless d.names.any (fun x => lctx.usesUserName x.getId) || d.structure?.isSome do
          return (← described #[] phrase) ++ facts.map .fact
      let facts := extractFactList (mainReading fact)
      let kinds ← facts.mapM newObjects?
      if kinds.all (·.isNone) then return #[.fact fact]
      (facts.zip kinds).flatMapM fun (fact, kind?) => do
        let some (names, phrase) := kind? | return #[.fact fact]
        described names phrase
    | .member fact => do
      -- `y ∈ β` for a type `β` only names an object.
      let `($y:ident ∈ $_) := fact | return #[.member fact]
      return #[match ← typeOfMember? fact with | some t => .object y (some t) | none => .member fact]
    | item => return #[item]
where
  described (names : Array Ident) (phrase : Syntax) : TermElabM (Array (Intro Syntax)) := do
    let d ← introducedByName names phrase
    if let some c := d.structure? then throwErrorAt c "introduce a type in the statement of a theorem"
    return d.names.map (.object ·.raw (d.type?.map (·.raw))) ++ d.conditions.map (.fact ·.raw)
  /-- "x and y are even integers" introduces `x` and `y`, unless they are known. -/
  newObjects? (fact : Syntax) : TermElabM (Option (Array Ident × Syntax)) := do
    let some (names, phrase) ← saysWhatKindHere? (mainReading fact) | return none
    let lctx ← getLCtx
    return if names.any fun x => lctx.usesUserName x.getId then none else some (names, phrase)

/-- "Let A be a subset of a set X" introduces `X` first, as in a statement. See `introducedInSlots`. -/
private def withObjectsInSlots (item : Intro Syntax) : Array (Intro Syntax) × Intro Syntax :=
  let made (before : Array Syntax) := before.map fun d => Intro.described #[] d
  match item with
  | .described names phrase => let (before, phrase) := introducedInSlots phrase; (made before, .described names phrase)
  | .fact fact =>
    if !areAboutKinds fact then (#[], item) else
      let (before, fact) := introducedInSlots fact
      (made before, .fact fact)
  | item => (#[], item)

partial def introduce (items : Array (Intro Syntax)) : TacticM Unit := do
  let parts := items.map withObjectsInSlots
  if parts.any (!·.1.isEmpty) then
    -- What an object is can only be read once the ones that it is said with are there.
    for (before, item) in parts do
      for new in before do introduce #[new]
      introduce #[item]
    return
  skipKnownPart
  discard splitIntoParts
  let isForAll ← withMainContext do
    let .forallE _ T .. ← whnf (← getMainTarget) | return false
    return !(← isProp T)
  for item in ← withMainContext (introductions items isForAll) do
    match item with
    | .object x type? => introduceObject ⟨x⟩ type?
    | .member fact =>
      -- "Let (x, y) ∈ A × B" introduces an element, and says what its parts are called.
      if let some names := namesOfPair? fact[0] then
        let pair ← withMainContext (mkFreshHypName "p")
        introMemCore (mkIdentFrom fact[0] pair) ⟨fact[2]⟩
        let lean := s!"obtain ⟨{", ".intercalate (names.toList.map (toString ·.getId))}⟩ := {pair}"
        let .ok tactic := Parser.runParserCategory (← getEnv) `tactic lean | throwUnsupportedSyntax
        withEnableInfoTree false <| withoutRecover <| evalTactic tactic
        recordLeanTactic lean
        withMainContext do for x in names do discard <| Term.elabTerm x none
        continue
      let `($x:ident ∈ $set) := fact | throwUnsupportedSyntax
      introMemCore x set
    -- "Suppose that n is even" can be one of several cases. "Let k be an integer such that a = 3k" says which `k` is meant.
    | .fact fact => introduceFact fact (canBeCase := items.all (· matches .fact _))
    | .described .. => pure ()

/-- "…, and b an odd integer" -/
@[distill_clause dscObjects] def elabObjects : ClauseElab := fun clause _ => do
  introduce #[.described (listItems clause[0][0]) clause[3]]

end Distill.English
