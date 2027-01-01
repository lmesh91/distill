import Distill.English.Assertion
import Distill.English.Mismatch
import Distill.Informalize.Differences
import Lean
import Distill.Core.Moves
import Distill.English.Syntax

/-!
# What a proposition in English means in Lean

`Distill.English.Grammar` reads a proposition as nodes that follow the grammar of English. Here each
of them becomes a Lean term. Statements (`Statement.lean`) and proof steps (`Clauses.lean`) both use
this, so a sentence means the same in both.

Two kinds of node only get their meaning from the types around them, so they are terms with their
own elaborators:

- `conceptTerm`: words such as "divides", which can mean several definitions.
- `rankedTerm`: a sentence that can be read in several ways. Readings that Lean rejects are dropped,
  and the most ordinary one that is left is used. If two are equally ordinary, that is an error.
-/

namespace Distill.English

open Lean Meta Elab Tactic Distill.Core

/-- Unwrap a parser `choice` node, preferring `prefer?` when present. -/
def unwrapChoice (s : Syntax) (prefer? : Option SyntaxNodeKind := none) : Syntax :=
  if s.isOfKind choiceKind && s.getNumArgs > 0 then
    match prefer? with
    | some k => (s.getArgs.find? (·.isOfKind k)).getD s[0]
    | none => s[0]
  else s

/-- Extract all variable `Ident`s from a `distill_var_list` node. -/
partial def extractVarList (stx : Syntax) : Array Ident :=
  let s := unwrapChoice stx
  if s.isOfKind ``dvlSingle then #[⟨s[0]⟩]
  else if s.isOfKind ``dvlMore then #[⟨s[0]⟩] ++ extractVarList s[2]
  else #[]

/-- Extract the space-joined phrase string from a null-node of `distill_phrase_word` /
`distill_title_word` children. -/
def phraseNodeToString (wordsNode : Syntax) : String :=
  let words := wordsNode.getArgs.toList.map fun w =>
    (w.reprint.getD "").trimAscii.toString
  String.intercalate " " words

/-! ## Terms that types give a meaning

Only the kinds of these nodes matter: the functions below make them, and nobody writes them. -/

/-- `[words, concept, [subject, …]]`: what the words of a concept say about these subjects. -/
syntax (name := conceptTerm) "distill_conceptTerm% " term : term
/-- `[noun, x]`: `x`, which the sentence calls by the noun -/
syntax (name := calledTerm) "distill_calledTerm% " term : term
/-- `[concept, type?]`: the type that a noun names, which is `type?` if the sentence also writes it. -/
syntax (name := conceptType) "distill_conceptType% " term : term
/-- The type of an object: what `B` is in "B ⊆ A", if that is said by saying what `A` is -/
syntax (name := typeOfTerm) "distill_typeOf% " term : term
/-- The readings of a sentence, each with its rank as in `Grammar.readWith`. -/
syntax (name := rankedTerm) "distill_rankedTerm% " term : term
/-- `[formula]`: a formula, with a better message if it is made of words that are not known. -/
syntax (name := formulaTerm) "distill_formulaTerm% " term : term
/-- `[P, [name, …], name]`: `P`, where the last name is a new object too, although the sentence only
says so by joining it to the others: `m > 3` in "for some n and m > 3". -/
syntax (name := newObjectTerm) "distill_newObjectTerm% " term : term
/-- `[[name, …], P, Q]`: `P` if the names are new, and else `Q` -/
syntax (name := ifNewTerm) "distill_ifNewTerm% " term : term
/-- `[described]`: see `introducedInSlots`. -/
syntax (name := newInSlot) "distill_newInSlot% " term : term
/-- "the set of even integers" -/
syntax (name := objectsAsSet) "distill_setOf% " term : term
/-- `[letter, meaning, other]`: a letter that is a claim by itself, beside claims that are no logic. Nobody means the `f` in "f, g : A → B and h : B → C" so. It has
to be introduced, and is not taken for any proposition. -/
syntax (name := letterAsClaim) "distill_letterAsClaim% " ident term (term)? : term
/-- `[x, P]`: `P`, which only makes sense if the author has said before what `x` is. -/
syntax (name := knownTerm) "distill_knownTerm% " ident term : term
/-- `[P]`: `P`, where the sentence does not say the type of every object. -/
syntax (name := untypedTerm) "distill_untypedTerm% " term : term
/-- `[[message]]`: a reading that makes no sense. -/
syntax (name := failedTerm) "distill_failedTerm% " term : term
/-- `[x]`: `x`, where the sentence says that it is a number of some kind, and may not be one for a mathematician. -/
syntax (name := amongTerm) "distill_amongTerm% " term : term
/-- `[P, T, x, …]`: `P`, where the sentence also says that `x` is an object of type `T`. -/
syntax (name := ofKindTerm) "distill_ofKindTerm% " term : term
/-- `[[number]]`: the facts that were found last, joined. -/
syntax (name := previousTerm) "distill_previousTerm% " term : term
/-- `[P]`: `P` for all names in it that are not known. -/
syntax (name := generalTerm) "distill_generalTerm% " term : term

/-- `[[t, …], words, numbers]`: "(x, y, z) is a solution in positive integers" -/
syntax (name := solutionTerm) "distill_solution% " term : term
/-- `[words, numbers]`: "there is a solution in positive integers" -/
syntax (name := someSolutionTerm) "distill_someSolution% " term : term
/-- `[words, [t, …]]`: that `(t, …)` is smaller than the smallest solution, or with "sum" in the words, that its sum is smaller -/
syntax (name := smallerTerm) "distill_smaller% " term : term
/-- `[words, [t, …]]`: the minimality of `t` -/
syntax (name := minimalityTerm) "distill_minimality% " term : term

/-- `[word, m, [x, …]]`: that the solution `(x, …)` which is chosen here is the one with the smallest `m`. The word says what it is called. Only the step that
chooses it can say what that means: see `WithoutLoss.lean`. -/
syntax (name := smallestTerm) "distill_smallest% " term : term
/-- `[name]`: a side of the equation that the sentence is about, or what is to be shown. See `leftSide`. -/
syntax (name := goalWordTerm) "distill_goalWord% " ident : term
/-- `[P]`, where `P` says that everything is one of several values: and that each of them occurs. See `Solutions.lean`. -/
syntax (name := exactListTerm) "distill_exactList% " term : term

/-- The concepts whose words are in this node. -/
def conceptsOf (env : Environment) (node : Syntax) : Array Concept := Id.run do
  if let some named := node.getArgs.find? (·.isOfKind dcNamed) then
    return named.getArgs.filterMap fun decl => conceptOfName? env decl.getId
  let wordClass := if node.isOfKind dcNoun then WordClass.noun
    else if node.isOfKind dcAdjective then .adjective
    else if node.isOfKind dcOperation then .operation else .verb
  let read (first : String → String) := Id.run do
    let mut key := wordClass.key
    for part in node.getArgs, i in [0:node.getNumArgs] do
      if part.isOfKind dcSlot then key := nextSlot key
      else if let .atom _ w := part then key := nextWord key (if i == 0 then first w else w)
    return conceptsSaid env key
  let found := read id
  if found.isEmpty then read (·.decapitalize) else found

/-- What a kind of set has to have before it can be of this kind: see `operationsBefore`. "Let R be a ring" gives them to `R`, too. -/
def operationsOf (env : Environment) (noun : Syntax) : Array Name :=
  match (conceptsOf env noun).filter (·.sense == .ofType) with
  | #[c] => (c.decl?.map (operationsBefore env ·)).getD #[]
  | _ => #[]

/-- The words of a node, as they are written. -/
def wordsOf (node : Syntax) : String :=
  " ".intercalate (node.getArgs.toList.filterMap fun | .atom _ w => some w | _ => none)

private def slotsOf (node : Syntax) : Array Syntax := node.getArgs.filter (·.isOfKind dcSlot)

/-- What fills a slot: a term, or a noun that names a type. -/
private def elabFiller (stx : Syntax) (type : Expr) : TermElabM Expr :=
  if stx.isOfKind dcNoun then Term.elabTermEnsuringType (mkNode ``conceptType #[stx]) type
  else if type.isSort then do
    -- "An element of the empty set": Lean would also try to turn a set into a type.
    let e ← Term.elabTerm stx type
    unless ← isDefEq (← inferType e) type do throwErrorAt stx "{e} is not a type"
    return e
  else Term.elabTermEnsuringType stx type

/-- What Distill calls the things that the sets of a statement are made of, if nobody has said what they are. One that the author has written is not
Distill's. -/
def ownLetters : Array Name := #[`α, `β, `γ, `ι, `τ]

/-- Whether an object of this type is an element of `x`, a set of these, or a set of sets -/
private def isOfSets (x : Expr) : Expr → Bool
  | .app (.const (.str _ "Set") _) part => isOfSets x part
  | type => type == x

/-- What the sets here are sets of, when nobody says it. Sets of one theorem are parts of one whole, as in every book. That says nothing about the
`A` and `B` of a function `f : A → B`, so only the type that Distill has introduced for this is meant. And if a relation is on it, it is for that
relation: "Let R be a relation. If x = x for some x, …" is not about something that `R` is about. -/
def ambientType? (type : Expr) (forSets := true) : TermElabM (Option Expr) := do
  if !type.isSort || type.isProp then return none
  let { introduced, .. } ← getAround
  for d in ← getLCtx do
    let x := d.userName.eraseMacroScopes
    if d.isImplementationDetail || !ownLetters.contains x || introduced.contains x then continue
    let t ← whnf (← instantiateMVars d.type)
    unless t.isSort && !t.isProp do continue
    if forSets then
      let types ← (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.mapM fun other => instantiateMVars other.type
      -- With sets of it there, too, somebody has said that the relation is about their elements.
      let hasSets := types.any fun type => type.isApp && isOfSets d.toExpr type
      -- Whatever else is on it takes it, whether it is a relation, a set of relations, or something that the author has defined.
      let isTaken ← types.anyM fun type => return type.containsFVar d.fvarId && !isOfSets d.toExpr type && !(← isProp type) && !(← isClass? type).isSome
      if isTaken && !hasSets then continue
    if ← isDefEq type t then return some d.toExpr
  return none

/-- Whether an object of this type is an element of `x`, or a set of such. Of anything else, such as a function or a relation, nobody would think that
it has to do with the sets that are there. -/
private def isElementOrSetOf (x type : Expr) : Bool :=
  type == x || (type.isApp && type.appArg! == x && type.getAppFn matches .const (.str _ "Set") _)

/-- "Two" before one name, or before three, is a mistake that the author has to know about. -/
def checkCount [Monad m] [MonadError m] (words : Syntax) (names : Nat) : m Unit := do
  let counts := [("two", 2), ("three", 3), ("four", 4), ("five", 5)]
  if let some (word, n) := counts.find? fun (w, _) => (words.find? fun s => s.isAtom && s.getAtomVal.trimAscii == w).isSome then
    if n != names then throwErrorAt words "this says '{word}', and the number of names is {names}"

/-- What to say about words that no concept has. -/
private def unknownWords (env : Environment) (node : Syntax) (isNoun : Bool) : String :=
  let words := wordsOf node
  let first := (words.splitOn " ").headD words
  let nouns := similarWords env [.noun] first
  let what := if isNoun then "a kind of object" else "a word"
  if !isNoun && (getConcepts env).nodes.contains (nextWord WordClass.noun.key first) then
    s!"'{words}' needs an article: write '{indefiniteArticle first} {nouns[0]?.getD words}'"
  else
    let similar := if isNoun then nouns ++ similarWords env [.adjective] first else similarWords env [.adjective] first
    let hint := if similar.isEmpty then "" else
      s!". Did you mean {" or ".intercalate (similar.toList.map (s!"'{·}'"))}?"
    -- It is not brought by itself, since a course can define its words in another way.
    let isOfCourse := (words.splitOn " ").any courseWords.contains && !env.header.moduleNames.contains `Distill.Course
    let hint := if isOfCourse then ". Write 'import Distill.Course' instead of 'import Distill' at the top, or define it" else hint
    s!"'{words}' is not {what} that is known here{hint}"

/-- The meaning of a word has letters of its own: the `x` of `∃ x, x ∈ A` for "nonempty". They are no names for the reader, so they are others where the
author has used them. -/
private def withOtherLetters (meaning : Expr) : TermElabM Expr := do
  let { introduced, .. } ← getAround
  let lctx ← getLCtx
  let isTaken (x : Name) : Bool := lctx.usesUserName x || introduced.contains x
  let rec letters : Expr → List Name
    | .lam x t b _ | .forallE x t b _ => x :: letters t ++ letters b
    | .app f a => letters f ++ letters a
    | .mdata _ e => letters e
    | _ => []
  let own := letters meaning.getLambdaBody
  let others := own.eraseDups.foldl (init := ([] : List (Name × Name))) fun others x =>
    if !isTaken x || x.hasMacroScopes then others else
      match [`x, `y, `z, `w, `u, `v].find? fun y => !isTaken y && !own.contains y && !others.any (·.2 == y) with
      | some y => (x, y) :: others
      | none => others
  let other (x : Name) : Name := (others.lookup x).getD x
  let rec rename : Expr → Expr
    | .lam x t b i => .lam (other x) (rename t) (rename b) i
    | .forallE x t b i => .forallE (other x) (rename t) (rename b) i
    | .app f a => .app (rename f) (rename a)
    | .mdata d e => .mdata d (rename e)
    | e => e
  -- The names of what the word is about stay: they say which slot is which.
  let rec body : Expr → Expr
    | .lam x t b i => .lam x t (body b) i
    | e => rename e
  return if own.any isTaken then body meaning else meaning

/-- Whether `type` is one of relations -/
private def goesToProp (type : Expr) : MetaM Bool := forallTelescopeReducing type fun _ to => return to.isProp

/-- The tag of an error that says what is wrong with a word that has been understood, so that no other meaning is tried. -/
private def saysWhy : Name := `Distill.saysWhy

/-- The proof that what `c` is about is as its definition says: "congruent modulo 4" is only defined since 4 is positive. -/
private def knownCondition (c : Concept) (condition : Expr) : TermElabM Expr := do
  -- In `p + 1`, Lean decides only at the end what `1` is, and `grind` needs to know.
  Term.synthesizeSyntheticMVarsNoPostponing
  let condition ← instantiateMVars condition
  try Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTermEnsuringType (← `(by grind)) condition
  catch _ => throwError MessageData.tagged saysWhy <|
    m!"'{c.words}' is only defined if {condition}. Say so in a sentence before this one"

/-- One concept, applied to subjects and to one filler for each slot. -/
private def applyConcept (c : Concept) (subjects fillers : Array Syntax) : TermElabM Expr := do
  let levels ← c.levelParams.mapM fun _ => mkFreshLevelMVar
  let value := (← withOtherLetters c.value).instantiateLevelParams c.levelParams levels
  let (args, infos, _) ← forallMetaTelescope (← inferType value)
  let names ← args.mapM fun a => return (← a.mvarId!.getDecl).userName
  let form := if (c.singular.filter (· matches .slot _)).size == fillers.size then c.singular else c.plural
  let slots := form.filterMap fun | .slot n => some n | _ => none
  for (name, filler) in (c.subjects.zip subjects) ++ (slots.zip fillers) do
    let some i := names.idxOf? name | continue
    let e ← elabFiller filler (← instantiateMVars (← inferType args[i]!))
    unless ← isDefEq args[i]! e do throwErrorAt filler "{e} does not fit here"
  for a in args, info in infos do
    if ← a.mvarId!.isAssigned then continue
    if let some (condition, _) := (← instantiateMVars (← inferType a)).app2? ``autoParam then
      a.mvarId!.assign (← knownCondition c condition)
    else if info.isInstImplicit then
      let type ← instantiateMVars (← inferType a)
      -- What is known to fail has to fail here, so that another meaning can be tried.
      if !type.hasExprMVar then a.mvarId!.assign (← synthInstance type)
      else Term.registerSyntheticMVarWithCurrRef a.mvarId! (.typeClass none)
    else if c.wordClass == .operation then
      -- "The image of A" is under the only function that there is.
      let type ← instantiateMVars (← inferType a)
      let known := (← getLCtx).decls.toArray.filterMap id |>.filter fun d => !d.isImplementationDetail
      let fitting ← known.filterM fun d => withoutModifyingState do
        return !(← Meta.isProp d.type) && !(← whnf d.type).isSort && (← isDefEq type d.type)
      if type.isSort then continue
      if h : fitting.size = 1 then
        discard <| isDefEq type fitting[0].type
        a.mvarId!.assign fitting[0].toExpr
      else if fitting.size > 1 && type.getAppFn.isMVar == false then
        throwError "'{c.words}' can be about {MessageData.orList (fitting.toList.map fun d => m!"{d.toExpr}")}. Say which"
    else if c.sense == .type then
      unless (← instantiateMVars (← inferType a)).isSort do continue
      let made := (← instantiateMVars (mkAppN value args)).headBeta
      if made.isForall && !(← goesToProp made) then
        throwError "this does not say from where to where the function goes. Say it, as in 'function from A to B'"
      let isAboutSets := isOfSets a made
      let some x ← ambientType? (← instantiateMVars (← inferType a)) (forSets := isAboutSets) | do
        if isAboutSets then continue
        throwError "this does not say what '{c.words}' is about. Say it, as in 'relation on A'"
      -- "Let R be a relation" is about one on any set. Beside anything else that is there, it does not say what it has to do with that.
      if !isAboutSets then
        let isUsed ← (← getLCtx).decls.toArray.filterMap id |>.anyM fun d => return !d.isImplementationDetail && (← instantiateMVars d.type).containsFVar x.fvarId!
        if isUsed then throwError "this does not say what '{c.words}' is about. Say it, as in 'relation on A'"
      a.mvarId!.assign x
  instantiateMVars (mkAppN value args).headBeta

/-- What fills a slot: `[2, 3]` in "divisible by 2 and 3", and whether it is joined with "or". -/
private structure Fillers where
  items : Array Syntax
  isOr : Bool
  /-- "in neither A nor B" -/
  isNeither : Bool

private def fillersOf (slot : Syntax) : Fillers :=
  let first := slot[0]
  let slot := if first.isOfKind nullKind then slot.setArgs (slot.getArgs.extract 1 slot.getNumArgs) else slot
  let joiners := slot.getArgs.filter (·.isOfKind nullKind)
  { items := listItems slot, isOr := joiners.any (hasWord · ["or", "nor"])
    isNeither := first.isOfKind nullKind && hasWord first ["neither"] }

private def joinWith (isOr : Bool) (ps : Array Expr) : Expr :=
  match ps.back? with
  | none => mkConst ``True
  | some p => ps.pop.foldr (if isOr then mkOr else mkAnd) p

/-- `apply` with every choice of one filler for each slot. -/
private def withFillers (slots : List Fillers) (apply : Array Syntax → TermElabM Expr) : TermElabM Expr :=
  match slots with
  | [] => apply #[]
  | s :: rest => do
    let ps ← s.items.mapM fun x => withFillers rest fun more => apply (#[x] ++ more)
    let e := if ps.size == 1 then ps[0]! else joinWith s.isOr ps
    return if s.isNeither then mkNot e else e

/-- Run `x` so that it either succeeds with everything known, or changes nothing. -/
private def attempt (x : TermElabM Expr) : TermElabM (Except Exception (Expr × Term.SavedState)) := do
  let saved ← saveState
  try
    let messages ← Core.getMessageLog
    Core.resetMessageLog
    let e ← Term.withoutErrToSorry <| Term.withSynthesize x
    let e ← instantiateMVars e
    -- Lean reports a missing instance without stopping.
    if let some m := (← Core.getMessageLog).toList.find? (·.severity == .error) then throwError m.data
    Core.setMessageLog (messages ++ (← Core.getMessageLog))
    let after ← Term.saveState
    saved.restore
    return .ok (e, after)
  catch e =>
    saved.restore
    return .error e

/-- The one reading in `xs` that Lean accepts. `none` if there is none. -/
private def onlyOne? (xs : Array (TermElabM Expr)) (tooMany : Array Expr → TermElabM Unit) :
    TermElabM (Option Expr × Array Exception) := do
  -- Each reading has its own unknown universes, and nobody means one or the other.
  let shape (e : Expr) : Expr := e.replaceLevel fun | .mvar _ => some .zero | _ => none
  let mut good : Array (Expr × Term.SavedState) := #[]
  let mut errors := #[]
  let hasConversion (e : Expr) (s : Term.SavedState) : TermElabM Bool := do
    let before ← saveState
    s.restore
    let found ← (← instantiateMVars e).getUsedConstants.anyM fun c => return (← getCoeFnInfo? c).any (·.type == .coe)
    before.restore
    return found
  -- "a divides b" for a natural number and an integer is about what is known to be these. It must not decide that `a` and `b` are.
  let isAboutUnknown (e : Expr) : TermElabM Bool :=
    (collectFVars {} e).fvarIds.anyM fun x => return (← instantiateMVars (← x.getType)).hasExprMVar
  for x in xs do
    match ← attempt x with
    | .error e => errors := errors.push e
    | .ok (e, s) =>
      if good.any (shape ·.1 == shape e) then continue
      if (← isAboutUnknown e) && (← hasConversion e s) then continue
      good := good.push (e, s)
  -- `gcd` of natural numbers is meant as it is, and not as that of the integers that they are, too.
  if good.size > 1 then
    let straight ← good.filterM fun (e, s) => return !(← hasConversion e s)
    unless straight.isEmpty do good := straight
  let some (e, s) := good[0]? | return (none, errors)
  if good.size > 1 then tooMany (good.map (·.1))
  s.restore
  return (some e, errors)

/-- Show the definition of a word when the reader points at it. -/
def addConceptInfo (node : Syntax) (c : Concept) : TermElabM Unit := do
  for part in node.getArgs do
    if part.isAtom then
      pushInfoLeaf (.ofCustomInfo { stx := part, value := Dynamic.mk ({ id := c.id } : ConceptUse) })
      if let some decl := c.decl? then
        try Term.addTermInfo' part (← mkConstWithFreshMVarLevels decl) catch _ => pure ()

/-- `anyFits` if it makes no difference which of several meanings is taken: "the composition of two functions". -/
private def elabConcept (node : Syntax) (subjects : Array Syntax) (anyFits := false) : TermElabM Expr := withRef node do
  let env ← getEnv
  let concepts := conceptsOf env node
  let slots := (slotsOf node).map fillersOf
  let tooFew := concepts.filter fun c =>
    c.subjects.size > 1 && c.subjects.size != subjects.size && !subjects.isEmpty
  if h : 0 < tooFew.size then if tooFew.size == concepts.size then
    throwError "'{tooFew[0].words}' is about {tooFew[0].subjects.size} objects"
  let apply (c : Concept) : TermElabM Expr := do
    let subjectGroups ←
      if c.subjects.size == subjects.size || c.subjects.isEmpty || c.wordClass == .operation then pure #[subjects]
      else if c.subjects.size == 1 then pure (subjects.map (#[·]))
      else throwError "'{c.words}' is about {c.subjects.size} objects"
    let ps ← subjectGroups.mapM fun s => withFillers slots.toList (applyConcept c s)
    addConceptInfo node c
    if ps.size == 1 then return ps[0]! else return joinWith false ps
  -- As a type, a word only has the meanings that are types.
  let concepts := if node.isOfKind dcNoun && subjects.isEmpty then concepts.filter (·.sense == .type) else
    concepts.filter (·.sense != .type)
  if concepts.isEmpty then throwError "{unknownWords env node (isNoun := false)}"
  -- If a word does not fit, say that, and not which instance Lean did not find.
  let misfit (e : Exception) : TermElabM Expr := do
    if e.toMessageData.hasTag (· == saysWhy) then throw e
    let mut said := #[]
    for x in subjects ++ slots.flatMap (·.items) do
      match ← attempt (Term.elabTerm x none) with
      | .error e => throw e
      | .ok (x, _) =>
        let type ← instantiateMVars (← inferType x)
        if type.hasExprMVar then throw e
        said := said.push m!"{x} : {type}"
    if said.isEmpty then throw e
    throwError "'{wordsOf node}' does not fit here, where {MessageData.andList said.toList}"
  if h : concepts.size = 1 then
    let saved ← saveState
    try
      let e ← Term.withoutErrToSorry (apply concepts[0])
      if !subjects.isEmpty then Term.synthesizeSyntheticMVars (postpone := .yes)
      return e
    catch e =>
      if (isAutoBoundImplicitLocalException? e).isSome || subjects.isEmpty then throw e
      saved.restore
      return ← misfit e
  -- The types decide between the meanings, so wait until they are known.
  for s in subjects do
    let known ← attempt (Term.elabTerm s none)
    if let .ok (e, _) := known then if (← instantiateMVars (← inferType e)).getAppFn.isMVar then Term.tryPostpone
  let here := concepts.filter (·.isLocal env)
  for group in [here, concepts] do
    let (found?, errors) ← onlyOne? (group.map apply) fun es => do
      if anyFits then return
      let meanings := es.map fun e => match e.getAppFn with
        | .const c _ => m!"{.ofConstName c (fullNames := true)}"
        | _ => m!"{e}"
      if ((es.map fun e => e.getAppFn.constName?).toList.eraseDups).length < es.size then
        throwError "'{wordsOf node}' can mean {MessageData.joinSep (es.map toMessageData).toList " or "}. \
          Write that to say which one"
      throwError "'{wordsOf node}' can mean {MessageData.joinSep meanings.toList " or "}. \
        Write that name to say which one"
    if let some e := found? then return e
    -- The author's own word is meant, and not one of the same name in a library, which would say something else.
    if let some e := errors.find? (·.toMessageData.hasTag (· == saysWhy)) then throw e
    if group.size == concepts.size then if let some e := errors[0]? then return ← misfit e
  throwError "'{wordsOf node}' has no meaning that fits here"

@[term_elab Distill.English.conceptTerm] def elabConceptTerm : Term.TermElab := fun stx _ => do
  let e ← elabConcept stx[1] stx[2].getArgs (anyFits := hasWord stx[0] ["unnamed"])
  -- "The union of A, B, and C" does not say which two come first, so that must not matter.
  if hasWord stx[0] ["list"] then
    let operation := (← instantiateMVars e).consumeMData
    unless operation.getAppNumArgs ≥ 2 do throwUnsupportedSyntax
    let T ← inferType operation.appArg!
    let isAssociative ← try
        let whole ← withLocalDeclD `a T fun a => withLocalDeclD `b T fun b => do
          let value := mkApp2 operation.appFn!.appFn! a b
          let value ← if ← isDefEq (← inferType value) T then pure value else Term.mkCoe T value
          mkLambdaFVars #[a, b] value
        pure (← synthInstance? (← mkAppM ``Std.Associative #[whole.eta])).isSome
      catch _ => pure false
    unless isAssociative do throwErrorAt stx[1] "'{wordsOf stx[1]}' is about two objects"
  return e

/-- Whether `noun` is a word for the type `type`: "function" for `α → β`. -/
private def isCalled (noun : Syntax) (type : Expr) : TermElabM Bool := do
  let some c ← (conceptsOf (← getEnv) noun).findM? fits | return false
  addConceptInfo noun c
  return true
where
  fits (c : Concept) : TermElabM Bool := do
    if c.sense != .type then return false
    withoutModifyingState do
      let value := c.value.instantiateLevelParams c.levelParams (← mkFreshLevelMVars c.levelParams.length)
      let (args, _, _) ← forallMetaTelescope (← inferType value)
      isDefEq (mkAppN value args).headBeta type

@[term_elab Distill.English.calledTerm] def elabCalledTerm : Term.TermElab := fun stx _ => do
  let e ← Term.elabTerm stx[1] none
  let type ← instantiateMVars (← inferType e)
  -- "The function f" does not say from where to where. "The integer 3" says more than `3`.
  if !stx[0].getArgs.any (·.isOfKind dcSlot) && !type.getAppFn.isMVar && !e.isMVar then
    if ← isCalled stx[0] type then return e
  let type ← Term.elabType (mkNode ``conceptType #[stx[0]])
  try Term.withoutErrToSorry (Term.withSynthesize (Term.elabTermEnsuringType stx[1] type))
  catch _ => throwErrorAt stx[1] "'{(stx[1].reprint.getD "").trimAscii}' is not {if ("aeiou".toList.contains ((wordsOf stx[0]).toList.headD ' ')) then "an" else "a"} {wordsOf stx[0]}"

@[term_elab Distill.English.typeOfTerm] def elabTypeOfTerm : Term.TermElab := fun stx _ => do
  instantiateMVars (← inferType (← Term.elabTerm stx[0] none))

@[term_elab Distill.English.conceptType] def elabConceptType : Term.TermElab := fun stx _ => do
  if stx[0].isOfKind dcUnknown then
    let word := (wordsOf stx[0]).toName
    if (← getLCtx).usesUserName word || (← getAround).introduced.contains word then
      throwErrorAt stx[0] "'{word}' is an object, and no kind of object. If it gets another name here, write 'x = {word}'"
    throwErrorAt stx[0] "{unknownWords (← getEnv) stx[0] (isNoun := true)}"
  if stx.getNumArgs == 1 then return ← elabConcept stx[0] #[]
  let written ← Term.elabType stx[1]
  -- "a set of integers" names a type by itself. In "a set" or "a function", the other part of the sentence says of what.
  let fits ← if (slotsOf stx[0]).isEmpty then isCalled stx[0] written else isDefEq (← elabConcept stx[0] #[]) written
  unless fits do
    let other := match ← objectNoun? written with
      | some noun => (withArticle noun.one).source
      | none => "what the sentence says before"
    throwErrorAt stx "this does not fit together: one object cannot be {other} and be called '{shown stx[0]}'"
  return written

/-- `(g ∘ f)(a)` applies a function, and `(k + 1)(k + 2)` is a product. -/
private def elabJuxtaposedCore : Term.TermElab := fun stx type? => do
  let (first, others) := ((⟨stx[1]⟩ : Term), stx[4].getSepArgs.map fun a => (⟨a⟩ : Term))
  let e : Expr ← withoutModifyingState do
    let e ← Term.elabTerm first none
    Term.synthesizeSyntheticMVars (postpone := .yes)
    whnf (← instantiateMVars (← inferType e))
  if e.getAppFn.isMVar then Term.tryPostpone
  if e.isForall then Term.elabTerm (← `(($first) $others*)) type?
  else if let #[other] := others then Term.elabTerm (← `(($first) * ($other))) type?
  else throwErrorAt first "this is not a function"

/-! ### Products as on paper -/

private def isFunctionHere (d : LocalDecl) : TermElabM Bool := do
  let type ← whnf (← instantiateMVars d.type)
  return match type with
    | .forallE _ _ _ info => info.isExplicit
    | _ => false

/-- `a(n)` for `a_n`, if nothing has that name and `a` is a function that has been introduced: a sequence. -/
partial def valueOfSequence? (x : Ident) : TermElabM (Option Term) := do
  let .str .anonymous word := x.getId.eraseMacroScopes | return none
  let some (base, index) := indexOf? word | return none
  let some d := (← getLCtx).findFromUserName? (.mkSimple base) | return none
  if d.isAuxDecl || !(← isFunctionHere d) || (← Term.resolveId? x (withInfo := false)).isSome then return none
  let index : Term ← match index.toNat? with
    | some n => pure (quote n)
    | none =>
      let i := mkIdentFrom x (.mkSimple index)
      -- `n_k` in `a_n_k` has to be a number that is known. One letter can be a new one, as everywhere.
      if (lettersOf index).any (·.size == 1) && !index.contains '_' then pure i else
        let isKnown ← pure (← Term.resolveId? i (withInfo := false)).isSome <||> (return (← valueOfSequence? i).isSome)
        unless isKnown do throwErrorAt x "nothing above says what '{index}' is, in the index of '{word}'"
        pure i
  `($(mkIdentFrom x (.mkSimple base)) $index)

/-- What a name with an index says on paper, and what it is here, have to be the same. Every name that a formula uses goes through here.

- `x_n` is one object. If it was there before `n`, as in "for all n, x_n > n", it cannot be another one for each `n`. After "Let a_n, n ∈ ℕ", there is
  only one `n`, and nothing to depend on.
- If `a` is a function, `a_n` is its value at `n`, and no formula can introduce it as something else, as in "for all a_n ∈ A". -/
def checkIndex (x : Syntax) : TermElabM Unit := do
  let .str .anonymous word := x.getId.eraseMacroScopes | return
  let some (base, index) := indexOf?.splitIndex? word | return
  let lctx ← getLCtx
  let some d := lctx.findFromUserName? (.mkSimple word) | return
  let { knownBefore := known, given, .. } ← getAround
  -- In a proof, it is known what was there before the sentence. In a statement, what comes after "Let" is.
  let isGiven (n : LocalDecl) := if known > 0 then n.index + 1 < known else given.contains n.userName
  if !isGiven d then if let some a := lctx.findFromUserName? (.mkSimple base) then
    if a.index < d.index && (← isFunctionHere a) then
      throwErrorAt x "'{word}' is the value of '{base}' at '{index}', so it cannot stand for something new here. Use another letter"
  let later := lctx.decls.toArray.filterMap fun n? => do
    let n ← n?
    guard (n.index > d.index && !n.isImplementationDetail && !isGiven n)
    let .str .anonymous letter := n.userName | none
    return letter
  for letter in later do
    if dependsOn word letter later.contains then
      throwErrorAt x "'{word}' is one object here, which was there before '{letter}', so it is the same for every '{letter}'. If it depends on '{letter}', introduce '{base}' as a function first, as in 'Let {base} be a function from ℕ to …', and '{word}' is its value"

/-- `a` and `k` for `ak`, if nothing has that name and both of them are numbers, or something else that is no
function. An index belongs to the letter before it (`Core/Letters.lean`): `ak₁` is `a` times `k₁`, and `a_nk` is `a_n` times `k`. -/
def factorsOf? (x : Ident) (isApplied : Bool := false) : TermElabM (Option (Array Ident)) := do
  let .str .anonymous word := x.getId.eraseMacroScopes | return none
  let some letters := lettersOf word | return none
  if letters.size < 2 then return none
  if (← Term.resolveId? x (withInfo := false)).isSome then return none
  let lctx ← getLCtx
  for letter in letters, next in letters.toList.tail.map some ++ [none] do
    let some d := lctx.findFromUserName? (.mkSimple letter) | do
      unless (← valueOfSequence? (mkIdentFrom x (.mkSimple letter))).isSome do return none
      -- `a_2n`, and not `a₂n` or `a_1a_2`
      if letter.contains '_' then if let some next := next then if let some (a, index) := indexOf? letter then if index.isNat then
       if (← valueOfSequence? (mkIdentFrom x (.mkSimple next))).isNone then
        throwErrorAt x "it is not clear how far the index of '{a}' goes in '{word}'. Write '{a}_\{…}' for all of the index, or '{letter} * …'"
      continue
    if d.isAuxDecl then return none
    let type ← whnf (← instantiateMVars d.type)
    if type.isForall || type.isSort || type.getAppFn.isMVar || (← isProp type) then return none
  if ← isWordInMathematics word letters isApplied then return none
  return some (letters.map fun l => mkIdentFrom x (.mkSimple l))

private def product (factors : Array Term) : TermElabM Term := do
  let some first := factors[0]? | throwError "nothing to multiply"
  let whole ← factors[1:].foldlM (init := first) fun a b => `($a * $b)
  `(($whole))

/-- `ak` is a product if `a` and `k` are numbers and nothing is called `ak`, and `a_n` is `a(n)` for a sequence. -/
@[term_elab ident] def elabProductOfLetters : Term.TermElab := fun stx type? => do
  if (← read).autoBoundImplicitContext.isSome && !(← getAround).isOnPaper then throwUnsupportedSyntax
  if (← getAround).isOnPaper then
    checkIndex stx
    if let some value ← valueOfSequence? ⟨stx⟩ then return ← Term.elabTerm value type?
  let some factors ← factorsOf? ⟨stx⟩ | throwUnsupportedSyntax
  Term.elabTerm (← product (factors.map (⟨·.raw⟩))) type?

/-- What everybody writes for these numbers -/
def usualNumbers : List (Name × Name) := [(`ℕ, ``Nat), (`ℤ, ``Int), (`ℚ, ``Rat)]

def noSuchNumbers (x : Name) : MessageData := m!"'{x}' has no meaning in this file. These numbers are not in Lean itself, and need a library such as Mathlib"

/-- `ℤ` is the integers, unless the file says something else. For Lean alone, it is a letter that nobody has introduced, and could stand for any type.
`ℝ` and `ℂ` need a library. -/
@[term_elab ident] def elabUsualNumbers : Term.TermElab := fun stx _ => do
  unless (← getAround).isOnPaper do throwUnsupportedSyntax
  let x := stx.getId.eraseMacroScopes
  unless usualNumbers.any (·.1 == x) || x == `ℝ || x == `ℂ do throwUnsupportedSyntax
  if (← Term.resolveId? stx (withInfo := false)).isSome then throwUnsupportedSyntax
  let some numbers := usualNumbers.lookup x
    | throwErrorAt stx (noSuchNumbers x)
  let e := mkConst numbers
  Term.addTermInfo' stx e
  return e

/-- `x R y` is `R x y`, if `R` is a relation that has been introduced and `x` is one of the things that it relates. -/
@[term_elab Lean.Parser.Term.app] def elabInfixRelation : Term.TermElab := fun stx type? => do
  if stx[0].isIdent && (← getAround).isOnPaper then checkIndex stx[0]
  let #[relation, right] := stx[1].getArgs | throwUnsupportedSyntax
  unless stx[0].isIdent && relation.isIdent do throwUnsupportedSyntax
  let lctx ← getLCtx
  let some R := lctx.findFromUserName? relation.getId.eraseMacroScopes | throwUnsupportedSyntax
  if let some x := lctx.findFromUserName? stx[0].getId.eraseMacroScopes then
    if (← whnf (← instantiateMVars x.type)).isForall then throwUnsupportedSyntax
  let .forallE _ _ rest _ ← whnf (← instantiateMVars R.type) | throwUnsupportedSyntax
  let .forallE _ _ (.sort .zero) _ := rest | throwUnsupportedSyntax
  Term.elabTerm (← `($(⟨relation⟩) $(⟨stx[0]⟩) $(⟨right⟩))) type?

/-- The factors that `a(k + 1)` stands for, if `a` is no function. -/
private def factorsOfApp? (stx : Syntax) : TermElabM (Option (Array Term)) := do
  let f : Ident := ⟨stx[0]⟩
  let #[arg] := stx[2].getSepArgs | return none
  let arg : Term := ⟨arg⟩
  let isNumber ← match (← getLCtx).findFromUserName? f.getId with
    | none => pure false
    | some d =>
      let type ← whnf (← instantiateMVars d.type)
      pure !(type.isForall || type.isSort || type.getAppFn.isMVar || (← isProp type))
  let factors? ← if isNumber then pure (some #[f]) else match ← valueOfSequence? f with
    | some value =>
      -- `a_n(k + 1)` is a product, and `f_n(x)` applies `f_n`.
      let type ← withoutModifyingState do whnf (← inferType (← Term.elabTerm value none))
      if type.isForall then return none
      if ((indexOf? f.getId.toString).any (·.2.isNat)) then
        throwErrorAt f "'{f}' is the value of a function and is not applied to anything. If this is a product, write '{f} * …'"
      return some #[value, ← `(($arg))]
    | none => factorsOf? f (isApplied := true)
  -- `kf(x)` is `k` times `f(x)`.
  if factors?.isNone then
    let .str .anonymous word := f.getId.eraseMacroScopes | return none
    let some letters := lettersOf word | return none
    if letters.size < 2 || (← Term.resolveId? f (withInfo := false)).isSome || (← isWordInMathematics word letters (isApplied := true)) then return none
    let some last := (← getLCtx).findFromUserName? (.mkSimple letters.back!) | return none
    unless ← isFunctionHere last do return none
    let first := String.join letters.pop.toList
    let known ← if letters.size == 2 then
        let some d := (← getLCtx).findFromUserName? (.mkSimple first) | return none
        pure !((← whnf (← instantiateMVars d.type)).isForall || (← isProp d.type))
      else return none
    if !known then return none
    let value ← `($(mkIdentFrom f (.mkSimple letters.back!)) $arg)
    return some #[⟨(mkIdentFrom f (.mkSimple first)).raw⟩, value]
  let some factors := factors? | return none
  -- Something can be a function without looking like one.
  if isNumber then
    let isFunction ← withoutModifyingState do
      -- `n (k + 1)` itself is read as a product.
      try discard <| Term.withoutErrToSorry (Term.elabTerm (← `(($f : _) $arg)) none); pure true catch _ => pure false
    if isFunction then return none
  return some <| (factors.map (⟨·.raw⟩)).push (← `(($arg)))

/-- `A × B` is the set of pairs if `A` and `B` are sets, and the type of pairs if they are types: see `tokensOnPaper` in the grammar. -/
@[term_elab Distill.English.paperProduct] def elabPaperProduct : Term.TermElab := fun stx type? => do
  let (a, b) : Term × Term := (⟨stx[0]⟩, ⟨stx[2]⟩)
  -- `∅` and `{1, 2}` do not say of what they are sets.
  let isWritten (s : Term) : Bool := s.raw.isToken "∅" || s.raw[0].isToken "∅" || (s.raw[0].isToken "{" && (s.raw.find? (·.isToken "//")).isNone)
  let noNumbers := m!"'×' is for sets here. Write '{a} * {b}' for the product of two numbers"
  let isSet (s : Term) : TermElabM Bool := do
    if isWritten s then return true
    if s.raw.isNatLit?.isSome then throwErrorAt stx noNumbers
    let type ← whnfR (← instantiateMVars (← inferType (← Term.elabTerm s none)))
    if (← withReducibleAndInstances <| whnf type).isAppOf ``Int || type.isAppOf ``Nat then
      throwErrorAt stx noNumbers
    return type.isAppOfArity `Distill.Set 1
  let words := #["Cartesian", "product", "of"]
  let key := nextSlot (nextWord (nextSlot (words.foldl nextWord WordClass.operation.key)) "and")
  if !(conceptsSaid (← getEnv) key).isEmpty then
    if ← Term.withoutModifyingElabMetaStateWithInfo (if isWritten a then isSet b else isSet a) then
      -- `∅` has no elements that could say of what kind they are, so in `A × ∅` it is a set of the same kind.
      let isEmpty (s : Term) : Bool := s.raw.isToken "∅" || s.raw[0].isToken "∅"
      let likeOther (s other : Term) : TermElabM Term := do
        if !isEmpty s || isWritten other then return s
        `(($s : $(← Term.exprToSyntax (← inferType (← Term.elabTerm other none)))))
      let (a, b) := (← likeOther a b, ← likeOther b a)
      let operation := mkNode dcOperation #[mkAtom "Cartesian", mkAtom "product", mkAtom "of", mkNode dcSlot #[a], mkAtom "and", mkNode dcSlot #[b]]
      return ← Term.elabTerm (mkNode ``conceptTerm #[mkNullNode #[mkAtom "the"], operation, mkNullNode]) type?
  Term.elabTerm (← `(Prod $a $b)) type?

/-- `f(X)` and `f⁻¹(Y)`, where `X` is a set of what `f` can be applied to and `Y` a set of what it gives: the image and the preimage under
`f`, if there are words for that. -/
private def ofSetUnder? (word : String) (f arg : Syntax) : TermElabM (Option Syntax) := do
  let lctx ← getLCtx
  let elementsOf? (type : Expr) : MetaM (Option Expr) := do
    let type := (← instantiateMVars type).consumeMData
    return if type.isAppOfArity `Distill.Set 1 then some type.appArg! else none
  -- Most arguments are no sets, and are not read twice for this.
  let mut isOfSets := false
  for part in arg.topDown do
    if part.isToken "∅" || part.isToken "{" then isOfSets := true
    else if let some d := if part.isIdent then lctx.findFromUserName? part.getId.eraseMacroScopes else none then
      if (← elementsOf? d.type).isSome then isOfSets := true
  unless isOfSets do return none
  let words := #[word, "of"]
  let key := nextSlot (nextWord (nextSlot (words.foldl nextWord WordClass.operation.key)) "under")
  if (conceptsSaid (← getEnv) key).isEmpty then return none
  let isUnder ← Term.withoutModifyingElabMetaStateWithInfo do
    try
      let .forallE _ from_ to _ ← whnf (← instantiateMVars (← inferType (← Term.elabTerm f none))) | return false
      if to.hasLooseBVars then return false
      let side := if word == "image" then from_ else to
      -- `∅` and `{1, 2}` do not say of what they are sets, and can be elements of a set of sets.
      let isWritten := arg.isToken "∅" || arg[0].isToken "∅" || arg[0].isToken "{"
      if isWritten && (← elementsOf? (← whnfR side)).isSome then return false
      let expected? ← if isWritten then some <$> mkAppM `Distill.Set #[side] else pure none
      let some elements ← elementsOf? (← inferType (← Term.withoutErrToSorry <| Term.elabTerm arg expected?)) | return false
      isDefEq side elements
    catch _ => return false
  unless isUnder do return none
  let operation := mkNode dcOperation #[mkAtom word, mkAtom "of", mkNode dcSlot #[arg], mkAtom "under", mkNode dcSlot #[f]]
  return some (mkNode ``conceptTerm #[mkNullNode #[mkAtom "the"], operation, mkNullNode])

@[term_elab Distill.English.juxtaposed, inherit_doc elabJuxtaposedCore] def elabJuxtaposed : Term.TermElab := fun stx type? => do
  if let #[arg] := stx[4].getSepArgs then
    if let some image ← ofSetUnder? "image" (← `(($(⟨stx[1]⟩)))) arg then return ← Term.elabTerm image type?
  elabJuxtaposedCore stx type?

private def elabInverseAt (f arg : Term) (type? : Option Expr) : TermElabM Expr := do
  if let some preimage ← ofSetUnder? "preimage" f arg then return ← Term.elabTerm preimage type?
  let type ← withoutModifyingState do whnf (← instantiateMVars (← inferType (← Term.elabTerm f none)))
  if type.isForall then throwErrorAt arg "'{f}⁻¹(…)' is for a set of values of '{f}', and '{arg}' is none"
  Term.elabTerm (← product #[← `($f⁻¹), ← `(($arg))]) type?

@[term_elab Distill.English.inverseAt] def elabIdentInverseAt : Term.TermElab := fun stx type? =>
  elabInverseAt ⟨stx[0]⟩ ⟨stx[3]⟩ type?
@[term_elab Distill.English.parenInverseAt] def elabParenInverseAt : Term.TermElab := fun stx type? => do
  elabInverseAt (← `(($(⟨stx[1]⟩)))) ⟨stx[5]⟩ type?

/-- `P(x)` applies `P`, and `a(k + 1)` is a product if `a` is a number. -/
@[term_elab Distill.English.fnAppNoSpace] def elabFnAppNoSpace : Term.TermElab := fun stx type? => do
  if let #[arg] := stx[2].getSepArgs then
    if let some image ← ofSetUnder? "image" stx[0] arg then return ← Term.elabTerm image type?
  if let some factors ← factorsOfApp? stx then return ← Term.elabTerm (← product factors) type?
  let f : Ident := ⟨stx[0]⟩
  checkIndex f
  let args := stx[2].getSepArgs.map fun a => (⟨a⟩ : Term)
  Term.elabTerm (← if args.isEmpty then `($f ()) else `($f $args*)) type?

@[term_elab Distill.English.parenTimes] def elabParenTimes : Term.TermElab := fun stx type? => do
  let last : Term := ⟨stx[3]⟩
  let last ← if stx[4].getNumArgs == 2 then `($last ^ $(⟨stx[4][1]⟩)) else pure last
  Term.elabTerm (← product #[← `(($(⟨stx[1]⟩))), last]) type?

/-- The factors of what stands side by side, if it is a product of numbers and no value of a function: see `sideBySide`. -/
private def factorsSideBySide? (s : Syntax) : TermElabM (Option (Array Term)) := do
  let isApplied (f : Term) : TermElabM Bool := withoutModifyingState do
    let e ← Term.elabTerm f none
    Term.synthesizeSyntheticMVars (postpone := .yes)
    let type ← whnf (← instantiateMVars (← inferType e))
    if type.getAppFn.isMVar then Term.tryPostpone
    return type.isForall
  if s.isIdent then return (·.map fun x => (⟨x.raw⟩ : Term)) <$> (← factorsOf? ⟨s⟩)
  if s.isOfKind `Distill.English.fnAppNoSpace then return ← factorsOfApp? s
  if s.isOfKind `Distill.English.juxtaposed then
    let first ← `(($(⟨s[1]⟩)))
    let #[arg] := s[4].getSepArgs | return none
    if ← isApplied first then return none
    return some #[first, ← `(($(⟨arg⟩)))]
  if s.isOfKind `Distill.English.inverseAt || s.isOfKind `Distill.English.parenInverseAt then
    let (f, arg) : Term × Term ← if s.isOfKind `Distill.English.inverseAt then pure (⟨s[0]⟩, ⟨s[3]⟩) else pure (← `(($(⟨s[1]⟩))), ⟨s[5]⟩)
    if ← isApplied f then return none
    return some #[← `($f⁻¹), ← `(($arg))]
  if s.isOfKind `Distill.English.valueAt then
    let some letters := lettersOf (s[0].getId.eraseMacroScopes.toString.dropEnd 1).toString | return none
    let first := String.join letters.pop.toList
    if first.isEmpty then return none
    let last := s.setArg 0 (mkIdentFrom s[0] (.mkSimple s!"{letters.back!}_"))
    return some #[⟨(mkIdentFrom s[0] (.mkSimple first)).raw⟩, ⟨last⟩]
  return none

/-- `ak^2` is `a * k^2`, and so is `a k^2`. -/
@[term_elab Distill.English.paperPower] def elabPaperPower : Term.TermElab := fun stx type? => do
  let apart ← withProducts stx
  unless apart.isOfKind stx.getKind do return ← Term.elabTerm apart type?
  let (base, exponent) := ((⟨apart[0]⟩ : Term), (⟨apart[2]⟩ : Term))
  -- A parenthesis that stands right beside the exponent is never in it, whatever the letters before it are: `2^ka_2(x + 1)` is `2^(ka_2) * (x + 1)`.
  let isPower (s : Syntax) := s.isOfKind ``paperPower || s.isOfKind `«term_^_»
  let (side, more?) : Syntax × Option Term := if isPower exponent then (exponent.raw[0], some ⟨exponent.raw[2]⟩) else (exponent, none)
  if side.isOfKind ``fnAppNoSpace || side.isOfKind ``juxtaposed then if let some factors ← factorsSideBySide? side then
   -- In `2^kf(n)`, it is the argument of `f`.
   if factors.back!.raw.isOfKind ``Lean.Parser.Term.paren then
    let last : Term ← match more? with
      | some power => `($(factors.back!) ^ $power)
      | none => pure factors.back!
    return ← Term.elabTerm (← product #[← `($base ^ $(← product factors.pop)), last]) type?
  let some factors ← factorsSideBySide? base | do
    -- This is one power, whatever it looks like.
    let whole (t : Term) : TermElabM Term := if beginsSideBySide isSurelyNumber t then `(($t)) else pure t
    Term.elabTerm (← `($(← whole base) ^ $(← whole exponent))) type?
  Term.elabTerm (← product (factors.pop.push (← `($(factors.back!) ^ $exponent)))) type?

/-- `2 x` is a product in every formula on paper. In "a b", the reader of a whole formula knows more: see `withProducts`. -/
@[term_elab Lean.Parser.Term.app] def elabSideBySide : Term.TermElab := fun stx type? => do
  unless (← getAround).isOnPaper && isSurelyNumber stx[0] do throwUnsupportedSyntax
  let apart ← withProducts stx
  if apart.isOfKind stx.getKind then throwUnsupportedSyntax
  Term.elabTerm apart type?

/-- `n ∣ a` for a natural number `n` and an integer `a`, or the other way round. In `a = n * b`, Lean finds by itself that `n` is an integer, too. -/
@[term_elab Distill.English.dividesAny] def elabDividesAny : Term.TermElab := fun stx type? => do
  let (a, b) : Term × Term := (⟨stx[1]⟩, ⟨stx[2]⟩)
  let kind (x : Term) : TermElabM (Option Name) := Term.withoutModifyingElabMetaStateWithInfo do
    if x.raw.isNatLit?.isSome then return none
    try return (← whnfR (← instantiateMVars (← inferType (← Term.withoutErrToSorry <| Term.elabTerm x none)))).constName? catch _ => return none
  let asInteger (x : Term) : TermElabM Term := `((($x : $(mkCIdent ``Int)) : $(mkCIdent ``Int)))
  match ← kind a, ← kind b with
  | some ``Nat, some ``Int => Term.elabTerm (← `(Dvd.dvd $(← asInteger a) $b)) type?
  | some ``Int, some ``Nat => Term.elabTerm (← `(Dvd.dvd $a $(← asInteger b))) type?
  | _, _ => Term.elabTerm (← `(Dvd.dvd $a $b)) type?

@[term_elab Distill.English.exponentOf] def elabExponentOf : Term.TermElab := fun stx _ => do
  let n ← Term.elabTerm stx[2] none
  unless (← whnfR (← instantiateMVars (← inferType n))).isConstOf ``Int do return n
  -- `2 ^ (-1)` can only be a fraction.
  let isNegative ← Term.withoutModifyingElabMetaStateWithInfo do
    return (worth? (← instantiateMVars (← Term.withSynthesize (Term.elabTerm stx[2] none)))).any (·.lean < 0)
  if isNegative then return n
  if distill.numeralsAreFractions.get (← getOptions) && stx[1][1].isNatLit?.isSome then return n
  let hasPower ← Term.withoutModifyingElabMetaStateWithInfo do
    try
      let type ← instantiateMVars (← inferType (← Term.withoutErrToSorry <| Term.elabTerm stx[1] none))
      if type.hasExprMVar then return false
      let u ← mkFreshLevelMVar
      return (← synthInstance? (mkApp3 (mkConst ``HPow [u, .zero, u]) type (mkConst ``Int) type)).isSome
    catch _ => pure false
  return if hasPower then n else mkApp (mkConst ``Int.toNat) n

/-- `n^2k`: on paper, one sees how far the exponent goes. -/
@[term_elab Distill.English.powerTimes] def elabPowerTimes : Term.TermElab := fun stx type? => do
  let (base, exponent, rest) := (stx[0], stx[2], stx.getArgs.back!)
  -- `x^2(y + 1)` and `x^2f(x)` can only be products.
  let isClear := rest.isOfKind ``Lean.Parser.Term.paren || rest.isOfKind `Distill.English.fnAppNoSpace
  if isClear && base.isNatLit?.isNone then
    return ← Term.elabTerm (← product #[⟨mkNode ``paperPower #[base, stx[1], exponent]⟩, ⟨rest⟩]) type?
  throwErrorAt stx "this could be '{base}^({exponent}{rest})' or '{base}^{exponent} * {rest}'. Say which"

/-- `a_{n + 1}` is `a(n + 1)` for a sequence, and `ka_{n + 1}` is `k` times that. -/
@[term_elab Distill.English.valueAt] def elabValueAt : Term.TermElab := fun stx type? => do
  let name := (stx[0].getId.eraseMacroScopes.toString.dropEnd 1).toString
  let index : Term := ⟨stx[2]⟩
  let some letters := lettersOf name | throwErrorAt stx[0] "'{name}' is no letter, so it has no index"
  let a := mkIdentFrom stx[0] (.mkSimple letters.back!)
  let isSequence ← match (← getLCtx).findFromUserName? a.getId with
    | some d => do
      Term.addTermInfo' stx[0] d.toExpr
      isFunctionHere d
    | none => pure false
  unless isSequence do
    throwErrorAt stx[0] "nothing above says that '{a}' is a function. Introduce it, as in 'Let {a} be a function from ℕ to …', and '{a}_\{{index}}' is its value"
  if index.raw.isIdent then if (← Term.resolveId? index (withInfo := false)).isNone then
    let word := index.raw.getId.eraseMacroScopes.toString
    if (lettersOf word).all (·.size != 1) || word.length > 1 then
      throwErrorAt index "'{word}' could be one index, several, or a product. Write '{a}({", ".intercalate ((lettersOf word).getD #[word]).toList})' for several, or say with '*' that it is a product"
  let value ← `(($a $index))
  if (← withoutModifyingState do whnf (← inferType (← Term.elabTerm value none))).isForall then
    throwErrorAt stx[0] "'{a}' has more than one argument. Write it with all of them, as in '{a}(i, j)'"
  let first := String.join letters.pop.toList
  if first.isEmpty then return ← Term.elabTerm value type?
  Term.elabTerm (← product #[⟨(mkIdentFrom stx[0] (.mkSimple first)).raw⟩, value]) type?

/-- Whether an error is a way for Lean to ask for another try, and not a mistake. -/
private def isRequest (e : Exception) : Bool :=
  e matches .internal .. || (isAutoBoundImplicitLocalException? e).isSome

@[term_elab Distill.English.formulaTerm] def elabFormulaTerm : Term.TermElab := fun stx type? => do
  let formula := stx[0]
  let e ← try Term.withoutErrToSorry (Term.elabTerm formula type?) catch e =>
    if isRequest e then throw e
    -- A sentence that is not read ends up as `m divides every number`: `m` applied to words.
    for part in formula.topDown do
      let .ident _ _ name _ := part | continue
      let word := name.eraseMacroScopes.toString
      if word.length < 2 || !word.toList.all Char.isAlpha then continue
      if (← Term.resolveId? part (withInfo := false)).isSome then continue
      throwErrorAt part "'{word}' is not known here. If it is a word, this sentence cannot be read"
    throw e
  let some type := type? | return e
  try Term.ensureHasType type e catch ex =>
    if isRequest ex || !type.isProp then throw ex
    let its ← instantiateMVars (← inferType e)
    if its.hasExprMVar then throw ex
    throwErrorAt formula "'{formula}' is not a statement. Its type is {its}"

@[term_elab Distill.English.newObjectTerm] def elabNewObjectTerm : Term.TermElab := fun stx type? => do
  let isKnown (x : Syntax) : TermElabM Bool := return (← getLCtx).usesUserName x.getId
  if (← isKnown stx[2]) && !(← stx[1].getArgs.allM isKnown) then
    throwErrorAt stx[2] "'{stx[2].getId}' is known already, so it is not clear whether this is about a new object"
  Term.elabTerm stx[0] type?

@[term_elab Distill.English.newInSlot] def elabNewInSlot : Term.TermElab := fun stx _ => do
  let x := stx[0][2][0]
  throwErrorAt x "'{x.getId}' is introduced in the middle of this. Introduce it in a sentence before, such as \"Let {x.getId} be a set.\""

/-- Whether something has introduced `x`, and not Lean by itself since nobody else has -/
private def isIntroduced (x : Name) : TermElabM Bool := do
  let byLean := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
  let around ← getAround
  let some d := (← getLCtx).findFromUserName? x | return false
  -- In a statement, what nobody has introduced can be there as an implicit argument.
  if d.binderInfo.isImplicit && around.isOnPaper && !around.isInProof then
    unless around.introduced.contains x.eraseMacroScopes do return false
  return !byLean.contains d.toExpr

@[term_elab Distill.English.knownTerm] def elabKnownTerm : Term.TermElab := fun stx type? => do
  unless ← isIntroduced stx[0].getId do throwErrorAt stx[0] "nothing above says what '{stx[0].getId}' is"
  Term.elabTerm stx[1] type?

@[term_elab Distill.English.letterAsClaim] def elabLetterAsClaim : Term.TermElab := fun stx type? => do
  let x := stx[0]
  let object? := (← getLCtx).findFromUserName? x.getId
  -- "Neither m nor n is even": unless `m` is a proposition, the same is said of it as of `n`.
  if stx.getNumArgs > 2 then
    let isClaim ← match object? with
      | some d => pure (← instantiateMVars d.type).isProp
      | none => pure false
    unless isClaim do return ← Term.elabTerm stx[2] type?
  unless ← isIntroduced x.getId do throwErrorAt x "nothing above says what '{x.getId}' is"
  Term.elabTerm stx[1] type?

@[term_elab Distill.English.ifNewTerm] def elabIfNewTerm : Term.TermElab := fun stx type? => do
  let isNew ← stx[0].getArgs.allM fun x => return !(← getLCtx).usesUserName x.getId
  Term.elabTerm (if isNew then stx[1] else stx[2]) type?

/-- "a / b ∈ ℤ" says that `b` divides `a`, and "n - m ∈ ℕ" that `m ≤ n`. For Lean, the quotient of integers is rounded and is always an
integer, so there would be nothing left of the sentence. Only what is among these numbers for a mathematician, too, says no more than what kind of
object it is. An operation that is not known here is refused. -/
private partial def staysNotIn? (e : Expr) : MetaM (Option MessageData) := do
  let e := e.consumeMData.headBeta
  let type ← whnfR (← inferType e)
  let isNat := type.isConstOf ``Nat
  if numberKind? type == some .fractions then
    -- "a / b ∈ ℚ" says that `b` is not 0, too.
    let some u := (← Informalize.unexpectedIn e).find? (·.why == .byZero) | return none
    return some m!"for Lean, '{u.whole}' is a number even if '{u.right}' is 0, so that it is one of these says nothing here. Say before it that '{u.right} ≠ 0'"
  unless isNat || type.isConstOf ``Int do return none
  let .const head _ := e.getAppFn | return none
  if head == ``OfNat.ofNat then return none
  let numbers := if isNat then "natural numbers" else "integers"
  let advice (say : MessageData) : MessageData := m!"Lean's {numbers} have a value for this in any case, so that it is one of them says nothing here. Say {say}"
  let args := e.getAppArgs
  -- "Suppose 2 | n. Then n/2 is an integer": what is known here can say why.
  let isRounded : MetaM Bool := do if isCalculation e then return (rounded? e).isSome else Informalize.isUnexpected e
  if head == ``HDiv.hDiv && args.size == 6 then
    unless ← isRounded do return none
    let notZero : MessageData := if args[5]!.nat?.isSome || args[5]!.int?.isSome then "" else m!", and that '{args[5]!} ≠ 0'"
    return some <| advice m!"'{← ppExpr args[5]!} divides {← ppExpr args[4]!}'{notZero}"
  if head == ``HSub.hSub && args.size == 6 && isNat then
    unless ← isRounded do return none
    return some <| advice m!"'{← ppExpr args[5]!} ≤ {← ppExpr args[4]!}'"
  let stays := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HPow.hPow, ``HMod.hMod, ``Neg.neg, ``Min.min, ``Max.max, ``Nat.cast, ``Int.cast]
  -- `Nat.sub`, `Nat.pred` and `Int.fdiv` are the same without a sign.
  let ofLean := [``Nat, ``Int].contains head.getPrefix && ![``Nat.succ, ``Nat.gcd, ``Nat.lcm, ``Int.natAbs, ``Int.gcd, ``Int.lcm, ``Int.ofNat].contains head
  if !stays.contains head && (((← getEnv).getProjectionFnInfo? head).any (·.fromClass) || ofLean) then
    return some <| advice m!"what it has to do with other numbers"
  args.findSomeM? fun x => do if ← isType x then return none else staysNotIn? x

/-- `e`, which `x` stands for, and of which the sentence says what kind of object it is -/
private def elabAmong (x : Syntax) (e : Expr) : TermElabM Expr := do
  Term.synthesizeSyntheticMVars
  if let some message ← staysNotIn? (← instantiateMVars e) then throwErrorAt x message
  return e

@[term_elab Distill.English.amongTerm] def elabAmongTerm : Term.TermElab := fun stx type? => do
  elabAmong stx[0] (← Term.elabTerm stx[0] type?)

/-- "f : B → A is injective" for a function `f` that goes from `A` to `B` -/
private def checkFunction (x : Syntax) (wanted : Expr) : TermElabM Unit := do
  let some f := (← getLCtx).findFromUserName? x.getId | return
  let given ← instantiateMVars f.type
  unless (← instantiateMVars wanted).isForall && given.isForall do return
  unless ← isDefEq given wanted do
    throwErrorAt x "above, this is '{x.getId} : {← ppExpr given}', and not '{x.getId} : {← ppExpr wanted}'"

@[term_elab Distill.English.ofKindTerm] def elabOfKindTerm : Term.TermElab := fun stx type? => do
  let type ← Term.elabType stx[1]
  for x in stx.getArgs.extract 2 stx.getNumArgs do
    checkFunction x type
    discard <| elabAmong x (← Term.elabTermEnsuringType x type)
  Term.elabTerm stx[0] type?

@[term_elab Distill.English.previousTerm] def elabPreviousTerm : Term.TermElab := fun stx _ => do
  let count := (stx[0][0].getAtomVal.toNat?).getD 1
  let mut facts : Array Expr := #[]
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if facts.size == count then break
    if !d.isImplementationDetail then if ← isProp d.type then facts := facts.push d.type
  if facts.size < count then throwErrorAt stx[0] "there are not {count} facts before this"
  return joinWith false facts.reverse

@[term_elab Distill.English.failedTerm] def elabFailedTerm : Term.TermElab := fun stx _ =>
  throwErrorAt stx[0] stx[0][0].getAtomVal

/-- The object that is bound in `e` without a type that Lean could find. -/
private partial def untypedObject? (e : Expr) : Option Name :=
  (e.find? fun
    | .forallE _ (.mvar _) _ _ | .lam _ (.mvar _) _ _ => true
    | _ => false).map fun e => e.bindingName!

@[term_elab Distill.English.untypedTerm] def elabUntypedTerm : Term.TermElab := fun stx type? => do
  let saved ← saveState
  try Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm stx[0] type? catch e =>
    if (isAutoBoundImplicitLocalException? e).isSome then throw e
    saved.restore
    let found ← withoutModifyingState do
      try
        let e ← Term.withoutErrToSorry <| Term.elabTerm stx[0] type?
        return untypedObject? (← instantiateMVars e)
      catch _ => return none
    let some x := found | throw e
    let x := x.eraseMacroScopes
    let place := (stx.find? fun s => s.isIdent && s.getId.eraseMacroScopes == x).getD stx
    throwErrorAt place "Distill cannot tell what kind of object '{x}' is. Say it, as in 'natural number {x}'"

@[term_elab Distill.English.rankedTerm] def elabRanked : Term.TermElab := fun stx type? => do
  let rankOf (r : SyntaxNodeKind) : Nat := match r with | .num _ n => n | _ => 0
  let ranks := stx.getArgs.map fun r => rankOf r.getKind
  let mut first? : Option Exception := none
  -- What the parser says is wrong with a sentence matters if nothing else makes sense.
  let (problems, readings) := stx.getArgs.partition (·[0].isOfKind dpProblem)
  for rank in ranks.toList.eraseDups do
    let group := readings.filter fun r => rankOf r.getKind == rank
    let (found?, errors) ← onlyOne? (group.map fun r => Term.elabTermEnsuringType r[0] type?) fun es =>
      throwErrorAt stx "This can mean {MessageData.joinSep (es.map toMessageData).toList " or "}. \
        Say which one is meant"
    if let some e := found? then return e
    -- A reading that only asks for a letter to be introduced makes sense so far. Lean introduces it, and reads all of this again.
    first? := first? <|> errors.find? (isAutoBoundImplicitLocalException? · |>.isSome) <|> errors[0]?
  if let some p := problems[0]? then
    unless first?.any isRequest do throwErrorAt p[0] p[0][0].getAtomVal
  throw (first?.getD (.error stx "This sentence has no meaning in Lean"))

/-- What to say if `m` is where a function goes, what a relation is about, or a part of the type of anything else but elements and sets. "If g ∘ f is injective" does not say where `g` goes to, and neither does
"if g ∘ f is injective for some g". To take a set that is there would make the theorem one about fewer functions, or a false one. So it counts for
every object of `e`, whatever has introduced it. -/
private def functionWithout? (m : MVarId) (xs : Array Expr) (e : Expr) : MetaM (Option MessageData) := do
  let isOpen (type : Expr) : MetaM Bool := do
    let type ← instantiateMVars type
    return (type.findMVar? (· == m)).isSome && !isOfSets (.mvar m) type && !(← isProp type)
  let message (x : Name) (type : Expr) (isFree : Bool) : MetaM MessageData := do
    let x := x.eraseMacroScopes
    unless (← whnf (← instantiateMVars type)).isForall do return m!"this does not say what kind of object '{x}' is. Say it where '{x}' is introduced"
    let isRelation ← forallTelescopeReducing (← instantiateMVars type) fun _ to => return to.isProp
    return match isRelation, isFree with
      | true, true => m!"nothing says what '{x}' is a relation on. Say it in a sentence before, as in 'Let {x} be a relation on A.'"
      | true, false => m!"nothing says what '{x}' is a relation on. Say it there, as in 'relation {x} on A'"
      | false, true => m!"nothing says from where to where '{x}' goes. Say it in a sentence before, as in 'Let {x} : B → C be a function.'"
      | false, false => m!"nothing says from where to where '{x}' goes. Say it there, as in '{x} : B → C'"
  for x in xs do
    let type ← inferType x
    if ← isOpen type then return some (← message (← x.fvarId!.getUserName) type true)
  let found ← IO.mkRef none
  Meta.forEachExpr' (← instantiateMVars e) fun part => do
    if (← found.get).isSome then return false
    if part.isForall || part.isLambda then
      if ← isOpen part.bindingDomain! then found.set (some (← message part.bindingName! part.bindingDomain! false))
    return true
  found.get

/-- Put a variable for each type in `e` that nothing says. The names in `e` are still free. -/
private def forAnyType (letter : Name) (e : Expr) : TermElabM Expr := do
  let xs := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
  let mut unknown ← getMVars e
  for x in xs do unknown := unknown ++ (← getMVars (← inferType x))
  -- In "For all x, if x = x, then P", `x` is there before the "if", so its type cannot be one that is introduced with it.
  let mut outside := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail || xs.contains d.toExpr do outside := outside ++ (← getMVars d.type)
  for m in unknown do
    if (← m.isAssigned) || outside.contains m then continue
    let type ← whnf (← instantiateMVars (← m.getType))
    unless type.isSort do continue
    if let some message ← functionWithout? m xs e then throwError message
    if let some α ← ambientType? type then m.assign α; continue
    -- Lean starts again with a type of this name, which is here then.
    let some α ← xs.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == letter | throwAutoBoundImplicitLocal letter
    -- "If x = y, then y = x" is about any `x` and `y`. "If for all sets A, P, then Q" does not suppose `P` for the sets of one type only.
    -- "If A ⊆ B, then …" is about any `A` and `B` in the same way.
    let isOfObject ← xs.anyM fun x => do
      let type ← instantiateMVars (← inferType x)
      return x != α && isElementOrSetOf (.mvar m) type
    let kind ← inferType α
    unless isOfObject && (← isDefEq kind (.sort (.succ (← mkFreshLevelMVar)))) && (← isDefEq type (← instantiateMVars kind)) do
      let withIt? ← xs.findM? fun x => return ((← instantiateMVars (← inferType x)).findMVar? (· == m)).isSome
      let isSet ← match withIt? with
        | some x => do let type ← whnfR (← inferType x); pure type.isApp
        | none => pure <| (e.find? (· matches .const (.str _ "Set") _)).isSome
      if isSet then throwError "this does not say what the sets in it are sets of. Say it, as in 'a set A of integers'"
      let some x := withIt? | throwError "this does not say what kind of objects these are. Introduce them, as in \"Let x be an integer.\""
      let x := (← x.fvarId!.getUserName).eraseMacroScopes
      throwError "this does not say what kind of object '{x}' is. Say it, as in '{x} ∈ ℤ'"
    m.assign α
  instantiateMVars e

/-- Elaborate `P`, and bind the names in it that are not known. Only what looks like a variable is one:
a longer word is a mistake, and Lean says so. With `assumed?`, this is something that is assumed, and is about every one of these letters. See
`isAboutEvery`. -/
private partial def elabGeneral (body : Syntax) (assumed? : Option (Array Name) := none) : TermElabM Expr := do
  withOptions (fun o => relaxedAutoImplicit.set (autoImplicit.set o true) false) <|
    Term.withoutErrToSorry <| Term.withAutoBoundImplicit do
      let e ← instantiateMVars (← Term.withSynthesize (Term.elabType body))
      -- "If A ⊆ C, then A ∪ B ⊆ C" does not say what these are sets of, so it is about sets of anything.
      -- The author can have used `α` for something else.
      let { introduced, .. } ← getAround
      -- Lean starts again with a letter that this has asked for. Then it is there, and is the one.
      let own := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
      let lctx := own.foldl (fun lctx x => lctx.erase x.fvarId!) (← getLCtx)
      let letter := (ownLetters.find? fun x => !introduced.contains x && !lctx.usesUserName x && (body.find? fun s => s.isIdent && s.getId.eraseMacroScopes == x).isNone).getD `τ
      let e ← forAnyType letter e
      let xs := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
      -- The type that `forAnyType` has added last is what the others are elements of.
      let types ← xs.filterM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes == letter
      if let some letters := assumed? then
        -- `P` in "x ∈ A implies P" counts, and what `x` is an element of does not.
        let new ← (xs.filter (!types.contains ·)).filterM fun x => return match ← whnf (← inferType x) with
          | .sort u => u.isZero
          | _ => true
        let new ← new.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes
        if new.size > 1 || !new.all letters.contains then
          let forAll := s!"for all {" and ".intercalate (new.toList.map toString)}"
          let every := " and ".intercalate (new.toList.map (s!"every '{·}'"))
          throwErrorAt body (if new.size > 1 then m!"is this about {every}, or does one of them stay the same? Say it, as in '{forAll}, …', or introduce \
            the one that stays the same before." else m!"is this about {every}? Say it where that is meant, as in '{forAll}, …'")
      let e ← mkForallFVars (types ++ xs.filter (!types.contains ·)) (← instantiateMVars e) (usedOnly := true)
      return e.updateForallBinderInfos (xs.toList.map fun _ => some .default)

@[term_elab Distill.English.generalTerm] def elabGeneralTerm : Term.TermElab := fun stx _ =>
  -- Only a name that is unknown makes this fail in another way than `P` itself.
  elabGeneral stx[0] (if stx.getNumArgs > 1 then some (stx[1].getArgs.map (·.getId)) else none)

/-! ## Noun phrases -/

/-- "an even integer n > 2 such that P", taken apart. -/
structure Described where
  names : Array Ident
  /-- The type of the objects, if the words say it. -/
  type? : Option Term
  /-- The noun names a property of types, such as "group". -/
  structure? : Option Syntax
  /-- What is said of the objects, one after another. -/
  conditions : Array Term
  /-- How many of these come from the words themselves, and not from "such that P" after them. -/
  own : Nat := conditions.size
  /-- Some words are a type that leaves open what it is made of, such as "set". -/
  isOpenType : Bool
  deriving Inhabited

/-- "P for some x ∈ A with Q" says `x ∈ A`, `P` and `Q`, in this order. -/
def Described.saying (d : Described) (facts : Array Term) : Described := { d with
  conditions := d.conditions.extract 0 d.own ++ facts ++ d.conditions.extract d.own d.conditions.size }

private def term (stx : Syntax) : Term := ⟨stx⟩

/-- "If P, then Q". For Lean, `P → Q` can also be about the elements of a type `P`, and it takes that if nothing
says what `P` is. In a sentence, what comes after "if" is a claim. -/
private def implies (p q : Term) : MacroM Term := do
  let claim (p : Term) : MacroM Term := if p.raw.isIdent then `((($p : Prop))) else return p
  `($(← claim p) → $(← claim q))

/-- The implications of a formula that is a claim, read in the same way. -/
private partial def asClaim (stx : Syntax) : MacroM Syntax := do
  if stx.isOfKind ``Lean.Parser.Term.arrow then
    let (p, q) := (← asClaim stx[0], ← asClaim stx[2])
    if !p.isIdent && !q.isIdent then return (stx.setArg 0 p).setArg 2 q
    return (← implies ⟨p⟩ ⟨q⟩).raw.copyHeadTailInfoFrom stx
  if [``«term_∧_», ``«term_∨_», ``«term_↔_»].any stx.isOfKind then
    return (stx.setArg 0 (← asClaim stx[0])).setArg 2 (← asClaim stx[2])
  if stx.isOfKind ``«term¬_» || stx.isOfKind ``Lean.Parser.Term.paren then return stx.setArg 1 (← asClaim stx[1])
  return stx

/-- A formula that may have words in it gets a better message if it means nothing. -/
private def formula (stx : Syntax) : Term :=
  let isWord (s : Syntax) := s.isIdent && (let w := s.getId.toString; w.length > 1 && w.toList.all Char.isAlpha)
  let hasWords := (stx.find? fun s => s.isOfKind ``Lean.Parser.Term.app && s[1].getArgs.any isWord).isSome
  term (if hasWords then mkNode ``formulaTerm #[stx] else stx)

/-- "A is a subset of itself": the word stands for what the sentence is about, if that is one object. -/
private def withItself (concept : Syntax) (subjects : Array Term) : Syntax :=
  if let #[x] := subjects then
    Id.run <| concept.replaceM fun s => pure <|
      if !(s.isIdent && s.getId == `itself) then none else if x.raw.isIdent then some (mkIdentFrom s x.raw.getId (canonical := true)) else some (x.raw.copyHeadTailInfoFrom s)
  else concept

def says (concept : Syntax) (subjects : Array Term) : Term :=
  term (mkNode ``conceptTerm #[mkNullNode, withItself concept subjects, mkNullNode (subjects.map (·.raw))])

/-- "The integer 3", where the noun has to be a word for its type -/
def called (noun : Syntax) (x : Term) : Term := term (mkNode ``calledTerm #[noun, x])

private def conjunction (ps : Array Term) : MacroM Term :=
  match ps.back? with
  | none => `(True)
  | some p => ps.pop.foldrM (init := p) fun p q => `($p ∧ $q)

/-- Give the objects without a name letters that nothing else in `stx` or in context has. -/
private def nameObjects (stx : Term) : TermElabM Term := do
  let mut stx := stx
  for name in [unnamed, otherUnnamed] do
    if (stx.raw.find? (·.getId == name)).isNone then continue
    let current := stx
    let isFree (x : Name) : TermElabM Bool :=
      return (current.raw.find? (·.getId == x)).isNone && !(← getLCtx).usesUserName x && !(← getAround).introduced.contains x
    let letter := (← [`x, `y, `z, `w, `u, `v].findM? isFree).getD (← mkFreshUserName `x)
    stx := ⟨← current.raw.replaceM fun s => return if s.getId == name then some (mkIdentFrom s letter (canonical := (s.getRange? (canonicalOnly := true)).isSome)) else none⟩
  return stx

/-- The type in `x ∈ ℤ`. A set `s` is not one, also if a library lets Lean turn it into a type. -/
def typeOfMember? (relation : Syntax) : TermElabM (Option Term) := do
  let `($_ ∈ $s) := relation | return none
  let type := do
    let e ← Term.elabTerm s none
    unless (← whnf (← inferType e)).isSort do throwError "not a type"
    return e
  match ← attempt type with
  | .ok _ => return some s
  | .error _ => return none

/-- "∃ k ∈ ℤ, P" says what kind of object `k` is, and no set is there for it to be in. -/
private partial def withKinds (stx : Syntax) : TermElabM Syntax := do
  match stx with
  | `(∃ $x:ident ∈ $T, $P) => if (← typeOfMember? (← `($x ∈ $T))).isSome then return ← `(∃ $x:ident : $T, $(⟨← withKinds P⟩))
  | `(∀ $x:ident ∈ $T, $P) => if (← typeOfMember? (← `($x ∈ $T))).isSome then return ← `(∀ $x:ident : $T, $(⟨← withKinds P⟩))
  | _ => pure ()
  match stx with
  | .node info kind args => return .node info kind (← args.mapM withKinds)
  | _ => return stx

/-- What `A ⊆ X` says that `A` is, if `X` is a type: the same as "a subset of X". -/
private def typeOfSubset? (relation : Syntax) : TermElabM (Option Term) := do
  let `($_ ⊆ $X) := relation | return none
  if (← typeOfMember? (← `(x ∈ $X))).isNone then return none
  let key := nextSlot (["subset", "of"].foldl nextWord WordClass.noun.key)
  for c in conceptsSaid (← getEnv) key do
    if let .lam _ _ (.app (.const kind _) (.bvar 0)) _ := c.value then
      if c.sense == .type then return some (← `($(mkCIdent kind) $X))
  return none

/-- The type of `X` in `A ⊆ X`, if `X` is a set of something that is known. -/
private def typeOfSuperset? (relation : Syntax) : TermElabM (Option Term) := do
  let `($_ ⊆ $X) := relation | return none
  let .ok (type, _) ← attempt (do instantiateMVars (← inferType (← Term.elabTerm X none))) | return none
  if type.hasMVar || !type.isAppOfArity `Distill.Set 1 then return none
  return some (term (mkNode ``typeOfTerm #[X]))

/-- The words say something of all of these objects together: "x and y are equal". -/
private def isAboutAll (env : Environment) (concept : Syntax) (objects : Nat) : Bool :=
  objects > 1 && (conceptsOf env concept).any (·.subjects.size == objects)

/-- `x ∈ A` for the name at the start of `y ∈ A`. -/
private def renameFirst (relation : Syntax) (x : Ident) : Syntax :=
  if relation.isOfKind choiceKind then relation.setArgs (relation.getArgs.map (·.setArg 0 x)) else relation.setArg 0 x

/-- Mark that the object which `d` introduces is new, if only its place in the sentence says so. -/
private def markNew (before : Array Ident) (d : Syntax) (names : Array Ident) (body : Term) : Term :=
  let phrase := ObjectPhrase.of d
  let isBare := d[0].getNumArgs == 0 && phrase.noun?.isNone
  match names.back? with
  | some last =>
    let others := before ++ (if phrase.relation?.isSome then names.pop else #[])
    if isBare && !others.isEmpty then term (mkNode ``newObjectTerm #[body, mkNullNode others, last]) else body
  | none => body

/-- `item` for each object, joined. -/
private def forEach (isOr : Bool) (objects : Array Term) (item : Term → TermElabM Term) : TermElabM Term := do
  let ps ← objects.mapM item
  let some last := ps.back? | `(True)
  ps.pop.foldrM (init := last) fun a b => if isOr then `($a ∨ $b) else `($a ∧ $b)

/-- Several readings of a sentence, as `Grammar.readWith` makes them. -/
private def isRanked (p : Syntax) : Bool := p.isOfKind choiceKind && p[0].getKind matches .num _ _

/-- A node of the grammar, and not a term that was made from one. -/
def isGrammarNode (p : Syntax) : Bool :=
  [dpProp, dpTerm, dpAnd, dpOr, dpImplies, dpWhenever, dpIff, dpIf, dpForEvery, dpExists, dpNot,
    dpUnless, dpNeither, dpSame, dpSays, dpSaysOf, dpFor, dpObjects, dpPrevious].any p.isOfKind

/-- "n is an integer", "x, y ∈ ℤ" and "A and B are sets with A ⊆ B", which say what kind of objects these are. Returns
their names and the noun phrase. -/
def saysWhatKind? (p : Syntax) : Option (Array Ident × Syntax) := do
  match Claim.of p with
  | .kind described => return ((namesInRelation described).map (⟨·⟩), described)
  | .saysOf subjects predicate =>
    let .noun described false := Predicate.of predicate | none
    guard <| subjects.all (·.isIdent) && (ObjectPhrase.of described).noun?.any (!·.isOfKind dcUnknown)
    return (subjects.map (⟨·⟩), described)
  | _ => none

/-- `saysWhatKind?`, also for "n ∈ ℤ". In "n ∈ A" for a set `A`, that is a fact like others. -/
def saysWhatKindHere? (p : Syntax) : TermElabM (Option (Array Ident × Syntax)) := do
  let formula := if p.isOfKind dpTerm then p[0] else p
  -- What has a meaning here is no new name: `nk`, if `n` and `k` are numbers.
  let hasMeaning (x : Ident) : TermElabM Bool := return (← factorsOf? x).isSome || (← valueOfSequence? x).isSome
  if let `($x:ident ∈ $_) := formula then
    if ← hasMeaning x then return none
    if (← typeOfMember? formula).isNone then return none
    return some (#[x], mkNode dnpDescribed #[mkNullNode, mkNullNode, mkNullNode, mkNullNode #[formula], mkNullNode, mkNullNode])
  let some (names, phrase) := saysWhatKind? p | return none
  if ← names.anyM hasMeaning then return none
  return some (names, phrase)

/-- `P`, where the sentence also says that these objects have this type. -/
private def ofKind (P type : Term) (objects : Array Term) : Term :=
  term (mkNode ``ofKindTerm (#[P.raw, type.raw] ++ objects.map (·.raw)))

/-- "x is an integer" -/
def saysKind (type x : Term) : Term := ofKind (mkCIdent ``True) type #[x]

/-- Mark `body`, which is what `p` means, if `p` does not say the type of every object. -/
private def untyped (p : Syntax) (body : Term) : Term :=
  let isUntyped (d : Syntax) := d.isOfKind dnpDescribed && let phrase := ObjectPhrase.of d; phrase.noun?.isNone && !phrase.isTyped
  if isRanked p || (p.isOfKind dpProp && isRanked p[0]) || (p.find? isUntyped).isNone then body
  else term (mkNode ``untypedTerm #[body])

/-- The noun is a word for a set. -/
private def isSetNoun (env : Environment) (noun : Syntax) : Bool :=
  (conceptsOf env noun).any fun c => c.sense == .type && c.value.getLambdaBody.getAppFn.constName?.any (·.getString! == "Set")

/-- Read a part of `p` with the sets that `p` introduces: `B` in "for every set B and every element x of B". Lean does not know them yet. -/
private def withSetsOf (p : Syntax) (read : TermElabM α) : TermElabM α := do
  let env ← getEnv
  let phrases := (p.getArgs ++ p.getArgs.flatMap (·.getArgs)).filter (·.isOfKind dnpDescribed)
  let names := phrases.flatMap fun d => if (ObjectPhrase.of d).noun?.any (isSetNoun env) then namesOf d else #[]
  if names.isEmpty then read else
    around (fun a => { a with sets := a.sets ++ names }) read

/-- The likeliest reading of a proposition, for what does not depend on types. -/
def mainReading (p : Syntax) : Syntax := Id.run do
  if isRanked p then return p[0][0]
  let p := unwrapChoice p
  let p := if p.isOfKind ``dpProposition then p[0] else p
  let p := if p.isOfKind dpProp then p[0] else p
  return if p.isOfKind choiceKind then p[0][0] else p

/-- The parts of `p` that `isOne` holds for, each without those inside of it. -/
private partial def allOf (p : Syntax) (isOne : Syntax → Bool) : Array Syntax :=
  if isOne p then #[p] else p.getArgs.flatMap (allOf · isOne)

/-- The letters in `p` that nobody has introduced, and that are no propositions -/
def lettersLeft (p : Syntax) : TermElabM (Array Name) := do
  let { propositions, bound, .. } ← getAround
  let lctx ← getLCtx
  -- "x R y" is about `x` and `y`, although it looks like `P x y`.
  let isRelation (R : Name) : MetaM Bool := do
    let some d := lctx.findFromUserName? R.eraseMacroScopes | return false
    let .forallE _ _ rest _ ← whnf (← instantiateMVars d.type) | return false
    return rest matches .forallE _ _ (.sort .zero) _
  let related ← (allOf p fun s => s.isOfKind ``Lean.Parser.Term.app && s[0].isIdent && s[1][0].isIdent).flatMapM fun s => do
    return if ← isRelation s[1][0].getId then freeNames s else #[]
  let propositions := propositions.filter fun x => !related.any (·.eraseMacroScopes == x)
  return ((freeNames p).map (·.eraseMacroScopes)).toList.eraseDups.toArray.filter fun x =>
    isOneLetter x.toString && !lctx.usesUserName x && !propositions.contains x && !bound.contains x

/-- Read what is said about `names`, which the words around it introduce. -/
def withBound {α : Type} (names : Array Name) (read : TermElabM α) : TermElabM α :=
  if names.isEmpty then read else around (fun a => { a with bound := a.bound ++ names.map (·.eraseMacroScopes) }) read

/-- What becomes of the letters in an implication that nothing says anything of. -/
inductive NewLetters where
  /-- "If n is even, then n^2 is even" is claimed, so it is about every `n`. -/
  | claimed
  /-- "x ∈ A implies x ∈ B" is assumed. See `isAboutEvery`. -/
  | assumed
  /-- They are there once for the whole sentence, and what is around this says what they are, or it is a mistake. That is so for every part of a sentence
  that is not one of the others. -/
  | fixed
  deriving BEq, Inhabited

/-- Whether `p`, which is assumed, is an implication about every `x`, as "x ∈ A implies x ∈ B". That is the one that has it on
both sides: "(x ∈ A implies x ∈ B) implies A = B" says nothing about an `x`, and "0 ∈ S implies k ∈ S" is about one `k`.

With two letters, one of them may be meant to stay the same, as `k` in "n ∈ S implies n > k", and somebody who reads it takes it for that. So the
author has to say it. "Whenever" does not say it either: "n > k whenever n ∈ S". Which letters nobody has introduced is only known when Lean has read
it, so `elabGeneral` asks. Returns the letters that it can be. -/
def isAboutEvery (p : Syntax) : TermElabM (Array Name) := do
  let (left, right) ← match Claim.of p with
    | .implies left right | .iff left right => pure (left, right)
    | _ => return #[]
  return (← lettersLeft p).filter fun x => (freeNames left).contains x && (freeNames right).contains x

private def aboutEvery (letters : Array Name) (t : Term) : Term :=
  if letters.isEmpty then t else ⟨mkNode ``generalTerm #[t, mkNullNode (letters.map (mkIdent ·))]⟩

private partial def withoutParentheses (p : Syntax) : Syntax := match Claim.of (mainReading p) with
  | .same p none => withoutParentheses p
  | _ => mainReading p

/-- "If x ∈ A implies x ∈ B, then A ⊆ B": nothing but the condition is about `x`, so it is about every `x` there, and not the whole sentence. -/
def isAboutItsOwn (condition claim : Syntax) : TermElabM Bool := do
  let own ← lettersLeft condition
  if own.isEmpty || own.any (freeNames claim).contains then return false
  let items := if condition.isOfKind dpAnd then listItems condition else #[condition]
  return items.all fun p => Claim.of (withoutParentheses p) matches .implies .. | .iff .. || !own.any (freeNames p).contains

mutual

/-- Take a noun phrase apart. `subjects?` are the objects it is said of, if they have names already. -/
partial def describe (stx : Syntax) (names? : Option (Array Ident) := none) : TermElabM Described := do
  let env ← getEnv
  let phrase := ObjectPhrase.of stx
  let noun? := phrase.noun?
  let named := (noun?.elim #[] (·.getArgs.filter (·.isOfKind dcNames))).flatMap listItems
  -- The words of the noun without the names inside it.
  let noun? := noun?.map fun n => n.setArgs (n.getArgs.filter (!·.isOfKind dcNames))
  let { relation?, isTyped, .. } := phrase
  let relationName? := if isTyped then none else relation?.bind (·.find? (·.isIdent))
  let names := named ++ phrase.names ++ relationName?.toArray
  -- "Let x be an integer y" gives two names to one object.
  -- Whether a word is a name is not known while another one is not known.
  if let some given := names? then if (stx.find? (·.isOfKind dcUnknown)).isNone then if let some other := names.find? fun x => !given.any (·.getId == x.getId) then
    throwErrorAt other "'{other}' is another name for something that has one already"
  let names : Array Ident := names?.getD (names.map (⟨·⟩))
  let names := if names.isEmpty then #[mkIdent unnamed] else names
  -- "x, y ∈ A" is about both, but "m and n > m" is only about `n`.
  let related : Array Term := match relation?, relationName? with
    | some r, some last =>
      let isAboutOthers := names.any fun x => x.getId != last.getId && (r.find? (·.getId == x.getId)).isSome
      if isAboutOthers then #[term r] else names.map fun x => term (renameFirst r x)
    | some r, none => if isTyped then #[] else #[term r]
    | none, _ => #[]
  let mut conditions := #[]
  -- `n ∈ ℤ` and `B ⊆ ℤ` say what kind of object this is, and the noun has to fit that: "Let B ⊆ ℤ be a nonempty set".
  let ofRelation? ← match relation? with
    | some r => if isTyped then pure (some (term r)) else pure ((← typeOfMember? r) <|> (← typeOfSubset? r))
    | none => pure none
  -- In "Let B ⊆ A be a nonempty set", `B` is a set of the same things as `A`, if that is known.
  let ofSet? ← match relation? with
    | some r => if isTyped || ofRelation?.isSome then pure none else typeOfSuperset? r
    | none => pure none
  let mut type? := ofRelation?
  let mut structure? := none
  let mut isOpenType := false
  if let some noun := noun? then
    let concepts := conceptsOf env noun
    -- "element of ℤ" is about a type, and "element of A" about a set.
    let isType ← if !(concepts.any (·.sense == .type) && concepts.any (·.sense != .type)) then
        pure (concepts.isEmpty || concepts.any (·.sense == .type))
      else match ← attempt (Term.elabType (mkNode ``conceptType #[noun])) with
        | .ok _ => pure true
        -- A name that nothing introduced can only be a type, which Lean then adds: "element of α".
        | .error e =>
          -- In "A is a subset of B" both are the same kind of thing, so `B` is a set as well.
          let ofOneKind ← concepts.anyM fun c => do
            if c.sense == .type then return false
            lambdaTelescope c.value fun xs _ => do
              let types ← xs.filterMapM fun x => do
                let d ← x.fvarId!.getDecl
                return if d.binderInfo.isExplicit then some d.type else none
              return types.size == 2 && types[0]! == types[1]!
          let { sets, .. } ← getAround
          pure ((isAutoBoundImplicitLocalException? e).any (!sets.contains ·) && !ofOneKind)
    if isType then
      let isOpen := ofRelation?.isNone && concepts.any (·.isOpen)
      if isOpen then type? := ofSet?
      type? := some (term (mkNode ``conceptType (#[noun] ++ (type?.map (·.raw)).toArray)))
      isOpenType := isOpen && ofSet?.isNone
    else if concepts.any (·.sense == .ofType) then structure? := some noun
    else conditions := names.map (says noun #[·])
  for a in phrase.adjectives do
    -- "x in A" is `x ∈ A`.
    if wordsOf a == "in" then if let #[x] := names then
      let member ← `($x:ident ∈ $(term (a.getArgs.find? (·.isOfKind dcSlot)).get![0]))
      if let some t ← typeOfMember? member then type? := type? <|> some t; continue
    if isAboutAll env a names.size then
      conditions := conditions.push (says a names)
    else conditions := conditions ++ names.map (says a #[·])
  if ofRelation?.isNone then conditions := conditions ++ related
  let own := conditions.size
  if let some condition := phrase.condition? then
    let isPredicate := !(Predicate.of condition matches .other)
    let sets := if noun?.any (isSetNoun env) then names.map (·.getId) else #[]
    let P ←
      -- A name that is new in "such that a n < ε whenever n ≥ N" is any number.
      if isPredicate then said condition (names.map (⟨·.raw⟩)) else (asserted condition ·) <$> around (fun a => { a with sets := a.sets ++ sets }) (withBound (names.map (·.getId)) (propToTerm condition .assumed))
    -- "such that every element of A is even" is about objects without a name of its own.
    conditions := conditions.push (← if names.any (·.getId == unnamed) then pure P else nameObjects P)
  return { names, type?, structure?, conditions, own, isOpenType }

/-- The meaning of a node of the grammar. With `general`, names that are not known in "if P, then Q"
stand for any object. -/
partial def propToTerm (p : Syntax) (general : NewLetters) : TermElabM Term :=
  withBound ((Claim.of p).objects.flatMap namesOf) <|
    if [``dpForEvery, ``dpExists, ``dpFor].any p.isOfKind then withSetsOf p (propToTermHere p general) else propToTermHere p general

/-- See `propToTerm`. -/
partial def propToTermHere (p : Syntax) (general : NewLetters) : TermElabM Term := withRef p do
  let args := p.getArgs
  let implication (condition claim : Syntax) : TermElabM Term := do
    -- "If f : A → B is injective and g : B → C is injective, then …": each part can say what kind of object something is, for all that comes
    -- after it, so this is "if …, then if …, then …".
    if general == .claimed && (saysWhatKind? condition).isSome then
      let (before, condition') := introducedInSlots condition
      unless before.isEmpty do
        return ← propToTerm (before.foldr (fun d rest => mkForEvery #[d] rest) (mkIfThen condition' claim)) general
    -- What comes after "f : A → B" or "A is a set" only makes sense with that. "x is an upper bound for S and x ≤ y" is one assumption.
    let env ← getEnv
    let isNeeded (item : Syntax) : Bool := (saysWhatKind? item).any fun (_, phrase) => (ObjectPhrase.of phrase).relation?.isSome || (phrase.find? fun s =>
      s.isOfKind objectInSlot || (s.isOfKind dcNoun && (conceptsOf env s).any (·.sense == .type))).isSome
    if condition.isOfKind dpAnd && (listItems condition).any isNeeded then
      -- What kind of objects these are comes first, wherever the sentence says it: "n < 1 and n is an integer" is about integers.
      let (kinds, others) := (listItems condition).partition (saysWhatKind? · |>.isSome)
      let items := kinds ++ others
      let nested := items.pop.foldr (init := mkIfThen items.back! claim) mkIfThen
      return ← propToTerm nested general
    if let some (names, phrase) ← saysWhatKindHere? condition then
      -- "If n is an integer, then …" is about every integer, unless `n` is known already. Where it is assumed, both sides have to be about it, as in
      -- `isAboutEvery`.
      unless general == .claimed || names.all fun x => (freeNames claim).contains x.getId do
        return ← liftMacroM (implies (← propToTerm condition .fixed) (← propToTerm claim .fixed))
      let every ← forEvery (← describe phrase (some names)) (← withBound (names.map (·.getId)) (propToTerm claim general))
      let known ← try liftMacroM (implies (← propToTerm condition .fixed) (← propToTerm claim .fixed)) catch _ => propToTerm claim .fixed
      return term (mkNode ``ifNewTerm #[mkNullNode names, every, known])
    let every ← if general == .assumed then isAboutEvery p else pure #[]
    let ofClaim := if general == .claimed then .fixed else general
    let t ← withBound every do
      liftMacroM (implies (← propToTerm condition (if ← isAboutItsOwn condition claim then .assumed else .fixed)) (← propToTerm claim ofClaim))
    return if general == .claimed then term (mkNode ``generalTerm #[t]) else aboutEvery every t
  match p.getKind with
  | `null => propToTerm p[0] general
  | ``dpProp => propToTerm p[0] general
  | `choice =>
    return term (mkNode ``rankedTerm (← args.mapM fun r => do
      try return r.setArg 0 (untyped r[0] (← propToTerm r[0] general))
      catch e =>
        let message := Syntax.atom (e.getRef.getHeadInfo) (← e.toMessageData.toString)
        return r.setArg 0 (mkNode ``failedTerm #[mkNode dpFailed #[message]])))
  | ``dpProblem => return term p
  | ``dpTerm =>
    if p[0].isOfKind ``letterAsClaim then
      let letter := p[0].setArg 1 (← meaning p[0][0])
      if letter.getNumArgs > 2 then return term (letter.setArg 2 (← propToTerm p[0][2] general))
      return term letter
    meaning p[0]
  | ``dpObjects =>
    let d ← describe p[0]
    let P ← liftMacroM (conjunction d.conditions)
    return d.type?.elim P fun type => ofKind P type (d.names.map (⟨·.raw⟩))
  | ``dpPrevious =>
    let words := p[0].getArgs.toList.map (·.getAtomVal)
    let count := [("two", 2), ("three", 3), ("four", 4), ("five", 5)].findSome? fun (w, n) => if words.contains w then some n else none
    return term (mkNode ``previousTerm #[mkNullNode #[mkAtomFrom p[0] (toString (count.getD 1))]])
  | ``dpSame =>
    let P ← propToTerm p[1] general
    return if p[0].isOfKind dpKnown then term (mkNode ``knownTerm #[p[0][0], P]) else P
  | ``dpAnd | ``dpOr =>
    let items ← (listItems p).mapM fun item => do
      -- "x ∈ A and B": say that `B` is not a statement.
      if item.isOfKind dpTerm then
        if item[0].isOfKind ``letterAsClaim then return term (item[0].setArg 1 (← meaning item[0][0] (hasWords := true)))
        meaning item[0] (hasWords := true)
      else propToTerm item general
    -- "x = 2 * a and a ∈ ℤ" says one thing about `x`, and what `a` is.
    let isKind (t : Term) := t.raw.isOfKind ``ofKindTerm && t.raw[0].isIdent && t.raw[0].getId.eraseMacroScopes == `True
    let (kinds, facts) := if p.isOfKind dpAnd then items.partition isKind else (#[], items)
    let items := if facts.isEmpty then items else facts
    if !kinds.isEmpty && !facts.isEmpty then
      let P ← liftMacroM (conjunction items)
      return kinds.foldl (init := P) fun P kind => term (kind.raw.setArg 0 P)
    let join (a b : Term) := if p.getKind == ``dpAnd then `($a ∧ $b) else `($a ∨ $b)
    items.pop.foldrM (init := items.back!) join
  | kind => match Claim.of p with
    | .implies condition claim => implication condition claim
    | .unless claim exception => `(¬ $(← propToTerm exception .fixed) → $(← propToTerm claim .fixed))
    | .iff left right => do
      let shared := (← lettersLeft left).filter (← lettersLeft right).contains
      -- "Suppose that x ∈ A if and only if x ∈ B" is about one `x` on both sides.
      let every ← if general == .assumed then isAboutEvery p else pure #[]
      let isAbout := general == .claimed && !shared.isEmpty
      -- Each side is assumed for the other one.
      let ofPart := if isAbout then .fixed else if general == .claimed then .assumed else general
      let t ← withBound every `($(← propToTerm left ofPart) ↔ $(← propToTerm right ofPart))
      return if isAbout then term (mkNode ``generalTerm #[t]) else aboutEvery every t
    | .not claim => `(¬ $(← propToTerm claim .fixed))
    | .neither left right => `(¬ $(← propToTerm left .fixed) ∧ ¬ $(← propToTerm right .fixed))
    | .forEvery objects claim =>
      -- "for any two integers m and n and any set A"
      if p.isOfKind dpForEvery then
        let named := objects[0]?.elim #[] namesOf
        unless named.isEmpty do checkCount p[0] named.size
      quantified (if p.isOfKind dpFor then p[2] else p[1]) (some (← propToTerm claim general)) fun d body? => do forEvery d (← body?.getDM `(True))
    | .thereIs howMany objects claim? => do
      let phrases := if p.isOfKind dpFor then p[2] else mkNullNode (p.getArgs.extract 1 p.getNumArgs)
      if howMany == .one then
        if h : objects.size = 1 then return ← thereIsOne (← describe objects[0])
        throwErrorAt p "Say this for one object, as in 'there is exactly one x such that …'"
      let body? ← claim?.mapM (propToTerm · general)
      let some' ← quantified phrases body? fun d body? => thereIs (if p.isOfKind dpFor then d.saying body?.toArray else
        { d with conditions := d.conditions ++ body?.toArray })
      if howMany == .none then `(¬ $some') else return some'
    | .saysOf subjects predicate =>
      let said' ← subjects.mapM subject
      if p[0].getArgs.any fun s => s.isOfKind nullKind && hasWord s ["or"] then
        forEach (isOr := true) said' fun s => said predicate #[s]
      else said predicate said'
    | .says howMany object predicate =>
      let d ← describe object
      let body ← said predicate (d.names.map (⟨·.raw⟩))
      match howMany with
      | none => forEvery d body
      | some .some => thereIs { d with conditions := d.conditions.push body }
      | some _ => `(¬ $(← thereIs { d with conditions := d.conditions.push body }))
    | _ => throwErrorAt p "this is not a proposition ({kind})"

/-- What a formula means as a proposition. "n ∈ ℤ" only says what kind of object `n` is. -/
partial def meaning (stx : Syntax) (hasWords := false) : TermElabM Term := do
  if let `($x ∈ $_) := stx then
    if let some type ← typeOfMember? stx then return ofKind (← `(True)) type #[x]
  let stx ← liftMacroM (asClaim stx)
  let stx ← withKinds stx
  return if hasWords then term (mkNode ``formulaTerm #[stx]) else formula stx

/-- `make` for each noun phrase in a list, around `body?`. -/
partial def quantified (phrases : Syntax) (body? : Option Term)
    (make : Described → Option Term → TermElabM Term) : TermElabM Term := do
  let mut described := #[]
  let mut before : Array Ident := #[]
  for part in phrases.getArgs do
    if part.isOfKind dnpDescribed then
      let d ← describe part
      described := described.push (part, before, d)
      before := before ++ d.names
    -- "for every x and every y" says that `y` is another object.
    else if hasWord part ["every", "all", "any", "each"] then before := #[]
  let some all ← described.foldrM (init := body?) fun (_, _, d) body? => some <$> make d body? | `(True)
  return described.foldr (init := all) fun (part, before, d) all => markNew before part d.names all

/-- "the integer n" is `n`, and Lean checks that it is an integer. -/
partial def subject (stx : Syntax) : TermElabM Term := do
  if !stx.isOfKind dsThe then return term stx
  let x := term stx[2]
  if (conceptsOf (← getEnv) stx[1]).any (·.sense == .type) then return called stx[1] x
  else return x

/-- What a predicate says of some objects. -/
partial def said (predicate : Syntax) (subjects : Array Term) : TermElabM Term := do
  let isNegated := hasWord predicate[0] ["not"]
  -- "A and B are not empty" says it of each. "are not both" and "are not equal" are about all of them.
  if isNegated && subjects.size > 1 && !hasWord predicate[0] ["both", "all", "each"] then
    let env ← getEnv
    let isAbout (s : Syntax) := [dcAdjective, dcNoun, dcVerb].any s.isOfKind && isAboutAll env s subjects.size
    if (predicate[1].find? isAbout).isNone then
      return ← forEach (isOr := false) subjects fun s => said predicate #[s]
  let body ← match predicate.getKind with
    | ``dvVerb => pure (says predicate[1] subjects)
    | ``dvHas =>
      let words := predicate[0].getArgs.toList.map (·.getAtomVal)
      let ps ← subjects.mapM fun s => do
        let of_ ← predicate[1].replaceM fun part =>
          return if part.isIdent && part.getId == theSubject then some s.raw else none
        let d ← describe of_
        if words.contains "no" then `(¬ $(← thereIs d))
        else if words.contains "unique" || words.contains "exactly" then thereIsOne d
        else thereIs d
      liftMacroM (conjunction ps)
    | ``dvSatisfies => propToTerm predicate[1] .fixed
    | ``dvAdjectives =>
      let adjectives := listItems predicate[1]
      let isOr := predicate[1].getArgs.any fun s => s.isOfKind nullKind && hasWord s ["or"]
      let sayOne (a : Syntax) : TermElabM Term :=
        if a.isOfKind dvAdjectives then said (a.setArg 1 (mkNullNode #[a[1]])) subjects else return says a subjects
      let isNeither := hasWord predicate[0] ["neither"]
      -- "x and y are positive or even" says it of each.
      if isOr && subjects.size > 1 then
        return ← forEach (isOr := false) subjects fun s => said predicate #[s]
      -- "a and b are neither 0 nor 1" says it of each, too. Only "neither disjoint nor equal" is about both together.
      if isNeither then
        let env ← getEnv
        return ← forEach false (adjectives.map term) fun a => do
          if isAboutAll env a subjects.size then return ← `(¬ $(says a subjects))
          forEach false subjects fun s => `(¬ $(says a #[s]))
      forEach isOr (adjectives.map term) fun a => sayOne a
    | _ =>
      -- "x and y are elements of A with x ≠ y" says `x ≠ y` once.
      let condition := predicate[1][5]
      let isShared := subjects.size > 1 && isGrammarNode condition[1]
      let predicate := if isShared then predicate.setArg 1 (predicate[1].setArg 5 mkNullNode) else predicate
      let shared ← if isShared then pure #[← propToTerm condition[1] .fixed] else pure #[]
      let ps ← subjects.flatMapM fun (s : Term) => do
        -- "n is an even integer" is about the object that `n` stands for.
        let x := mkIdentFrom s.raw (← mkFreshUserName `x)
        let d ← describe predicate[1] (some #[x])
        if let some noun := predicate[1][1].getArgs[0]? then
          if noun.isOfKind dcUnknown then
            throwErrorAt noun "{unknownWords (← getEnv) noun (isNoun := true)}"
        if let some noun := d.structure? then
          throwErrorAt noun "'{wordsOf noun}' is a structure on a type, so it cannot be claimed. \
            Introduce the type with it"
        if d.conditions.isEmpty && !isShared then
          if let some type := d.type? then
            let other? : Option (Option String × String) ← withoutModifyingState do
              let e ← Term.elabTerm s none
              let said ← Term.elabType type
              Term.synthesizeSyntheticMVarsNoPostponing
              let its ← instantiateMVars (← inferType e)
              let said ← instantiateMVars said
              if said.hasExprMVar then return none
              if its.hasExprMVar then return some (none, toString (← ppExpr said))
              if ← isDefEq its said then return none
              return some (some (toString (← ppExpr its)), toString (← ppExpr said))
            if let some (its?, said) := other? then
              let its : MessageData := match its? with | some its => m!"is an element of {its} and not of {said}, so" | none => "is a formula and no new object, and"
              throwErrorAt predicate "'{s}' {its} this cannot be said in this way. Say that it is equal to one, as in 'there is m ∈ {said} with {s} = m'"
          throwErrorAt predicate "this only says what kind of object it is, which is known already"
        let object ← match d.type? with
          | some type =>
            let among := term (mkNode ``amongTerm #[s.raw])
            if type.raw.isOfKind ``conceptType then pure (called type.raw[0] among) else `(($among : $type))
          | none => pure s
        d.conditions.mapM fun c => return ⟨← c.raw.replaceM fun part => do
          if !(part.isIdent && part.getId == x.getId) then return none
          -- "itself" stands somewhere else, and that place is read, too.
          return if (part.getRange? (canonicalOnly := true)).isSome && object.raw.isIdent then some (mkIdentFrom part object.raw.getId (canonical := true)) else some object.raw⟩
      liftMacroM (conjunction (ps ++ shared))
  if isNegated then `(¬ $body) else return body

partial def forEvery (d : Described) (body : Term) : TermElabM Term := do
  -- "for every set A, P": what comes after it is a claim, and not a kind of object, so `P` is no type.
  let body ← if body.raw.isIdent then `((($body : Prop))) else pure body
  let body ← d.conditions.foldrM (init := body) fun c body => `($c → $body)
  let type ← d.type?.getDM `(_)
  d.names.foldrM (init := body) fun (x : Ident) body => do
    match d.structure? with
    | some c =>
      let inst := says c #[⟨x.raw⟩]
      let body ← `(∀ [$inst], $body)
      let body ← (operationsOf (← getEnv) c).foldrM (init := body) fun operation body => `(∀ [$(mkCIdent operation) $x:ident], $body)
      `(∀ ($x:ident : Type _), $body)
    | none => `(∀ ($x : $type), $body)

partial def thereIs (d : Described) : TermElabM Term := do
  if let some c := d.structure? then throwErrorAt c "Lean cannot say that such a type exists"
  let body ← liftMacroM (conjunction d.conditions)
  let type ← d.type?.getDM `(_)
  d.names.foldrM (init := body) fun (x : Ident) body => `(∃ $x:ident : $type, $body)

/-- Lean's core has no word for this, so it is written out, as Mathlib's `∃!` is. -/
partial def thereIsOne (d : Described) : TermElabM Term := do
  let #[x] := d.names | throwError "say this for one object"
  let y := mkIdentFrom x (if x.getId == unnamed then otherUnnamed else x.getId.appendAfter "'")
  let body ← liftMacroM (conjunction d.conditions)
  let other : Term := ⟨← body.raw.replaceM fun s =>
    return if s.isIdent && s.getId == x.getId then some y.raw else none⟩
  let type ← d.type?.getDM `(_)
  `(∃ $x:ident : $type, $body ∧ ∀ ($y : $type), $other → $y = $x)

end

@[term_elab Distill.English.objectsAsSet] def elabObjectsAsSet : Term.TermElab := fun stx type? => do
  let d ← describe stx[1]
  let #[x] := d.names | throwErrorAt stx[1] "a set of objects needs one name for them, as in 'the set of all integers n such that …'"
  let P ← liftMacroM (conjunction d.conditions)
  -- "primes" are some of the natural numbers, which `P` says.
  let has ← match d.type? with
    | some type => `(fun $x:ident : $type => $P)
    | none => `(fun $x:ident => $P)
  Term.elabTerm (← nameObjects (← `($(mkCIdent `Distill.Set.mk) $has))) type?

/-! ## Uses in statements and proofs -/

/-- The likeliest reading of a noun phrase. Readings differ in where a formula ends. -/
def mainPhrase (phrase : Syntax) : Syntax :=
  let phrase := if phrase.isOfKind `Distill.English.dnpDescription then phrase[0] else phrase
  if phrase.isOfKind choiceKind then phrase[0][0] else phrase

/-- `withObjectsOf` the likeliest readings. See `withKind` for several objects. -/
def phraseWithKind (objects kind : Syntax) : Syntax := withObjectsOf (mainPhrase objects) (mainPhrase kind)

/-- "Let `objects` be `article` `kind`": one phrase for each of the objects. Each can say something of its own object already, as "m ∈ ℤ" does.
- "Let m ∈ ℤ and n be an even integer" says of `n` alone that it is even. Without "an integer", nothing would say what `n` is.
- "Let m ∈ ℤ and n ∈ ℤ be even" and "Let f : A → B and g : B → C be functions" are about all of them. -/
def withKind [Monad m] [MonadError m] (objects : Array Syntax) (article kind : Syntax) : m (Array Syntax) := do
  for object in objects do
    let phrase := mainPhrase object
    if !isInSymbols phrase || (ObjectPhrase.of phrase).condition?.isSome then
      throwErrorAt object "Say what '{shown object}' is in a sentence of its own"
  let saysMore (object : Syntax) : Bool := (ObjectPhrase.of (mainPhrase object)).relation?.isSome
  let isAboutLast := article.getNumArgs > 0
  if let some silent := objects.pop.find? (!saysMore ·) then if isAboutLast then
    throwErrorAt silent "This does not say what '{shown silent}' is. Say it for each object, as in 'Let x ∈ ℤ and let y be …'"
  if isAboutLast then
    let names := namesOf (mainPhrase objects.back!)
    if names.size > 1 then
      throwErrorAt kind "This is about one object, and '{shown objects.back!}' has {names.size}. Say it for all of them, as in 'be integers', or for each"
    return objects.pop.push (phraseWithKind objects.back! kind)
  if objects.any saysMore && !objects.all saysMore then
    throwErrorAt kind "Only some of these objects say what they are, so this could be about all or about one. Say it for each, as in 'Let x ∈ ℤ and let y be …'"
  return objects.map (phraseWithKind · kind)

/-- Whether this is a noun phrase, and not a proposition. -/
def isDescription (phrase : Syntax) : Bool := (mainPhrase phrase).isOfKind dnpDescribed

/-- `x` and `y` in "Let (x, y) ∈ A × B" -/
def namesOfPair? (stx : Syntax) : Option (Array Ident) := match stx with
  | `(($x:ident, $y:ident)) => some #[x, y]
  | _ => none

/-- The objects of a phrase that only names one, as in `Let x.`, `Let x : T.` and `Let x ∈ A.` -/
def plainIntro? (phrase : Syntax) : Option (Intro Syntax) := do
  let phrase := mainPhrase phrase
  let { names, relation?, isTyped, condition?, .. } := ObjectPhrase.of phrase
  guard <| isInSymbols phrase && condition?.isNone
  match names, relation? with
  | #[x], none => return .object x none
  | #[x], some type => if isTyped then return .object x (some type) else none
  | #[], some fact => do
    guard <| fact.isOfKind ``«term_∈_» && (fact[0].isIdent || (namesOfPair? fact[0]).isSome)
    return .member fact
  | _, _ => none

/-- What a phrase such as "an even integer n" introduces. `names` are the objects, if the phrase does
not name them. -/
def introduced (names : Array Ident) (phrase : Syntax) : TermElabM Described := do
  describe (mainPhrase phrase) (if names.isEmpty then none else some names)

/-- `introduced`, for a sentence such as "Let n be an integer" that has to say what the object is called. -/
def introducedByName (names : Array Ident) (phrase : Syntax) : TermElabM Described := do
  let d ← introduced names phrase
  if d.names.any (·.getId == unnamed) then
    if let some type := d.type? then discard <| Term.elabType type
    throwErrorAt phrase "say what this object is called, as in 'Let x be …'"
  return d

/-- Whether this is a statement of logic: `P`, "not P", "P and if Q, then P", `P → Q`. -/
private partial def isLogic (p : Syntax) : Bool :=
  if p.isOfKind dpTerm then isFormula p[0]
  else [dpNot, dpAnd, dpOr, dpIf, dpImplies, dpWhenever, dpUnless, dpIff, dpNeither, dpSame, dpProp, choiceKind].contains p.getKind &&
    p.getArgs.all fun part => isWords part || isLogic part
where
  isWords (s : Syntax) : Bool := s.isAtom || (s.isOfKind nullKind && s.getArgs.all isWords) || s.isMissing
  isFormula : Syntax → Bool
    | .atom _ sign => ["¬", "∧", "∨", "→", "↔", "(", ")"].contains sign.trimAscii.toString
    | .ident _ _ x _ => isOneLetter x.toString
    | stx => stx.getArgs.all isFormula

private partial def lettersIn (stx : Syntax) : Array Name := if stx.isIdent then #[stx.getId] else stx.getArgs.flatMap lettersIn

/-- The letters that a sentence uses as propositions: `P` in "not P", in "if P, then Q", and in "P or not P". In "f, g : A → B and h : B → C are
injective", the `f` is in a list with something that is no logic, so that alone does not say that it is one. -/
partial def claimedLetters (p : Syntax) (isListed := false) : Array Name :=
  if p.isOfKind choiceKind then
    -- One of the readings can be wrong about that.
    -- A reading with a word that nobody knows says nothing about that: "P and Q are true" is about no objects that are "true".
    let known := p.getArgs.filter fun r => (r.find? (·.isOfKind dcUnknown)).isNone
    let readings := (if known.isEmpty then p.getArgs else known).map (claimedLetters · isListed)
    (readings[0]?.getD #[]).filter fun x => readings.all (·.contains x)
  else if p.isOfKind dpNeither && !isLogic p then #[p[1], p[3]].flatMap (claimedLetters · true)
  else if p.isOfKind dpTerm then
    if p[0].isIdent then if isListed then #[] else #[p[0].getId] else if isLogic p then lettersIn p else #[]
  else if p.isOfKind dpAnd || p.isOfKind dpOr then
    let isListed := !(listItems p).all isLogic
    (listItems p).flatMap (claimedLetters · isListed)
  else
    let isListed := isListed && ([dpProp, choiceKind].contains p.getKind || p.getKind matches .num ..)
    p.getArgs.flatMap (claimedLetters · isListed)

/-- See `letterAsClaim`. -/
private partial def markLetters (claimed : Array Name) (p : Syntax) : Syntax :=
  let p := p.setArgs (p.getArgs.map (markLetters claimed))
  let isLone (item : Syntax) := item.isOfKind dpTerm && item[0].isIdent && isOneLetter item[0].getId.toString && !claimed.contains item[0].getId
  let mark (item : Syntax) := if isLone item then item.setArg 0 (mkNode ``letterAsClaim #[item[0], item[0]]) else item
  if p.isOfKind dpNeither then
    -- "Neither m nor n is even" says the same of both.
    let first := if isLone p[1] then
        match sameOf? p[1][0] p[3] with
        | some said => p[1].setArg 0 (mkNode ``letterAsClaim #[p[1][0], p[1][0], said])
        | none => mark p[1]
      else p[1]
    p.setArg 1 first |>.setArg 3 (mark p[3])
  else if p.isOfKind dpAnd || p.isOfKind dpOr then p.setArgs (p.getArgs.map mark) else p
where
  /-- What `claim` says about its subject, said about `x` -/
  sameOf? (x claim : Syntax) : Option Syntax :=
    if claim.isOfKind dpSays then if (listItems claim[0]).size == 1 then some (claim.setArg 0 (mkNullNode #[x])) else none
    else if claim.isOfKind dpTerm && claim[0].getNumArgs == 3 && claim[0][0].isIdent && isSign claim[0][1] then some (claim.setArg 0 (claim[0].setArg 0 x))
    else if claim.isOfKind dpProp then (sameOf? x claim[0]).map (claim.setArg 0)
    else none
  /-- A sign that says something about two objects, and not about two claims -/
  isSign : Syntax → Bool
    | .atom _ sign => ["=", "≠", "<", "≤", ">", "≥", "∈", "∉", "⊆", "⊊", "∣"].contains sign.trimAscii.toString
    | _ => false

/-- Translate a proposition in English to a Lean term. With `unsaid` (in proof steps), names
that are not known in "if P, then Q" stand for any object. -/
def distillPropToTerm (p : Syntax) (unsaid : NewLetters := .claimed) : TermElabM Term := do
  return asserted p (← distillFormulaToTerm p unsaid)
where distillFormulaToTerm (p : Syntax) (unsaid : NewLetters) : TermElabM Term := do
  let p := if p.isOfKind ``dpProposition then p[0] else p
  if !(isRanked p || isGrammarNode p) then return ← meaning p
  -- "Suppose P. Then P or 1 = 2.": other sentences of the statement can say that `P` is a proposition.
  return untyped p (← nameObjects (← propToTerm (markLetters (claimedLetters p ++ (← getAround).propositions) p) unsaid))

/-- A proposition in English inside of a formula: "n is even and n > 0" in `{n ∈ ℤ | n is even and n > 0}` -/
syntax (name := englishTerm) "distill_english% " inBracesParser : term

@[term_elab englishTerm] def elabEnglishTerm : Term.TermElab := fun stx type? => do
  Term.elabTerm (← distillPropToTerm stx[1] (unsaid := .fixed)) (type? <|> some (mkSort .zero))

/-- "If x ∈ A, then x ∈ A ∪ B" is about objects of any type. In a statement, that is a type of any universe. In a step, Lean has only the universes that
the statement has, and where that has none, the only ones left are `Type`, `Type 1`, …, so the claim is about the first. -/
private def settleUniverses (claim : Expr) : TermElabM Unit := do
  unless (← Term.getLevelNames).isEmpty do return
  -- What was there before the claim is not for it to settle.
  let mut known : CollectLevelMVars.State := {}
  for d in ← getLCtx do known := collectLevelMVars known (← instantiateMVars d.type)
  for u in (collectLevelMVars {} (← instantiateMVars claim)).result do
    unless known.result.contains u do assignLevelMVar u .zero

/-- Elaborate a proposition in the current tactic context. -/
def elabDistillProp (stx : Syntax) : TacticM Expr := withMainContext do
  -- A mistake in the sentence is all there is to say. What follows from it would only confuse.
  let term ← distillPropToTerm stx
  let prop ← try Term.withoutErrToSorry <| Tactic.elabTermEnsuringType term (mkSort Level.zero) catch e =>
    let some (place, message) ← mismatch? stx | throw e
    throwErrorAt place message
  settleUniverses prop
  instantiateMVars prop

private def readings? (p : Syntax) : Option Syntax :=
  let p := if p.isOfKind ``dpProposition then p[0] else p
  if isRanked p then some p else if p.isOfKind dpProp && isRanked p[0] then some p[0] else none

/-- A proposition that can be read in several ways. -/
def hasReadings (p : Syntax) : Bool := (readings? p).isSome

/-- One reading of a proposition: the likeliest one that Lean accepts here. -/
def chooseReading (p : Syntax) : TermElabM Syntax := do
  let some readings := readings? p | return p
  for r in readings.getArgs do
    -- Nobody looks at this trial for what the sentence says: it does not know what is around the claim.
    if let .ok _ ← attempt (withEnableInfoTree false do Term.elabType (← propToTerm r[0] .claimed)) then return r[0]
  return p

/-- The names in a proposition that nothing in context has, in the order in which they occur. -/
def unknownNames (p : Syntax) : TermElabM (Array Name) := do unknownIn (← distillPropToTerm p (unsaid := .fixed))
where unknownIn (body : Term) : TermElabM (Array Name) :=
  withoutModifyingState do
    try
      withOptions (fun o => relaxedAutoImplicit.set (autoImplicit.set o true) true) <|
        Term.withoutErrToSorry <| Term.withAutoBoundImplicit do
          -- What fails for another reason than a name is reported where the proposition is used.
          try discard <| Term.withSynthesize (Term.elabType body)
          catch e => if (isAutoBoundImplicitLocalException? e).isSome then throw e
          let xs := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
          xs.mapM fun x => return (← x.fvarId!.getDecl).userName
    catch _ => return #[]

/-- A claim with all that it supposes, and nothing that it says about that: "for every x > 0, True". A claim with parts supposes something else for each
of them: "P or Q" says `Q` of what is not `P`, and "P if and only if Q" is two of them. -/
partial def withoutClaims (p : Syntax) : Array Syntax :=
  let supposing (given : Array Syntax) (claim : Syntax) := (withoutClaims claim).map (given.foldr mkIfThen ·)
  let about (objects : Array Syntax) (claim : Syntax) := (withoutClaims claim).map (mkForEvery objects ·)
  match Claim.of (mainReading p) with
  | .forEvery objects claim => about objects claim
  | .implies condition claim => supposing #[condition] claim
  | .unless claim exception => (withoutClaims claim).map (mkIfThen (mkNode dpNot #[mkNullNode, exception]) ·)
  | .same claim _ => withoutClaims claim
  -- "2 * n ≠ 3 or n = k for some integer k": the part before "or" is about any `k`.
  | .thereIs .some objects (some claim) => about objects claim
  | .and items => #[mkNothing] ++ items.flatMap withoutClaims
  -- "For every n > 1, n is even or n is odd" can also be false because of both.
  | .or items => #[mkNothing] ++ (Array.range items.size).flatMap fun i => supposing (items.eraseIdxIfInBounds i) items[i]!
  | .iff left right => supposing #[left] right ++ supposing #[right] left
  -- "Every x > 0 is positive", and "no x > 0 is negative"
  | .says (some .some) .. => #[mkNothing]
  | .says _ object _ => #[mkForEvery #[object] mkNothing]
  -- "There is no x > 0 such that x ≠ 1" claims that of each.
  | .thereIs .none objects _ => #[mkForEvery (objects.map withoutCondition) mkNothing]
  | .not claim => match Claim.of (mainReading claim) with
    | .thereIs _ objects _ => #[mkForEvery (objects.map withoutCondition) mkNothing]
    | _ => #[mkNothing]
  | _ => #[mkNothing]

/-- "There is an integer k with x = k" as "there is a k of some kind with x = k", and the names that this is done to. What is a number of this kind
then, too, has only been said to be an integer by the claim. -/
partial def withoutKinds (env : Environment) (p : Syntax) : Array Name × Syntax :=
  let isNumber (noun : Syntax) := noun.isOfKind dcNoun && (conceptsOf env noun).any fun c => c.sense == .type && !c.value.isLambda
  if p.isOfKind dnpDescribed && p[1].getArgs.any isNumber && p[3].getNumArgs == 0 && p[2].getNumArgs > 0 then
    let someKind := mkNullNode #[mkAtom ":", mkCIdent ``SomeNumber]
    ((namesOf p).map (·.eraseMacroScopes), (p.setArg 1 mkNullNode).setArg 3 someKind)
  else match p with
    | .node info kind args =>
      let parts := args.map (withoutKinds env)
      (parts.flatMap (·.1), .node info kind (parts.map (·.2)))
    | _ => (#[], p)

/-- `x` in "x ∈ A": it is one of the things in `A`. -/
partial def namesOfMembers (stx : Syntax) : Array Name :=
  if stx.isOfKind ``«term_∈_» && stx[0].isIdent then #[stx[0].getId] else stx.getArgs.flatMap namesOfMembers

/-- The names of which a claim says what kind of object they are, and nothing before it does: `n` in "if 2 * n = 3, then n is an even integer". -/
partial def kindsClaimed (env : Environment) (p : Syntax) : Array Syntax :=
  let p := mainReading p
  let without (names : Array Name) (found : Array Syntax) := found.filter fun x => !names.contains x.getId
  -- That something is a subset is a fact like others. That it is an integer decides what all the rest is about.
  let isType (noun : Syntax) := noun.isOfKind dcNoun && (conceptsOf env noun).any fun c => c.sense == .type && !c.value.isLambda
  if let some (names, phrase) := saysWhatKind? p then if (ObjectPhrase.of phrase).noun?.any isType || (ObjectPhrase.of phrase).relation?.isSome then names.map (·.raw) else #[]
  else match Claim.of p with
    | .formula formula => (memberOf? formula).toArray
    | claim => claim.parts.flatMap fun part =>
      -- What a condition says is not claimed, but "P or Q", "not P" and "P if and only if Q" are not clear about it.
      let isCondition := claim matches .implies .. && !part.isClaimed
      if isCondition then #[] else
        without (if claim matches .implies .. then part.given.flatMap kindsSaid else ownNames part.objects) (kindsClaimed env part.claim)
where
  memberOf? (formula : Syntax) : Option Syntax :=
    if formula.isOfKind ``«term_∈_» && formula[0].isIdent && [`ℕ, `ℤ, `ℚ, `ℝ, `ℂ].contains formula[2].getId then some formula[0] else none
  kindsSaid (p : Syntax) : Array Name := Id.run do
    let mut names := #[]
    for part in p.topDown do
      if let some (said, _) := saysWhatKind? part then names := names ++ said.map (·.getId)
    return names ++ namesOfMembers p
  /-- "For all n" does not say what `n` is. -/
  ownNames (objects : Array Syntax) : Array Name := (objects.filter fun d => (ObjectPhrase.of d).saysKind).flatMap namesOf

/-- The names that "for every" or "there exists" introduces. -/
def namesIntroduced (p : Syntax) : TermElabM (Array Ident) := do
  let p := mainReading p
  let ds := match Claim.of p with
    | .forEvery objects _ | .thereIs _ objects _ => objects
    | _ => #[]
  ds.flatMapM fun d => return (← describe d).names

/-- The proposition that one of these facts holds. -/
def anyOf (facts : Array Syntax) : Syntax :=
  let facts := facts.map fun fact =>
    if isRanked fact || isGrammarNode fact then fact else mkNode dpTerm #[fact, mkNullNode]
  mkNode dpProp #[mkNode dpOr (facts.foldl (init := #[]) fun items fact =>
    if items.isEmpty then #[fact] else items ++ #[mkNullNode, fact])]

/-- The facts that are listed: "P, Q, and R" are three. -/
partial def extractFactList (stx : Syntax) : Array Syntax :=
  let s := if isRanked stx then stx else unwrapChoice stx
  if s.isOfKind ``dflFacts || s.isOfKind ``dflAssumptions then
    extractFactList s[0] ++ s[1].getArgs.flatMap fun more => extractFactList more[1]
  else if s.isOfKind ``dpProposition then extractFactList s[0]
  else if s.isOfKind dpProp then
    if s[0].isOfKind choiceKind then
      -- All readings are lists of the same length, or this is one fact.
      let lists := s[0].getArgs.map fun r => (r.getKind, extractFactList r[0])
      let size := lists[0]!.2.size
      if size == 1 || lists.any (·.2.size != size) then #[s]
      else (Array.range size).map fun i =>
        let readings := lists.map fun (rank, facts) => mkNode rank #[facts[i]!]
        if readings.all (·[0] == readings[0]![0]) then readings[0]![0] else mkNode choiceKind readings
    else extractFactList s[0]
  else if s.isOfKind dpSame then extractFactList s[1]
  else if s.isOfKind dpAnd then (listItems s).flatMap extractFactList
  else if s.isOfKind dpTerm then #[s[0]]
  else #[s]

/-- Whether what `facts` says with an object like "a set X" can as well be said after introducing `X`. It can if all that it says there is what kind of
object something is. "A is not a subset of a set X" is something else. -/
def areAboutKinds (facts : Syntax) : Bool :=
  (extractFactList (mainReading facts)).all fun fact => (saysWhatKind? (mainReading fact)).isSome || (introducedInSlots fact).1.isEmpty

/-- `extractFactList` for sentences that could be read as lists of different facts. The names that
the facts are about are in context. -/
def chooseFacts (facts : Array Syntax) : TermElabM (Array Syntax) :=
  facts.flatMapM fun fact => do
    let reading ← chooseReading fact
    return if reading == fact then #[fact] else extractFactList reading

/-- "P for some even integer n" as its noun phrase and what is said of it. -/
def saidOfSome? (p : Syntax) : Option (Syntax × Array Syntax) := do
  let .thereIs .some #[object] (some claim) := Claim.of (mainReading p) | none
  return (object, extractFactList claim)

/-- "P and Q for some x and y" as its facts and the names of its objects, if nothing else is said of
the objects. -/
def factsAboutSome? (p : Syntax) : Option (Array Syntax × Array Name) := do
  let .thereIs .some described (some claim) := Claim.of (mainReading p) | none
  let objects ← described[0]?
  guard <| isOnlyNames objects
  return (extractFactList claim, (ObjectPhrase.of objects).names.map (·.getId.eraseMacroScopes))

/-- The words for a kind of object in `p` that leave open what it is made of, such as "set" and "relation", each of them once, and whether it is a set -/
def openNouns (env : Environment) (p : Syntax) : Array (Syntax × Bool) := Id.run do
  let mut found := #[]
  for s in p.topDown (firstChoiceOnly := true) do
    unless s.isOfKind dcNoun && (conceptsOf env s).any fun c => c.sense == .type && c.isOpen do continue
    unless found.any fun (other, _) => other.getPos? == s.getPos? do found := found.push (s, isSetNoun env s)
  return found

/-- Whether a sentence is about sets without saying what they are sets of: "for every set A, …", or `inside` of it, as in "if for all sets A, …". Then it
is not known yet, since what comes after "there is a set A" can say it: "such that n ∈ A". -/
def isAboutEveryOpenType (env : Environment) (p : Syntax) (inside : Bool := false) : Bool :=
  let isOpen (s : Syntax) := s.isOfKind dcNoun && (conceptsOf env s).any fun c => c.sense == .type && c.isOpen
  -- "If A is a subset of a set X, then …" is about every set, too.
  let introduced (s : Syntax) : Array Syntax := match Claim.of s with
    -- "For every set B ⊆ A" is about sets of the same things as `A`, unless nothing says that of what is there, as in "B ⊆ ∅": that is `inside`.
    | .forEvery objects _ => objects.filter fun d => inside || !(ObjectPhrase.of d).relation?.any (·.isOfKind ``«term_⊆_»)
    | .says none object _ | .says (some .none) object _ => #[object]
    | .thereIs _ objects _ => if inside then objects else #[]
    | .implies condition _ =>
      let conditions := if condition.isOfKind dpAnd then listItems condition else #[condition]
      if conditions.any (saysWhatKind? · |>.isSome) then conditions else #[]
    | _ => #[]
  let isAbout (s : Syntax) := (introduced s).any fun s => (s.find? isOpen).isSome
  if inside then ((mainReading p).find? isAbout).isSome else isAbout (mainReading p)

end Distill.English
