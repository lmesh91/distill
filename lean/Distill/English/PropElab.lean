import Lean
import Distill.Core.Registry
import Distill.Core.Moves
import Distill.English.Syntax

/-!
# What a proposition in English means in Lean

`Distill.English.Grammar` reads a proposition as nodes that follow the grammar of English. Here each
of them becomes a Lean term. Statements (`Statement.lean`) and proof steps (`Tactics.lean`) both use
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
/-- `[concept]`: the type that a noun names. -/
syntax (name := conceptType) "distill_conceptType% " term : term
/-- The readings of a sentence, each with its rank as in `Grammar.readWith`. -/
syntax (name := rankedTerm) "distill_rankedTerm% " term : term
/-- `[P]`: `P` for all names in it that are not known. -/
syntax (name := generalTerm) "distill_generalTerm% " term : term

/-- The concepts whose words are in this node. -/
def conceptsOf (env : Environment) (node : Syntax) : Array Concept := Id.run do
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

/-- The words of a node, as they are written. -/
def wordsOf (node : Syntax) : String :=
  " ".intercalate (node.getArgs.toList.filterMap fun | .atom _ w => some w | _ => none)

private def slotsOf (node : Syntax) : Array Syntax := node.getArgs.filter (·.isOfKind dcSlot)

/-- What fills a slot: a term, or a noun that names a type. -/
private def elabFiller (stx : Syntax) (type : Expr) : TermElabM Expr :=
  if stx.isOfKind dcNoun then Term.elabTermEnsuringType (mkNode ``conceptType #[stx]) type
  else Term.elabTermEnsuringType stx type

/-- The type variable that a set is a set of, when nobody says it: the first one in context. -/
private def ambientType? (type : Expr) : MetaM (Option Expr) := do
  if !type.isSort || type.isProp then return none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← whnf (← instantiateMVars d.type)
    if t.isSort && !t.isProp then if ← isDefEq type t then return some d.toExpr
  return none

/-- One concept, applied to subjects and to one filler for each slot. -/
private def applyConcept (c : Concept) (subjects fillers : Array Syntax) : TermElabM Expr := do
  let levels ← c.levelParams.mapM fun _ => mkFreshLevelMVar
  let value := c.value.instantiateLevelParams c.levelParams levels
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
    if info.isInstImplicit then
      Term.registerSyntheticMVarWithCurrRef a.mvarId! (.typeClass none)
    else if c.sense == .type then
      if let some x ← ambientType? (← instantiateMVars (← inferType a)) then a.mvarId!.assign x
  instantiateMVars (mkAppN value args).headBeta

/-- The parts of a list: `x, y` in `[x, "and", y]`. -/
private def listItems (stx : Syntax) : Array Syntax := Id.run do
  let mut items := #[]
  for a in stx.getArgs, i in [0:stx.getNumArgs] do if i % 2 == 0 then items := items.push a
  return items

/-- Every way to choose one filler from each slot, for "divisible by 2 and 3". -/
private def eachFiller (slots : List (Array Syntax)) : Array (Array Syntax) :=
  match slots with
  | [] => #[#[]]
  | s :: rest => s.flatMap fun x => (eachFiller rest).map (#[x] ++ ·)

private def mkConjunction (ps : Array Expr) : Expr :=
  match ps.back? with
  | none => mkConst ``True
  | some p => ps.pop.foldr mkAnd p

/-- Run `x` so that it either succeeds with everything known, or changes nothing. -/
private def attempt (x : TermElabM Expr) : TermElabM (Except Exception (Expr × Term.SavedState)) := do
  let saved ← saveState
  try
    let e ← Term.withoutErrToSorry <| Term.withSynthesize x
    let e ← instantiateMVars e
    let after ← Term.saveState
    saved.restore
    return .ok (e, after)
  catch e =>
    saved.restore
    return .error e

/-- The one reading in `xs` that Lean accepts. `none` if there is none. -/
private def onlyOne? (xs : Array (TermElabM Expr)) (tooMany : Array Expr → TermElabM Unit) :
    TermElabM (Option Expr × Array Exception) := do
  let mut good : Array (Expr × Term.SavedState) := #[]
  let mut errors := #[]
  for x in xs do
    match ← attempt x with
    | .error e => errors := errors.push e
    | .ok (e, s) => unless good.any (·.1 == e) do good := good.push (e, s)
  let some (e, s) := good[0]? | return (none, errors)
  if good.size > 1 then tooMany (good.map (·.1))
  s.restore
  return (some e, errors)

/-- Show the definition of a word when the reader points at it. -/
private def addConceptInfo (node : Syntax) (c : Concept) : TermElabM Unit := do
  for part in node.getArgs do
    if part.isAtom then
      pushInfoLeaf (.ofCustomInfo { stx := part, value := Dynamic.mk ({ id := c.id } : ConceptUse) })
      if let some decl := c.decl? then
        try Term.addTermInfo' part (← mkConstWithFreshMVarLevels decl) catch _ => pure ()

private def elabConcept (node : Syntax) (subjects : Array Syntax) : TermElabM Expr := withRef node do
  let env ← getEnv
  let concepts := conceptsOf env node
  let slots := (slotsOf node).map listItems
  let apply (c : Concept) : TermElabM Expr := do
    let forms := eachFiller slots.toList
    let subjectGroups ←
      if c.subjects.size == subjects.size || c.subjects.isEmpty then pure #[subjects]
      else if c.subjects.size == 1 then pure (subjects.map (#[·]))
      else throwError "'{c.words}' is about {c.subjects.size} objects"
    let ps ← subjectGroups.flatMapM fun s => forms.mapM (applyConcept c s)
    addConceptInfo node c
    if ps.size == 1 then return ps[0]! else return mkConjunction ps
  -- As a type, a word only has the meanings that are types.
  let concepts := if node.isOfKind dcNoun && subjects.isEmpty then concepts.filter (·.sense == .type) else
    concepts.filter (·.sense != .type)
  if concepts.isEmpty then throwError "'{wordsOf node}' is not a word that is known here"
  if h : concepts.size = 1 then return ← apply concepts[0]
  -- The types decide between the meanings, so wait until they are known.
  for s in subjects do
    let known ← attempt (Term.elabTerm s none)
    if let .ok (e, _) := known then if (← instantiateMVars (← inferType e)).getAppFn.isMVar then Term.tryPostpone
  let here := concepts.filter (·.isLocal env)
  for group in [here, concepts] do
    let (found?, errors) ← onlyOne? (group.map apply) fun es => do
      let meanings := es.map fun e => match e.getAppFn with
        | .const c _ => m!"{.ofConstName c (fullNames := true)}"
        | _ => m!"{e}"
      throwError "'{wordsOf node}' can mean {MessageData.joinSep meanings.toList " or "}. \
        Write that name to say which one"
    if let some e := found? then return e
    if group.size == concepts.size then if let some e := errors[0]? then throw e
  throwError "'{wordsOf node}' has no meaning that fits here"

@[term_elab Distill.English.conceptTerm] def elabConceptTerm : Term.TermElab := fun stx _ =>
  elabConcept stx[1] stx[2].getArgs

@[term_elab Distill.English.conceptType] def elabConceptType : Term.TermElab := fun stx _ => do
  if stx[0].isOfKind dcUnknown then throwErrorAt stx[0] "{unknownNoun (← getEnv) stx[0]}"
  elabConcept stx[0] #[]
where
  unknownNoun (env : Environment) (node : Syntax) : String :=
    let words := wordsOf node
    let similar := similarWords env [.noun, .adjective] ((words.splitOn " ").headD words)
    let hint := if similar.isEmpty then "" else s!". Similar words are {", ".intercalate similar.toList}"
    s!"'{words}' is not a kind of object that is known here{hint}"

@[term_elab Distill.English.rankedTerm] def elabRanked : Term.TermElab := fun stx type? => do
  let readings := stx.getArgs.map fun r => ((r.getKind.getString!, r[0]) : String × Syntax)
  let rankOf (r : SyntaxNodeKind) : Nat := match r with | .num _ n => n | _ => 0
  let ranks := stx.getArgs.map fun r => rankOf r.getKind
  let _ := readings
  let mut first? : Option Exception := none
  for rank in ranks.toList.eraseDups do
    let group := stx.getArgs.filter fun r => rankOf r.getKind == rank
    let (found?, errors) ← onlyOne? (group.map fun r => Term.elabTermEnsuringType r[0] type?) fun es =>
      throwErrorAt stx "This can mean {MessageData.joinSep (es.map toMessageData).toList " or "}. \
        Say which one is meant"
    if let some e := found? then return e
    first? := first? <|> errors[0]?
  throw (first?.getD (.error stx "This sentence has no meaning in Lean"))

/-- Elaborate `P`, and bind the names in it that are not known. Only what looks like a variable is one:
a longer word is a mistake, and Lean says so. -/
private partial def elabGeneral (body : Syntax) : TermElabM Expr := do
  withOptions (fun o => relaxedAutoImplicit.set (autoImplicit.set o true) false) <|
    Term.withoutErrToSorry <| Term.withAutoBoundImplicit do
      let e ← Term.withSynthesize (Term.elabType body)
      let xs := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
      let e ← mkForallFVars xs (← instantiateMVars e) (usedOnly := true)
      return e.updateForallBinderInfos (xs.toList.map fun _ => some .default)

@[term_elab Distill.English.generalTerm] def elabGeneralTerm : Term.TermElab := fun stx _ =>
  -- Only a name that is unknown makes this fail in another way than `P` itself.
  elabGeneral stx[0]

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
  /-- Some words are a type that leaves open what it is made of, such as "set". -/
  isOpenType : Bool
  deriving Inhabited

private def term (stx : Syntax) : Term := ⟨stx⟩

/-- An object that a sentence talks about without naming it: "every element of A is in B". -/
private def unnamed : Name := `Distill.unnamed
private def otherUnnamed : Name := `Distill.otherUnnamed

def says (concept : Syntax) (subjects : Array Term) : Term :=
  term (mkNode ``conceptTerm #[mkNullNode, concept, mkNullNode (subjects.map (·.raw))])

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
      return (current.raw.find? (·.getId == x)).isNone && !(← getLCtx).usesUserName x
    let letter := (← [`x, `y, `z, `w, `u, `v].findM? isFree).getD (← mkFreshUserName `x)
    stx := ⟨← current.raw.replaceM fun s => return if s.getId == name then some (mkIdentFrom s letter) else none⟩
  return stx

/-- In "there exists x such that P and there exists y such that Q", `Q` says nothing about `x`, so it
is a second claim. Returns the first noun phrase without it, and the second claim. -/
private def endOfScope? (described : Syntax) : Option (Syntax × Syntax) := do
  let condition := described[5][1]
  guard (condition.isOfKind dpAnd)
  let items := listItems condition
  let names := (described.setArg 5 .missing).getArgs.flatMap identsIn
  let i ← (List.range items.size).find? fun i =>
    i > 0 && items[i]!.isOfKind dpExists && !(items.extract i items.size).any fun p =>
      (identsIn p).any names.contains
  let part (from_ to : Nat) : Syntax :=
    if to - from_ == 1 then items[from_]!
    else condition.setArgs (condition.getArgs.extract (2 * from_) (2 * to - 1))
  return (described.setArg 5 (described[5].setArg 1 (part 0 i)), part i items.size)
where
  identsIn (s : Syntax) : Array Name := Id.run do
    let mut names := #[]
    for part in s.topDown do if part.isIdent then names := names.push part.getId
    return names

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

mutual

/-- Take a noun phrase apart. `subjects?` are the objects it is said of, if they have names already. -/
partial def describe (stx : Syntax) (names? : Option (Array Ident) := none) : TermElabM Described := do
  let env ← getEnv
  let noun? := stx[1].getArgs[0]?
  let named := (noun?.elim #[] (·.getArgs.filter (·.isOfKind dcNames))).flatMap listItems
  -- The words of the noun without the names inside it.
  let noun? := noun?.map fun n => n.setArgs (n.getArgs.filter (!·.isOfKind dcNames))
  let relation? := stx[3].getArgs.back?
  let isTyped := stx[3].getNumArgs == 2
  let relationName? := if isTyped then none else relation?.bind (·.find? (·.isIdent))
  let names := named ++ listItems stx[2] ++ relationName?.toArray
  let names : Array Ident := names?.getD (names.map (⟨·⟩))
  let names := if names.isEmpty then #[mkIdent unnamed] else names
  let adjectives := (stx[0].getArgs ++ stx[4].getArgs).filter fun a =>
    a.isOfKind dcAdjective || a.isOfKind dcUnknown
  let mut conditions := #[]
  let mut type? := if isTyped then relation?.map term else none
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
        | .error e => pure (isAutoBoundImplicitLocalException? e).isSome
    if isType then
      type? := some (term (mkNode ``conceptType #[noun]))
      isOpenType := concepts.any (·.isOpen)
    else if concepts.any (·.sense == .ofType) then structure? := some noun
    else conditions := names.map (says noun #[·])
  for a in adjectives do
    -- "x in A" is `x ∈ A`.
    if wordsOf a == "in" then if let #[x] := names then
      let member ← `($x:ident ∈ $(term (a.getArgs.find? (·.isOfKind dcSlot)).get![0]))
      if let some t ← typeOfMember? member then type? := type? <|> some t; continue
    if (conceptsOf env a).any (·.subjects.size == names.size && names.size > 1) then
      conditions := conditions.push (says a names)
    else conditions := conditions ++ names.map (says a #[·])
  if let some r := relation? then if !isTyped then
    if let some t ← typeOfMember? r then type? := type? <|> some t else conditions := conditions.push (term r)
  if stx[5].getNumArgs > 0 then
    conditions := conditions.push (← propToTerm stx[5][1] false)
  return { names, type?, structure?, conditions, isOpenType }

/-- The meaning of a node of the grammar. With `general`, names that are not known in "if P, then Q"
stand for any object. -/
partial def propToTerm (p : Syntax) (general : Bool) : TermElabM Term := withRef p do
  let args := p.getArgs
  let sub (i : Nat) (general := general) : TermElabM Term := propToTerm p[i] general
  let implication (a b : Nat) : TermElabM Term := do
    let t ← `($(← sub a false) → $(← sub b false))
    return if general then term (mkNode ``generalTerm #[t]) else t
  match p.getKind with
  | `null => propToTerm p[0] general
  | ``dpProp => propToTerm p[0] general
  | `choice =>
    return term (mkNode ``rankedTerm (← args.mapM fun r => return r.setArg 0 (← propToTerm r[0] general)))
  | ``dpTerm => return term p[0]
  | ``dpSame => propToTerm p[1] general
  | ``dpAnd | ``dpOr =>
    let items ← (listItems p).mapM (propToTerm · general)
    let join (a b : Term) := if p.getKind == ``dpAnd then `($a ∧ $b) else `($a ∨ $b)
    items.pop.foldrM (init := items.back!) join
  | ``dpIf => implication 1 3
  | ``dpImplies => implication 0 2
  | ``dpWhenever => implication 2 0
  | ``dpIff => `($(← sub 0) ↔ $(← sub 2))
  | ``dpNot => `(¬ $(← sub 1 false))
  | ``dpNeither => `(¬ $(← sub 1 false) ∧ ¬ $(← sub 3 false))
  | ``dpForEvery =>
    let body ← sub 2
    ((p[1].getArgs.filter (·.isOfKind dnpDescribed))).foldrM (init := body) fun d body => do
      forEvery (← describe d) body
  | ``dpExists =>
    if let some (first, rest) := endOfScope? p[1] then
      return ← `($(← propToTerm (p.setArg 1 first) general) ∧ $(← propToTerm rest general))
    let words := p[0].getArgs.toList.map (·.getAtomVal)
    let d ← describe p[1]
    if words.getLast? == some "no" || words.contains "not" then `(¬ $(← thereIs d))
    else if words.contains "unique" || words.contains "one" && !words.contains "least" then thereIsOne d
    else thereIs d
  | ``dpFor =>
    let ds ← (p[2].getArgs.filter (·.isOfKind dnpDescribed)).mapM (describe ·)
    let body ← sub 0
    if p[1].getArgs.back?.any (·.getAtomVal == "some") then
      ds.foldrM (init := body) fun d body => thereIs { d with conditions := d.conditions.push body }
    else ds.foldrM (init := body) forEvery
  | ``dpSays => said p[1] (← (listItems p[0]).mapM subject)
  | ``dpSaysOf =>
    let d ← describe p[1]
    let body ← said p[2] (d.names.map (⟨·.raw⟩))
    match p[0][0].getAtomVal.decapitalize with
    | "no" => `(¬ $(← thereIs { d with conditions := d.conditions.push body }))
    | "some" => thereIs { d with conditions := d.conditions.push body }
    | _ => forEvery d body
  | kind => throwErrorAt p "this is not a proposition ({kind})"

/-- "the integer n" is `n`, and Lean checks that it is an integer. -/
partial def subject (stx : Syntax) : TermElabM Term := do
  if !stx.isOfKind dsThe then return term stx
  let x := term stx[2]
  if (conceptsOf (← getEnv) stx[1]).any (·.sense == .type) then `(($x : $(term (mkNode ``conceptType #[stx[1]]))))
  else return x

/-- What a predicate says of some objects. -/
partial def said (predicate : Syntax) (subjects : Array Term) : TermElabM Term := do
  let isNegated := predicate[0].getArgs.any fun | .atom _ "not" => true | _ => false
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
    | ``dvSatisfies => propToTerm predicate[1] false
    | ``dvAdjectives =>
      let adjectives := listItems predicate[1]
      let isOr := predicate[1].getArgs.any fun s => s.getArgs.any fun | .atom _ "or" => true | _ => false
      let ps := adjectives.map (says · subjects)
      if isOr then ps.pop.foldrM (init := ps.back!) fun a b => `($a ∨ $b) else liftMacroM (conjunction ps)
    | _ =>
      let ps ← subjects.flatMapM fun s => do
        -- "n is an even integer" is about the object that `n` stands for.
        let x := mkIdentFrom s.raw (← mkFreshUserName `x)
        let d ← describe predicate[1] (some #[x])
        if let some noun := d.structure? then
          throwErrorAt noun "'{wordsOf noun}' is a structure on a type, so it cannot be claimed. \
            Introduce the type with it"
        if d.conditions.isEmpty then
          throwErrorAt predicate "this only says what type of object it is, which Lean knows already"
        let object ← match d.type? with
          | some type => `(($s : $type))
          | none => pure s
        d.conditions.mapM fun c => return ⟨← c.raw.replaceM fun part =>
          return if part.isIdent && part.getId == x.getId then some object.raw else none⟩
      liftMacroM (conjunction ps)
  if isNegated then `(¬ $body) else return body

partial def forEvery (d : Described) (body : Term) : TermElabM Term := do
  let body ← d.conditions.foldrM (init := body) fun c body => `($c → $body)
  let type ← d.type?.getDM `(_)
  d.names.foldrM (init := body) fun x body =>
    match d.structure? with
    | some c =>
      let inst := says c #[⟨x.raw⟩]
      `(∀ ($x : Type _) [$inst], $body)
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

/-! ## Uses in statements and proofs -/

/-- The likeliest reading of a noun phrase. Readings differ in where a formula ends. -/
def mainPhrase (phrase : Syntax) : Syntax :=
  let phrase := if phrase.isOfKind `Distill.English.dnpDescription then phrase[0] else phrase
  if phrase.isOfKind choiceKind then phrase[0][0] else phrase

/-- The objects of a phrase that only names one, as in `Let x.`, `Let x : T.` and `Let x ∈ A.` -/
def plainIntro? (phrase : Syntax) : Option (Intro Syntax) := do
  let phrase := mainPhrase phrase
  guard <| phrase[0].getNumArgs == 0 && phrase[1].getNumArgs == 0 && phrase[4].getNumArgs == 0 &&
    phrase[5].getNumArgs == 0
  match phrase[2].getArgs, phrase[3].getArgs with
  | #[x], #[] => return .object x none
  | #[x], #[_, type] => return .object x (some type)
  | #[], #[fact] => do
    guard <| fact.isOfKind ``«term_∈_» && fact[0].isIdent
    return .member fact
  | _, _ => none

/-- What a phrase such as "an even integer n" introduces. `names` are the objects, if the phrase does
not name them. -/
def introduced (names : Array Ident) (phrase : Syntax) : TermElabM Described := do
  describe (mainPhrase phrase) (if names.isEmpty then none else some names)

/-- The likeliest reading of a proposition, for what does not depend on types. -/
def mainReading (p : Syntax) : Syntax :=
  let p := unwrapChoice p
  let p := if p.isOfKind ``dpProposition then p[0] else p
  let p := if p.isOfKind dpProp then p[0] else p
  if p.isOfKind choiceKind then p[0][0] else p

/-- Several readings of a sentence, as `Grammar.readWith` makes them. -/
private def isRanked (p : Syntax) : Bool := p.isOfKind choiceKind && p[0].getKind matches .num _ _

/-- A node of the grammar, and not a term that was made from one. -/
def isGrammarNode (p : Syntax) : Bool :=
  [dpProp, dpTerm, dpAnd, dpOr, dpImplies, dpWhenever, dpIff, dpIf, dpForEvery, dpExists, dpNot,
    dpNeither, dpSame, dpSays, dpSaysOf, dpFor].any p.isOfKind

/-- Translate a proposition in English to a Lean term. With `autoGeneralize` (in proof steps), names
that are not known in "if P, then Q" stand for any object. -/
def distillPropToTerm (p : Syntax) (autoGeneralize : Bool := true) : TermElabM Term := do
  if p.isOfKind ``dpProposition then nameObjects (← propToTerm p[0] autoGeneralize)
  else if isRanked p || isGrammarNode p then nameObjects (← propToTerm p autoGeneralize)
  else return ⟨p⟩

/-- Elaborate a proposition in the current tactic context. -/
def elabDistillProp (stx : Syntax) : TacticM Expr := withMainContext do
  let prop ← Tactic.elabTermEnsuringType (← distillPropToTerm stx) (mkSort Level.zero)
  instantiateMVars prop

private def readings? (p : Syntax) : Option Syntax :=
  if isRanked p then some p else if p.isOfKind dpProp && isRanked p[0] then some p[0] else none

/-- A proposition that can be read in several ways. -/
def hasReadings (p : Syntax) : Bool := (readings? p).isSome

/-- One reading of a proposition: the likeliest one that Lean accepts here. -/
def chooseReading (p : Syntax) : TermElabM Syntax := do
  let some readings := readings? p | return p
  for r in readings.getArgs do
    if let .ok _ ← attempt (do Term.elabType (← propToTerm r[0] true)) then return r[0]
  return p

/-- The names in a proposition that nothing in context has, in the order in which they occur. -/
partial def unknownNames (p : Syntax) : TermElabM (Array Name) := do
  let body ← distillPropToTerm p (autoGeneralize := false)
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

/-- The names that "for every" or "there exists" introduces. -/
def namesIntroduced (p : Syntax) : TermElabM (Array Ident) := do
  let p := mainReading p
  let ds := if p.isOfKind dpForEvery then p[1].getArgs.filter (·.isOfKind dnpDescribed)
    else if p.isOfKind dpExists then #[p[1]] else #[]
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
  if s.isOfKind ``dflFacts then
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

/-- `extractFactList` for sentences that could be read as lists of different facts. The names that
the facts are about are in context. -/
def chooseFacts (facts : Array Syntax) : TermElabM (Array Syntax) :=
  facts.flatMapM fun fact => do
    let reading ← chooseReading fact
    return if reading == fact then #[fact] else extractFactList reading

/-- "P and Q for some x and y" as its facts and the names of its objects, if nothing else is said of
the objects. -/
def factsAboutSome? (p : Syntax) : Option (Array Syntax × Array Name) := do
  let p := mainReading p
  guard <| p.isOfKind dpFor && p[1].getArgs.back?.any (·.getAtomVal == "some")
  let objects := p[2][0]
  guard <| (List.range 6).all fun i => i == 2 || objects[i].getNumArgs == 0
  return (extractFactList p[0], (listItems objects[2]).map (·.getId.eraseMacroScopes))

end Distill.English
