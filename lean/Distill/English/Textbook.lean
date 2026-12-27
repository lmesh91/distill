import Distill.Core.Determined
import Distill.English.Definitions
import Distill.English.TextbookGrammar

/-!
# Definitions as a textbook has them

"A field is a set K with binary operations + and * and distinct elements 0 and 1 such that for all a, b, c ∈ K:" is a class in Lean
that extends `Add K`, `Mul K`, `Zero K` and `One K`, and each law below it is a field that begins with `∀ a b c : K`. A reader needs
none of that, and an author is not asked for it:

- A symbol is what one writes. Lean knows the class that it belongs to (`Core/Operations.lean`).
- Variables that are introduced for all laws are quantified in those that use them.
- Laws have no names in the text. Lean needs some, and they are made from the heading that a law is under.
-/

namespace Distill.English

open Lean Meta Elab Command Distill.Core

/-- A member of what is declared. Its type is an expression that was kept (`Kept.lean`). -/
private structure Member where
  name : Name
  type : Term

/-- What the laws of a definition can be about. -/
private structure Given where
  /-- `Add K` -/
  classes : Array Term := #[]
  /-- `e : K`, and laws that belong to what is given, such as `0 ≠ 1` -/
  members : Array Member := #[]

private def Member.binder (m : Member) : CommandElabM Binder := `(bracketedBinder| ($(mkIdent m.name) : $(m.type)))

private def Given.binders (g : Given) (set : Binder) : CommandElabM (Array Binder) := do
  return #[set] ++ (← g.classes.mapM fun c => `(bracketedBinder| [$c])) ++ (← g.members.mapM (·.binder))

/-- `text`, which is made from a symbol that the author wrote at `place`. -/
private def termOf (place : Syntax) (text : String) : CommandElabM Term := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok stx => return ⟨madeAt place stx⟩
  | .error _ => throwErrorAt place "'{(place.reprint.getD "").trimAscii}' is no symbol that Lean knows. Use another one, or a letter with 'a function …'"

/-- What a symbol stands for. A student has to learn that these are different things. -/
private inductive SymbolKind where
  | operation | relation | element
  deriving BEq

/-- The class that `make` needs of the set, if it has no instance yet and gives what the author says. -/
private def classFor (place : Syntax) (symbol : String) (kind : SymbolKind) (known : Array Binder) (set : Ident)
    (operation : Expr → TermElabM Expr) : CommandElabM Term :=
  runTermElabM fun _ => Term.elabBinders known fun xs => do
    let some K ← xs.findM? fun x => return (← x.fvarId!.getUserName) == set.getId | throwErrorAt set "this has no name"
    let pending := (← getThe Term.State).pendingMVars
    let applied ← try withTheReader Term.Context ({ · with ignoreTCFailures := true }) (operation K)
      catch _ => throwErrorAt place "'{symbol}' stands for something else in Lean, so it cannot be used for a set that is being defined. \
        Use another symbol, such as + or *"
    modifyThe Term.State ({ · with pendingMVars := pending })
    -- `a ≈ b` can be any kind of thing in Lean, and here it says something.
    let isRelation ← (return (← instantiateMVars (← inferType applied)).isSort) <&&> isDefEq (← inferType applied) (mkSort .zero)
    let some cls ← classOfOperation? (← instantiateMVars applied)
      | throwErrorAt place "'{symbol}' cannot be used for a set that is being defined, or it is there twice"
    if isRelation && kind != .relation then throwErrorAt place "'{symbol}' is a relation: it says something about two elements, and \
      gives no element. Write 'a relation {symbol}'"
    if !isRelation && kind == .relation then throwErrorAt place "'{symbol}' is an operation: it gives an element, and says nothing. \
      Write 'a binary operation {symbol}'"
    keep cls

/-- `*` for the dot that is on paper. -/
private def onKeyboard (symbol : String) : String := if symbol == "·" || symbol == "⋅" then "*" else symbol

/-- Elaborate `type` below `known` and keep it. -/
private def keepType (known : Array Binder) (type : Term) : CommandElabM Term :=
  runTermElabM fun _ => Term.elabBinders known fun _ => do keep (← Term.withoutErrToSorry <| Term.elabType type)

private def readGiven (set : Ident) (setBinder : Binder) (g : Given) (stx : Syntax) : CommandElabM Given := do
  -- "on G" is about the set that has been named.
  let on := stx[stx.getNumArgs - 1]
  let hasOn := !stx.isOfKind ``tgElements
  if hasOn then if let some other := on.getArgs[1]? then
    recordUse other
    if other.getId != set.getId then throwErrorAt other "the set of this definition is '{set.getId}'"
  let items := stx[stx.getNumArgs - if hasOn then 2 else 1].getArgs
  if hasOn then
    for (word, n) in [("two ", 2), ("three ", 3), ("four ", 4)] do
      if (stx[0].find? (·.isToken word)).isSome && items.size != n then
        throwErrorAt stx "this says '{word.trimAscii}', and the number of symbols is {items.size}"
  let mut g := g
  if stx.isOfKind ``tgElements then
    let mut elements : Array Term := #[]
    for item in items do
      let name := item.getAtomVal
      let known ← g.binders setBinder
      if let some n := name.toNat? then
        let cls ← classFor item name .element known set fun K => numberWithoutInstance K n
        g := { g with classes := g.classes.push cls }
        elements := elements.push (← `(($(quote n) : $set)))
      else
        g := { g with members := g.members.push { name := .mkSimple name, type := ← keepType known set } }
        elements := elements.push (mkIdentFrom item (.mkSimple name))
    if (stx.find? (·.isToken "distinct ")).isSome then
      for i in [0:elements.size] do for j in [i + 1:elements.size] do
        let name := .mkSimple (if elements.size == 2 then "distinct" else s!"distinct{i + 1}{j + 1}")
        g := { g with members := g.members.push { name, type := ← keepType (← g.binders setBinder) (← `($(elements[i]!) ≠ $(elements[j]!))) } }
    return g
  for item in items do
    let symbol := onKeyboard item.getAtomVal
    let text := if stx.isOfKind ``tgUnary then (if symbol == "-" then "-(x)" else s!"(x){symbol}") else s!"(x) {symbol} (y)"
    let term ← termOf item text
    let kind := if stx.isOfKind ``tgRelation then SymbolKind.relation else .operation
    let cls ← classFor item item.getAtomVal kind ((← g.binders setBinder).push (← `(bracketedBinder| ($(mkIdent `x) $(mkIdent `y) : $set)))) set fun _ =>
      Term.withoutErrToSorry (Term.elabTerm term none)
    g := { g with classes := g.classes.push cls }
  return g

/-- "for all a, b ∈ K" and the laws, for a list and for one sentence -/
private def lawsIn (said : Syntax) : Syntax × Array Syntax :=
  if said.isOfKind ``tsOne then (mkNullNode, #[mkNode ``tlLaw #[mkAtom "- ", mkNullNode, said[0], said[1]]]) else (said[0], said[2].getArgs)

/-- "a, b, c ∈ K" as names. -/
private def lettersOf (set : Ident) (members : Array Member) (forAll : Syntax) : CommandElabM (Array Ident) := do
  if forAll.isNone then return #[]
  let forAll := forAll[0]
  if let some given := forAll[3].getArgs[1]? then
    recordUse given
    if given.getId != set.getId then throwErrorAt given "the laws are about elements of '{set.getId}'"
    -- So that the page typesets it as the set that it is.
    liftTermElabM <| Meta.withLocalDeclD set.getId (.sort 1) fun x => Term.addTermInfo' given x
  let mut taken := #[set.getId] ++ members.map (·.name)
  for a in forAll[2].getArgs do
    let x := Name.mkSimple a.getAtomVal
    if taken.contains x then throwErrorAt a "'{x}' stands for something else in this definition already. Use another letter"
    taken := taken.push x
  return forAll[2].getArgs.map fun a => ⟨.ident a.getHeadInfo a.getAtomVal.toRawSubstring (.mkSimple a.getAtomVal) []⟩

/-- "If P and Q, then R" as `P → Q → R`, which is how a law is used in Lean. -/
private partial def oneByOne (claim : Expr) : Expr := match claim with
  | .forallE x p q i =>
    match p.consumeMData.and? with
    | some (a, b) => if q.hasLooseBVar 0 then claim else
        oneByOne (.forallE unnamed a (.forallE unnamed (b.liftLooseBVars 0 1) (q.liftLooseBVars 0 1) .default) .default)
    | none => .forallE x p (oneByOne q) i
  | e => e
where unnamed : Name := addMacroScope `Distill `h 0

/-- What the law `claim` says in Lean, below `known`. The `letters` stand for any elements of the set.

A law is only quantified over the letters in it, if that makes no difference. "For all a ∈ K, there exists b ∈ K such that b ≤ b" holds if
`K` is empty, and without `a` it does not. So `a` can only go if `K` has an element all the same: one that is given, or another letter. -/
private def readLaw (known : Array Binder) (set? : Option Ident) (letters : Array Ident) (claim : Syntax) : CommandElabM Term :=
  let place := claim
  runTermElabM fun _ => Term.elabBinders known fun xs => do
    let rec withLetters (K : Expr) (rest : List Ident) (found : Array Expr) : TermElabM Term := match rest with
      | x :: rest => withLocalDeclD x.getId K fun a => do
        withLetters K rest (found.push a)
      | [] => do
        let claim ← Term.withoutErrToSorry <| Term.elabTermEnsuringType (← distillPropToTerm claim) (mkSort .zero)
        Term.synthesizeSyntheticMVarsNoPostponing
        let claim := oneByOne (← instantiateMVars claim).consumeMData
        let used := found.filter fun a => claim.containsFVar a.fvarId!
        -- They are formulas for the reader. For Lean, a binder that nothing uses is a mistake, and a law does not need every letter.
        for x in letters, a in found do Term.addTermInfo' x a (isBinder := used.contains a)
        -- A reader takes a name for what it was in the lines above. In "there exists b ∈ K such that a + b = 0", nothing else can be `b`.
        let known ← (xs ++ used).mapM fun x => x.fvarId!.getUserName
        if let some x := takenTwice? known.toList (fun _ => true) claim then
          throwErrorAt place "'{x}' stands for two things in this definition. Give one of them another name"
        -- `0` is an element, also if it comes with a ring that the definition begins with.
        let hasElement ← if !used.isEmpty || found.isEmpty then pure true else
          xs.anyM (fun x => return (← inferType x) == K) <||> [``Zero, ``One].anyM fun cls => do
            return (← synthInstance? (← mkAppM cls #[K])).isSome
        keep (← mkForallFVars (if hasElement then used else found) claim)
    let K? ← match set? with
      | none => pure none
      | some set => xs.findM? fun x => return (← x.fvarId!.getUserName) == set.getId
    withLetters (K?.getD default) letters.toList #[]

/-- The laws in `lines`, with names for Lean: those that a line above the definition has, or else ones from the headings. -/
private def readLaws (known : Array Binder) (set? : Option Ident) (letters : Array Ident) (named : Array Name) (lines : Array Syntax) :
    CommandElabM (Array Member) := do
  let mut heading := "law"
  let mut counts : NameMap Nat := {}
  let mut count := 0
  let mut laws : Array Member := #[]
  for line in lines do
    if line.isOfKind ``tlHeading then
      recordUse line[0]
      counts := counts.insert (.mkSimple heading) count
      heading := line[0].getId.toString.toLower
      unless titleWords.contains heading do throwErrorAt line[0] "'{line[0].getId}' is not a heading that is known here, such as 'Addition'"
      -- The same heading again goes on where it was.
      count := (counts.find? (.mkSimple heading)).getD 0
    else
      count := count + 1
      -- "Associativity: …" is `associativity` in Lean, if that is still free.
      if let some title := line[1].getArgs[0]? then recordUse title
      let title? := line[1].getArgs[0]?.map fun title =>
        let words := (title.getId.toString.splitToList fun c => !c.isAlpha).filter (!·.isEmpty)
        Name.mkSimple <| String.join <| (words.headD "").decapitalize :: (words.drop 1).map String.capitalize
      let own? := title?.filter fun x => !laws.any (·.name == x) && !letters.any (·.getId == x)
      laws := laws.push { name := named[laws.size]? <|> own? |>.getD (.mkSimple s!"{heading}{count}"), type := ← readLaw known set? letters line[2] }
  return laws

private def lawNames (preface : Preface) : Array Name :=
  ((preface.binders.find? (·.raw.isOfKind ``Lean.Parser.Term.implicitBinder)).map fun b => b.raw[1].getArgs.map (·.getId)).getD #[]

/-- In Lean, a class of laws can have the operations as part of it, or can be about a set that has them already: `class IsField (K) [Add K]
[Mul K] : Prop`. A reader sees no difference, so a line above the definition says it: `@[distill_signature IsField [Add K] [Mul K]]`.
These have to be the operations that the text gives, each of them once. The result is in the order of that line. -/
private def operationsBefore (preface : Preface) (setBinder : Binder) (said : Array Term) : CommandElabM (Array Binder) := do
  let before := preface.binders.filter (·.raw.isOfKind ``Lean.Parser.Term.instBinder)
  if before.isEmpty then return #[]
  let isSaid ← runTermElabM fun _ => Term.elabBinders #[setBinder] fun _ => do
    let said ← said.mapM fun c => Term.elabType c
    before.mapM fun b => do
      let type ← Term.withoutErrToSorry (Term.elabType (nameAndType b).2)
      said.findIdxM? fun c => withReducible (isDefEq c type)
  for b in before, found? in isSaid do
    if found?.isNone then throwErrorAt b "the definition below does not say that there is such an operation"
  unless isSaid.toList.eraseDups.length == said.size && before.size == said.size do
    throwErrorAt before[0]! "this has to have every operation that the definition below gives, once"
  return before

/-- `PartiallyOrderedSet` for "partially ordered set" -/
private def nameOfWords (words : String) : Name := .mkSimple (String.join ((words.splitOn " ").map String.capitalize))

/-- The names that Lean needs for laws, if nobody has chosen any. Two definitions can be parts of a third one, so each has names of its own. -/
private def Member.of (m : Member) (definition : Name) : Member :=
  { m with name := .mkSimple (definition.toString.decapitalize ++ m.name.toString.capitalize) }

private def Member.isDistinct (m : Member) : Bool := m.name.toString.startsWith "distinct"

/-- `K → K → K` for `Add K`: what such a class consists of -/
private def typeOfOperation (setBinder : Binder) (cls : Term) : CommandElabM Term :=
  runTermElabM fun _ => Term.elabBinders #[setBinder] fun _ => do
    let cls ← Term.elabType cls
    let some name := cls.getAppFn.constName? | throwError "this is no class"
    let ctor := getStructureCtor (← getEnv) name
    let .forallE _ type _ _ ← instantiateForall (← instantiateTypeLevelParams ctor.toConstantVal cls.getAppFn.constLevels!) cls.getAppArgs
      | throwError "{name} is not one operation"
    keep (← Core.betaReduce type)

/-- The class of operations that `distill_operations` names, and the instances that give them their symbols. -/
private def declareOperations (set : Ident) (setBinder : Binder) (classes : Array Term) (operations : Ident × Array Ident × Array Ident) :
    CommandElabM (Array String) := do
  let (name, fields, instances) := operations
  unless fields.size == classes.size && (instances.isEmpty || instances.size == classes.size) do
    throwErrorAt name "the definition below gives {classes.size} operations, and this has to name each of them"
  let members ← (fields.zip classes).mapM fun (f, cls) => return s!"  {f.getId} : {← textOf (← typeOfOperation setBinder cls)}"
  let made ← (fields.zip classes).mapIdxM fun i (f, cls) => do
    let called := (instances[i]?.map fun n => s!" {n.getId}").getD ""
    return s!"instance{called} [{name.getId} {set.getId}] : {← textOf cls} := ⟨{name.getId}.{f.getId}⟩"
  return #["\n".intercalate (s!"class {name.getId} ({set.getId} : Type u) where" :: members.toList)] ++ made

/-- Declare a structure or a class, and see that every member has become what was understood. -/
private def declareMembers (stx : Syntax) (preface : Preface) (head : String) (members : Array Member)
    (othersBefore : Array String := #[]) : CommandElabM Unit := do
  let title := extractTitlePhrase stx[2]
  let fullName := (← getCurrNamespace) ++ preface.name?.getD (nameOfWords title)
  let lines ← members.mapM fun m => return s!"  {m.name} : {← textOf m.type}"
  let saved ← get
  declareSaid stx preface fullName title .structure_ "definition" ("\n".intercalate (head :: lines.toList)) othersBefore
  if (← get).messages.hasErrors then return
  try
    for m in members do checkKept fullName m.name m.type
    let type := (← getConstInfo (getStructureCtor (← getEnv) fullName).name).type
    if let some x := takenTwice? [] (fun _ => true) type then
      throwErrorAt stx[4] "'{x}' stands for two things in this definition. Give one of them another name"
    checkSymbols stx[4] type
  catch e => set { saved with infoState := (← get).infoState }; throw e

private def elabSet (stx body : Syntax) (preface : Preface) : CommandElabM Unit := onPaper <| forAuthor do
  let set : Ident := ⟨body[5]⟩
  recordUse set
  let setBinder ← `(bracketedBinder| ($set : Type _))
  let mut g : Given := {}
  for given in body[7].getSepArgs do g ← readGiven set setBinder g given
  let (forAll, lines) := lawsIn body[10]
  let letters ← lettersOf set g.members forAll
  let distinct := (g.members.filter fun m => m.isDistinct).size
  let named := lawNames preface
  let laws ← readLaws (← g.binders setBinder) set letters (named.extract distinct) lines
  -- "distinct elements 0 and 1" is the first law.
  let renamed := g.members.foldl (init := (#[], 0)) fun (members, i) m =>
    if m.isDistinct then (members.push { m with name := named[i]?.getD m.name }, i + 1) else (members.push m, i)
  let name := preface.name?.getD (nameOfWords (extractTitlePhrase stx[2]))
  let laws := if named.isEmpty then laws.map (·.of name) else laws
  g := { g with members := if named.isEmpty then renamed.1.map fun m => if m.isDistinct then m.of name else m else renamed.1 }
  let othersBefore ← match preface.operations? with
    | none => pure #[]
    | some operations => declareOperations set setBinder g.classes operations
  let before ← if preface.operations?.isSome then
      -- `[FieldOperations K]`, or nothing if that is what it extends
      pure <| preface.binders.filter (·.raw.isOfKind ``Lean.Parser.Term.instBinder)
    else operationsBefore preface setBinder g.classes
  let parents ← match preface.operations? with
    | some (operations, _) => pure #[s!"{operations.getId} {set.getId}"]
    | none => g.classes.mapM (textOf ·)
  let shape ← if !before.isEmpty then pure s!" {" ".intercalate (← before.toList.mapM fun b => return s!"[{← textOf (nameAndType b).2}]")} : Prop"
    else pure <| if parents.isEmpty then "" else s!" extends {", ".intercalate parents.toList}"
  declareMembers stx preface s!"class {name} ({set.getId} : Type u){shape} where" (g.members ++ laws) othersBefore

/-- Whether the text `stx` describes the class `name` in full: it has the name, gives the same operations, says each of its laws and no others, and what it leaves
out is determined by that (`Core/Determined.lean`). The text would be another declaration, since Mathlib builds a ring from twenty classes. -/
def describes (stx : Syntax) (name : Name) : CommandElabM Bool := onPaper <|
    withScope (fun scope => { scope with opts := distill.sayNumbers.set scope.opts true }) do
  unless stx.isOfKind ``distillTextbook && stx[3].getNumArgs == 0 && stx[4].isOfKind ``tbSet do return false
  unless wordsFor? (← getEnv) name == some (extractTitlePhrase stx[2]) do return false
  let body := stx[4]
  let set : Ident := ⟨body[5]⟩
  let setBinder ← `(bracketedBinder| ($set : Type _))
  let mut g : Given := {}
  for given in body[7].getSepArgs do g ← readGiven set setBinder g given
  unless g.members.isEmpty do return false
  let known := #[setBinder, ← `(bracketedBinder| [$(mkCIdent name) $set])]
  let (forAll, lines) := lawsIn body[10]
  let letters ← lettersOf set #[] forAll
  let laws ← readLaws known set letters #[] lines
  runTermElabM fun _ => Term.elabBinders known fun xs => do
    let some self := xs.back? | return false
    let { said, .. } ← determinedBy self
    let (hasLaws, has) := said.partition (·.isLaw)
    withReducibleAndInstances do
      let operations ← g.classes.mapM fun cls => do
        let cls ← instantiateMVars (← Term.elabType cls)
        let some field := onlyField? (← getEnv) (cls.getAppFn.constName?.getD .anonymous) | throwError "this is no operation"
        mkProjection (← synthInstance cls) field
      let types ← laws.mapM fun law => do instantiateMVars (← Term.elabType law.type)
      -- Each has to be there on the other side, too.
      let same (a b : Expr) : TermElabM Bool := withNewMCtxDepth (isDefEq a b)
      return operations.size == has.size && types.size == hasLaws.size &&
        (← operations.allM fun o => has.anyM (same o ·.value)) && (← has.allM fun f => operations.anyM (same · f.value)) &&
        (← types.allM fun t => hasLaws.anyM (same t ·.type)) && (← hasLaws.allM fun l => types.anyM (same · l.type))

/-- "A commutative ring is a ring R such that for all a, b ∈ R:" and "A field is a commutative ring K that is also a division ring." -/
private def elabIs (stx body : Syntax) (preface : Preface) : CommandElabM Unit := onPaper <| forAuthor do
  if let some (name, _) := preface.operations? then throwErrorAt name "the definition below begins with something that has its operations already"
  let set : Ident := ⟨body[5]⟩
  recordUse set
  let setBinder ← `(bracketedBinder| ($set : Type _))
  let nouns := #[body[4]] ++ (if body[6].getNumArgs == 0 then #[] else body[6][3].getSepArgs.map (·[1]))
  -- What each of these words says about the set
  let classes ← nouns.mapM fun noun => runTermElabM fun _ => Term.elabBinders #[setBinder] fun _ => do
    unless (conceptsOf (← getEnv) noun[0]).any (·.sense == .ofType) do
      throwErrorAt noun "'{wordsOf noun[0]}' is no kind of set with a structure, such as 'group'"
    keep (← Term.withoutErrToSorry <| Term.elabType (says noun[0] #[set]))
  let mut g : Given := { classes }
  if body[7].getNumArgs > 0 then for given in body[7][1].getSepArgs do g ← readGiven set setBinder g given
  let claims? := if body[8].getNumArgs > 2 then some (lawsIn body[8][2]) else none
  -- Two of them can both have an addition. In Lean they are one only in the class that is being made, so a law could be about either.
  if nouns.size > 1 && (claims?.isSome || g.classes.size > nouns.size) then
    throwErrorAt nouns[1]! "with laws or operations after it, only one kind of structure can be named here. Define what is both of them first"
  let letters ← match claims? with | some (forAll, _) => lettersOf set g.members forAll | none => pure #[]
  let distinct := (g.members.filter fun m => m.isDistinct).size
  let named := lawNames preface
  let laws ← match claims? with
    | some (_, lines) => readLaws (← g.binders setBinder) set letters (named.extract distinct) lines
    | none => pure #[]
  let parents ← g.classes.mapM (textOf ·)
  let name := preface.name?.getD (nameOfWords (extractTitlePhrase stx[2]))
  let laws := if named.isEmpty then laws.map (·.of name) else laws
  if named.isEmpty then g := { g with members := g.members.map fun m => if m.isDistinct then m.of name else m }
  declareMembers stx preface s!"class {name} ({set.getId} : Type u) extends {", ".intercalate parents.toList} where" (g.members ++ laws)

/-- "An interval consists of integers a and b such that a ≤ b." -/
private def elabConsists (stx body : Syntax) (preface : Preface) : CommandElabM Unit := onPaper <| forAuthor do
  let mut objects : Array Binder := #[]
  for said in body[4].getSepArgs do
    objects := objects ++ (← plainBinders #[introductionOf said[said.getNumArgs - 1]] true objects)
  -- "integers a and b such that a ≤ b" are two objects and a law, which has no name yet.
  let named := lawNames preface
  let mut members : Array Member := #[]
  let mut laws : Array Member := #[]
  for b in objects do
    let (x, type) := nameAndType b
    if ← runTermElabM (fun _ => Term.elabBinders objects fun xs => do
        xs.anyM fun y => return (← y.fvarId!.getUserName) == x.getId && (← isProof y)) then
      laws := laws.push { name := x.getId, type }
    else members := members.push { name := x.getId, type }
  laws := laws.mapIdx fun i law => { law with name := named[i]?.getD (if laws.size == 1 then `law else .mkSimple s!"law{i + 1}") }
  let lines := (body[5].getArgs.find? (·.isOfKind nullKind)).elim #[] (·.getArgs)
  laws := laws ++ (← readLaws objects none #[] (named.extract laws.size) lines)
  let name := preface.name?.getD (nameOfWords (extractTitlePhrase stx[2]))
  declareMembers stx preface s!"structure {name} where" (members ++ laws)

/-! ## Rules -/

private def writtenWords (words : Syntax) : List String :=
  words.getArgs.toList.map fun w => (w.reprint.getD "").trimAscii.toString

private def camel (words : List String) : String := match words with
  | [] => ""
  | w :: rest => String.join (w.decapitalize :: rest.map String.capitalize)

/-- What kind of object `noun` is: the one that is being defined, or one that has been. -/
private def kindNamed (place : Syntax) (itself : List String) (type : Ident) (noun : List String) : CommandElabM Term := do
  let one := " ".intercalate itself
  let said := " ".intercalate noun
  if said == one || said == pluralize one then return type
  let some stx := (Parser.runParserCategory (← getEnv) `distill_stmt_line s!"Let x be a {if noun.isEmpty then "" else said}.").toOption
    | throwErrorAt place "Distill does not know what '{said}' is"
  let #[b] ← plainBinders #[madeAt place stx] true | throwErrorAt place "'{said}' has to be one kind of object"
  return (nameAndType b).2

private def elabRules (stx body : Syntax) (preface : Preface) : CommandElabM Unit := onPaper <| forAuthor do
  let title := extractTitlePhrase stx[2]
  let many := writtenWords body[1]
  let rules := body[10].getArgs
  let some first := rules.find? (·.isOfKind ``trRule) | throwErrorAt body "say the rules, each in a line that starts with '- '"
  let one := writtenWords first[7]
  let isOfThis (words : List String) := (" ".intercalate words).decapitalize == pluralize (" ".intercalate one)
  unless isOfThis many do throwErrorAt body[1] "the rules are about '{" ".intercalate one}', and this is about something else"
  if let some last := body[11].getArgs[4]? then
    unless isOfThis (writtenWords last) do throwErrorAt last "this has to be the same as in the first sentence: '{" ".intercalate many}'"
  let shortName := preface.name?.getD (.mkSimple (camel one).capitalize)
  let fullName := (← getCurrNamespace) ++ shortName
  let mut constructors : Array String := #[]
  let mut said : Array (List String × Name) := #[]
  let mut words : Array (Name × String) := #[]
  for rule in rules do
    unless rule.isOfKind ``trRule do throwErrorAt rule "expected a rule, such as 'If n is a natural number, then S(n) is a natural number.'"
    unless writtenWords rule[7] == one do throwErrorAt rule[7] "every rule has to end with 'is a {" ".intercalate one}'"
    let mut objects : Array (Syntax × Term) := #[]
    for premise in rule[1][1].getSepArgs do
      let type ← kindNamed premise one (mkIdent shortName) (writtenWords premise[3])
      objects := objects ++ premise[0].getArgs.map (·, type)
    let called := match writtenWords rule[3] with | w :: rest => if w.toLower == "the" && !rest.isEmpty then rest else w :: rest | [] => []
    let writtenAs := called
    -- "No tree is a binary tree" does not name a tree.
    let nobody := ["no", "some", "every", "any"].flatMap (fun w => ["body", "thing", "one"].map (w ++ ·)) ++ ["none", "neither", "either", "each", "every", "no", "some", "any", "all", "both", "it", "this", "that", "what", "there"]
    -- "An integer is an expression" is about every integer, and "A leaf is a tree" about one thing. The words do not say which.
    if let [a, word] := called then if ["a", "an"].contains a.toLower then
      throwErrorAt rule[3] "it is not clear whether '{a} {word}' is one thing or any of several. For one, say 'the', as in \
        'The empty tree is a binary tree.' For each of them, begin with 'If', as in 'If n is an integer, then leaf(n) is a tree.'"
    if (called.length > 1 && called == writtenWords rule[3]) || called.any (nobody.contains ·.toLower) then
      throwErrorAt rule[3] "'{" ".intercalate called}' is not one name. Use one word, or say 'the', as in 'The empty tree is a binary tree.'"
    let called := (match called with | ["0"] => ["zero"] | ["1"] => ["one"] | words => words)
    let name := Name.mkSimple (match called with | [w] => if w.length == 1 then w else w.decapitalize | _ => camel called)
    said := said.push (writtenAs, name)
    let arguments := ((rule[4].getArgs.find? (·.isOfKind nullKind)).map (·.getArgs)).getD #[]
    -- The rule can introduce them in another order than `node(l, n, r)` has.
    let some inOrder := arguments.mapM fun a => objects.find? (·.1.getAtomVal == a.getAtomVal)
      | throwErrorAt rule[3] "nothing says what kind of objects '{" ".intercalate called}' is about. Start with 'If …'"
    unless arguments.size == objects.size && (arguments.toList.map (·.getAtomVal)).eraseDups.length == objects.size do
      throwErrorAt rule[3] "'{" ".intercalate called}' has to be about every object of this rule, once"
    if (Parser.getTokenTable (← getEnv)).find? name.toString |>.isSome then
      throwErrorAt rule[3] "'{name}' is a word of Lean, so nothing else can have this name. Use another one"
    -- Below the definition, the name is written without anything before it, so it cannot stand for something else already.
    if preface.name?.isNone && !(← resolveGlobalName name).isEmpty then
      throwErrorAt rule[3] "'{" ".intercalate called}' is the name of something else already. Use another name"
    let binders ← inOrder.toList.mapM fun (x, type) => return s!"({x.getAtomVal} : {← textOf type})"
    constructors := constructors.push (" ".intercalate (["  |", toString name] ++ binders))
    if let #[x] := arguments then if rule[2].getNumArgs > 1 then
      words := words.push (fullName ++ name, " ".intercalate (writtenWords rule[2][1]) ++ s!" of \{{x.getAtomVal}}")
  let src := "\n".intercalate (s!"inductive {shortName} where" :: constructors.toList)
  -- After "0 is a natural number" and "S(n) is a natural number", `0` and `S(n)` are what it says there. A name that a line above gives
  -- is for Lean, where they have their full names.
  let numerals := said.filterMap fun (words, name) => match words with
    | [n] => n.toNat?.map fun n => s!"instance : OfNat {shortName} {n} := ⟨{shortName}.{name}⟩"
    | _ => none
  let others := said.filterMap fun (words, name) => if (words.head?.bind (·.toNat?)).isSome then none else some (toString name)
  let exported := if others.isEmpty || preface.name?.isSome then #[] else #[s!"export {shortName} ({" ".intercalate others.toList})"]
  declareSaid stx preface fullName (" ".intercalate one) .inductive_ "definition" src (after := numerals ++ exported)
  if (← get).messages.hasErrors then return
  for (c, form) in words do liftTermElabM (registerConceptOf (some .operation) form c)

private def elabTextbook (stx : Syntax) (preface : Preface) : CommandElabM Unit :=
    withScope (fun scope => { scope with opts := distill.sayNumbers.set scope.opts true }) do
  let body := stx[4]
  -- What is written above has to become a part of it, or be refused.
  if let some line := stx[3].getArgs[0]? then
    throwErrorAt line "a definition like this cannot depend on anything yet, so there is nothing to do with this line"
  -- "An integer is a set K with …" would give a word a second meaning, and "Let n be an integer" could be about either.
  if body.isOfKind ``tbSet || body.isOfKind ``tbIs then
    let title := extractTitlePhrase stx[2]
    let key := (title.splitOn " ").foldl nextWord WordClass.noun.key
    if (conceptsSaid (← getEnv) key).any (·.sense != .ofType) then
      throwErrorAt stx[2] "'{title}' is a word for something else already, so nobody could tell which one is meant. Use another word"
  -- "Definition (order). A preorder is …" would define an order for Lean, and a preorder for a reader.
  unless body.isOfKind ``tbRules do
    let title := (extractTitlePhrase stx[2]).toLower
    unless (" ".intercalate (writtenWords body[1])).toLower == title do
      throwErrorAt body[1] "this has to be the same as in the title: '{title}'"
  if body.isOfKind ``tbSet then elabSet stx body preface
  else if body.isOfKind ``tbIs then elabIs stx body preface
  else if body.isOfKind ``tbConsists then elabConsists stx body preface
  else if body.isOfKind ``tbRules then elabRules stx body preface
  else throwUnsupportedSyntax
  let said ← saidOnce
  modify ({ · with messages := said })

@[command_elab distillTextbook]
def elabDistillTextbook : CommandElab := fun stx => elabTextbook stx {}

/-- Command elaborator for documentation, attributes and a signature before a declaration in English. -/
@[command_elab distillModified, incremental]
def elabDistillModified : CommandElab := fun stx => do
  let inner := stx[stx.getNumArgs - 1]
  if let some act := elabModifiedProof? stx inner then return ← act
  let preface := Preface.read stx
  withoutCommandIncrementality true do
    match inner.getKind with
    | ``distillDefCmd => elabDefinition inner preface
    | ``distillStructureCmd => elabStructureLike inner preface
    | ``distillInductiveCmd => elabInductiveLike inner preface
    | ``distillTextbook => elabTextbook inner preface
    | ``distillInstanceCmd => elabInstanceSaid inner preface
    | _ => throwErrorAt stx[0] "this cannot have documentation or attributes"

end Distill.English
