import Distill.Core.Moves
import Distill.English.PropElab

/-!
# Wordings

`wording move "..."` says that a sentence of a certain form makes a certain `Move`. For example,

    wording Move.reduce "It suffices to (show|prove) [that] {goal} {notes}"

accepts "It suffices to prove that x ∈ A". A form is made of

- words, where a capital means that a sentence can start there (so `It` is "It" or "it");
- `(a|b)` for a choice, `[a]` for something that can be left out, and `!(a)` for something that must
  not come next;
- `~` for adverbs such as "clearly", if any;
- `{slot}` for a part that the move needs. `Slot` below lists them.

What the sentence does depends only on its move, so nothing else has to change to add a wording.
-/

namespace Distill.English

open Lean Elab Command Parser Parser.Command Distill.Core

/-! ## Slots -/

declare_syntax_cat distill_slot (behavior := both)

declare_syntax_cat distill_value_list (behavior := both)

-- Only another value goes on with the list: "Then n = 2(2k), so n is even".
syntax (name := valueList)
  sepBy1(atomic(ident " = " formulaParser), ", ", (atomic(", " &"and " lookahead(ident " = ")) <|> atomic(", " lookahead(ident " = ")) <|>
    atomic(" and " lookahead(ident " = ")))) : distill_value_list
/-- "(a, b, c) = (1, 2, 2)" -/
syntax (name := valueTuple) atomic("(" sepBy1(ident, ", ") ")" " = " "(") sepBy1(formulaParser, ", ") ")" : distill_value_list
/-- "(1, 2, 2)", for what the goal asks for, in its order -/
syntax (name := valuesInOrder) atomic("(" sepBy1(formulaParser, ", ") ")" lookahead(&"work" <|> &"works" <|> &"is " <|> &"gives " <|> &"satisfies ")) : distill_value_list

/-- Facts: "A ⊆ B and x ∈ A". -/
syntax (name := Slot.facts) distill_fact_list : distill_slot
/-- A proposition. -/
syntax (name := Slot.claim) distill_prop : distill_slot
/-- "a = b (since P) = c (by Q)" -/
syntax (name := Slot.calculation) calculationParser : distill_slot
/-- A word that begins a statement with no other word before it: "If P, then Q." -/
syntax (name := Slot.opening) lookahead(&"If " <|> &"There " <|> &"Every " <|> &"Each " <|> &"All " <|> &"No " <|> &"For "
  <|> &"Both " <|> &"Neither " <|> &"When " <|> &"Whenever " <|> &"Not " <|> &"The ") : distill_slot
/-- What is left to show. -/
syntax (name := Slot.goal) distill_prop : distill_slot
/-- A formula such as `A ⊆ B`, without "that" before it. -/
syntax (name := Slot.relation) atomic(notFollowedBy(&"that " <|> &"both " <|> &"the ") formulaParser) : distill_slot
/-- What a goal is split into, as formulas or in words. -/
syntax (name := Slot.parts) (atomic(term " and " term) <|> distill_phrase_word+) : distill_slot
/-- "by the definition of subset" -/
syntax (name := Slot.reason) distill_reason : distill_slot
/-- Remarks in parentheses, if any. -/
syntax (name := Slot.notes) distill_paren* : distill_slot
/-- The name of an object. -/
syntax (name := Slot.object) ident : distill_slot
/-- The names of some objects: "x, y, and z". -/
syntax (name := Slot.objects) distill_var_list : distill_slot
/-- The same without "and": "a, b, c" -/
syntax (name := Slot.numbers) atomic(sepBy1(ident, ", ") lookahead(&"by ")) : distill_slot
/-- Some terms: "x and y" or "(x, y)". -/
syntax (name := Slot.terms)
  (atomic("(" sepBy1(term, ", ") ")") <|> sepBy1(formulaParser, " and ")) : distill_slot
/-- A word that says that the values are what the goal asks for. -/
syntax (name := Slot.works) (&"works" <|> &"work" <|> atomic((&"is " <|> &"are " <|> &"gives " <|> &"give ") (&"such " <|> &"indeed ")? (&"a " <|> &"an " <|> &"one ")? (&"such ")?
    (&"solution" <|> &"solutions" <|> &"example" <|> &"triple" <|> &"pair"))
  <|> atomic((&"satisfies " <|> &"satisfy ") (&"the " <|> &"this ") (&"equation" <|> &"condition" <|> &"conditions"))) : distill_slot
/-- Objects with what is said of them: "x ∈ A", "an even integer n". -/
syntax (name := Slot.described) objectsParser : distill_slot
/-- What is said of objects that have been named: "an element of A". -/
syntax (name := Slot.description) (&"an " <|> &"a ")? descriptionParser : distill_slot
/-- Facts that something else follows from, when the sentence also has `facts`. -/
syntax (name := Slot.sources) distill_fact_list : distill_slot
/-- Values for some objects: "x = 3 and y = 5". -/
syntax (name := Slot.values) distill_value_list : distill_slot
/-- What an object is: "the range of f", "n^2". -/
syntax (name := Slot.itsValue) valueParser : distill_slot
/-- "a", "any" or "two" before a kind of object, unless `a` is the name of the object: "Let a, b ∈ ℤ". -/
syntax (name := Slot.article) atomic((&"an " <|> &"any " <|> &"some " <|> &"two " <|> &"a ")
  notFollowedBy(", " <|> " ∈ " <|> ":" <|> " = " <|> " ≠ " <|> " < " <|> " > " <|> " ≤ " <|> " ≥ " <|> " ⊆ " <|> " ∣ "
    <|> &"and " <|> &"be " <|> &"with " <|> &"such " <|> &"in ")) : distill_slot
/-- A property that says why something holds: "symmetry" in "symmetry gives R b a". -/
syntax (name := Slot.property) atomic(notFollowedBy(&"This " <|> &"this " <|> &"which " <|> &"it " <|> &"It ") ident
  lookahead(&"gives " <|> &"yields " <|> &"implies " <|> &"shows ")) : distill_slot
/-- One value, which the sentence does not name: "3 is a counterexample". -/
syntax (name := Slot.value)
  atomic(formulaParser lookahead(&"is " &"a " &"counterexample")) : distill_slot
/-- What kind of object a value is, in "the integer 3". -/
syntax (name := Slot.kind) nounParser : distill_slot
/-- "two", "three", ..., "ten", or digits -/
syntax (name := Slot.count)
  (&"two" <|> &"three" <|> &"four" <|> &"five" <|> &"six" <|> &"seven" <|> &"eight" <|> &"nine"
   <|> &"ten" <|> num) : distill_slot
/-- What the cases or the induction are about. -/
syntax (name := Slot.about) formulaParser : distill_slot
/-- What the step of an induction is called, unlike the base case. -/
syntax (name := Slot.inductive) (&"inductive " <|> &"Inductive " <|> &"induction " <|> &"Induction ")
  (&"step" <|> &"case") : distill_slot
/-- An induction that supposes the claim for everything smaller. -/
syntax (name := Slot.strong) (&"strong " <|> &"complete ") : distill_slot
/-- Words that say that a goal needs nothing more. -/
syntax (name := Slot.closes) &"is "
  (&"clear" <|> &"trivial" <|> &"immediate" <|> &"obvious" <|> &"true") : distill_slot
/-- The number of a case. -/
syntax (name := Slot.number) num : distill_slot
/-- A word that leads to a conclusion: "gives", "so", "which means that". -/
syntax (name := Slot.link) distill_link_word : distill_slot

/-- What is chosen to be as small as possible -/
syntax (name := Slot.measure) atomic(measureParser) : distill_slot
/-- Words that say that something is as small as possible -/
syntax (name := Slot.minimal) (&"minimal" <|> &"smallest" <|> &"least" <|> atomic(&"as " &"small " &"as " &"possible")) : distill_slot
/-- What some numbers are together: "such a solution", "all such triples" -/
syntax (name := Slot.solution) (&"solution" <|> &"solutions" <|> &"counterexample" <|> &"counterexamples" <|> &"triple" <|> &"triples" <|> &"pair" <|> &"pairs"
  <|> &"quadruple" <|> &"quadruples") : distill_slot
/-- The numbers themselves: "(a, b, c)" -/
syntax (name := Slot.tuple) "(" sepBy1(ident, ", ") ")" : distill_slot
/-- That something was chosen to be as small as possible: "the minimality of a + b + c", "the choice of a, b, and c" -/
syntax (name := Slot.minimality) ((atomic((&"the " <|> &"our " <|> &"its ")? &"minimality") (&"of " formulaParser)?)
  <|> (atomic((&"the " <|> &"our ") (&"minimal ")? &"choice ") &"of " distill_var_list)) : distill_slot

/-! ## The `wording` command -/

/-- The words in all wordings, to recognize one that is misspelled. -/
initialize wordingWordsExt : SimplePersistentEnvExtension String (Std.HashSet String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := (·.insert ·)
    addImportedFn := fun words => words.foldl (·.insertMany ·) {}
  }

/-- The move that each wording makes, by the kind of its syntax. -/
initialize wordingExt : SimpleScopedEnvExtension (SyntaxNodeKind × Name) (NameMap Name) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (kind, move) => m.insert kind move
  }

private def isWordChar (c : Char) : Bool := c.isAlphanum || c == '\''

/-- Translate a form to the notation of Lean's `syntax` command. Returns what comes after it. -/
private partial def compileForm (cs : List Char) (out : String := "") :
    Except String (String × List Char) := do
  let group (cs : List Char) (closing : Char) : Except String (String × List Char) := do
    let rec go (cs : List Char) (choices : List String) : Except String (List String × List Char) := do
      match ← compileForm cs with
      | (form, '|' :: rest) => go rest (s!"atomic({form})" :: choices)
      | (form, c :: rest) =>
        if c == closing then return ((s!"atomic({form})" :: choices).reverse, rest)
        throw s!"expected '{closing}', got '{c}'"
      | (_, []) => throw s!"missing '{closing}'"
    let (choices, rest) ← go cs []
    return ("(" ++ " <|> ".intercalate choices ++ ")", rest)
  match cs with
  | [] => return (out, [])
  | ' ' :: cs | '\n' :: cs => compileForm cs out
  | '~' :: cs => compileForm cs (out ++ " distill_adverb*")
  | '(' :: cs => let (g, cs) ← group cs ')'; compileForm cs s!"{out} {g}"
  -- Lean prefers the wording that got the furthest, even if it failed there. Without `atomic`, "We have P, since Q" would hide "We have P" in
  -- "We have P, so R", since it reads the comma.
  | '[' :: ',' :: ']' :: ' ' :: '(' :: cs => let (g, cs) ← group cs ')'; compileForm cs s!"{out} atomic((\", \")? {g})"
  | '[' :: cs => let (g, cs) ← group cs ']'; compileForm cs s!"{out} ({g})?"
  | '!' :: '(' :: cs => let (g, cs) ← group cs ')'; compileForm cs s!"{out} notFollowedBy({g})"
  | '{' :: cs =>
    let slot := cs.takeWhile (· != '}')
    compileForm (cs.drop (slot.length + 1)) s!"{out} Distill.English.Slot.{String.ofList slot}"
  | c :: rest =>
    if c == '|' || c == ')' || c == ']' then return (out, cs)
    if !isWordChar c then return ← compileForm rest s!"{out} \" {c} \""
    let word := String.ofList (cs.takeWhile isWordChar)
    let lower := word.decapitalize
    let parser := if lower == word then s!"&\"{word}\"" else s!"(&\"{word}\" <|> &\"{lower}\")"
    compileForm (cs.dropWhile isWordChar) s!"{out} {parser}"

/-- Accept sentences of a certain form for a move. `wording (priority := high) ...` prefers it to
other wordings that fit equally well. See `Distill.English.Wordings`. -/
syntax (name := wordingCmd) (docComment)? ("scoped ")? "wording " (namedPrio)? ident str : command

@[command_elab wordingCmd] def elabWording : CommandElab := fun stx => do
  let move ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[4])
  unless move.getPrefix == ``Move do throwErrorAt stx[4] "expected one of the moves in `Distill.Core.Move`"
  let some form := stx[5].isStrLit? | throwUnsupportedSyntax
  let form ← match compileForm form.toList with
    | .ok (form, []) => pure form
    | .ok (_, rest) => throwErrorAt stx[5] "unexpected '{String.ofList rest}'"
    | .error e => throwErrorAt stx[5] e
  let known := (wordingExt.getState (← getEnv)).foldl (init := 0) fun n _ m => if m == move then n + 1 else n
  let name := s!"{move.getString!}Wording{known + 1}"
  let visibility := if stx[1].isNone then "" else "scoped "
  let priority := if stx[3].isNone then "" else (stx[3].reprint.getD "").trimAscii.toString
  let command := s!"{visibility}syntax (name := {name}) {priority} {form} : distill_clause"
  match runParserCategory (← getEnv) `command command with
  | .error e => throwErrorAt stx[5] "{e}\n{command}"
  | .ok command => withRef stx[5] (elabCommand command)
  let kind := (← getCurrNamespace) ++ Name.mkSimple name
  let words := (stx[5].isStrLit?.getD "").split (!·.isAlpha) |>.toStringList
  for word in words do if word.length > 2 then modifyEnv (wordingWordsExt.addEntry · word.toLower)
  if stx[1].isNone then wordingExt.add (kind, move) else liftCoreM (wordingExt.add (kind, move) .scoped)

/-! ## Reading a sentence -/

/-- The reason that a sentence gives: "by ...", and remarks in parentheses. -/
structure SaidReason where
  given? : Option Syntax := none
  notes : Array Syntax := #[]
  deriving Inhabited

/-- The slots of a clause, by name. -/
private partial def slotsOf (stx : Syntax) (found : NameMap Syntax := {}) : NameMap Syntax :=
  stx.getArgs.foldl (init := found) fun found arg =>
    if arg.getKind.getPrefix == `Distill.English.Slot then found.insert (.mkSimple arg.getKind.getString!) arg
    else slotsOf arg found

/-- The move that a kind of clause makes, if it is a wording for one. -/
def moveOfKind? (env : Environment) (kind : SyntaxNodeKind) : Option Name :=
  (wordingExt.getState env).find? kind

/-- The object and the facts of a phrase that says them in symbols: "x ∈ A such that P". -/
private def plainObject? (phrase : Syntax) : Option (Array Syntax × Array Syntax) := do
  let phrase := mainPhrase phrase
  let such := (ObjectPhrase.of phrase).condition?.elim #[] extractFactList
  match ← plainIntro? (withoutCondition phrase) with
  | .object x none => return (#[x], such)
  | .member fact => return (#[fact[0]], #[fact] ++ such)
  | _ => none

/-- The objects and values of "a = 1, b = 2", "(a, b) = (1, 2)" or "(1, 2)", where the objects have no names. -/
private def valuesOf (list : Syntax) : Option (Array Syntax × Array Syntax) :=
  if list.isOfKind ``valueTuple then
    let (objects, values) := (list[1].getSepArgs, list[5].getSepArgs)
    if objects.size == values.size then some (objects, values) else none
  else if list.isOfKind ``valuesInOrder then
    let values := list[1].getSepArgs
    some (values.map fun _ => mkIdent .anonymous, values)
  else some ((list[0].getSepArgs).map (·[0]), (list[0].getSepArgs).map (·[2]))

/-- What comes after "of" in such words -/
private partial def afterOf? (said : Syntax) : Option Syntax := do
  let args := said.getArgs
  if let some i := args.findIdx? (·.isToken "of ") then return ← args[i + 1]?
  args.findSome? fun arg => if arg.isOfKind nullKind || arg.isOfKind groupKind then afterOf? arg else none

/-- The fact that something is as small as possible -/
private def minimalityOf (said : Syntax) : Syntax :=
  let about : Array Syntax := match afterOf? said with
    | some t =>
      let names := extractVarList t
      if !names.isEmpty then names.map (·.raw) else if t.isOfKind ``Lean.Parser.Term.tuple then #[t[1][0]] ++ t[1][2].getSepArgs else #[t]
    | none => #[]
  mkNode dpProp #[mkNode dpTerm #[mkNode ``minimalityTerm #[mkAtomFrom said "minimality", mkNullNode about], mkNullNode]]

/-- Read a clause as the move that it makes. -/
def readMove? (env : Environment) (clause : Syntax) : Option (Move Syntax SaidReason) := do
  let move ← moveOfKind? env clause.getKind
  let slots := slotsOf clause
  let slot (name : Name) : Option Syntax := (slots.find? name).map (·[0])
  let facts := (slot `facts).elim #[] extractFactList
  let reason : SaidReason := {
    given? := slot `reason
    notes := (slot `notes).elim #[] (·.getArgs) }
  match move with
  | ``Move.introduce =>
    if let some fact := slot `claim then return .introduce #[.fact fact]
    if let some phrase := slot `described then
      if let some kind := slots.find? `description then
        return .introduce #[.described #[] (phraseWithKind phrase kind[1])]
      return .introduce #[(plainIntro? phrase).getD (.described #[] phrase)]
    let names := extractVarList (← slot `objects)
    -- "Let m and n be three integers." is no sentence.
    guard <| [("two", 2), ("three", 3), ("four", 4)].all fun (word, n) =>
      n == names.size || (clause.find? fun s => s.isAtom && s.getAtomVal.trimAscii == word).isNone
    return .introduce #[.described (names.map (·.raw)) (← slots.find? `description)[1]]
  | ``Move.claim =>
    let facts := (slot `sources).elim #[] extractFactList ++ facts
    -- "Symmetry gives R b a" is "R b a by symmetry".
    let reason := match slot `property with
      | some name =>
        let word := mkIdentFrom name (Name.mkSimple name.getId.toString.decapitalize)
        { reason with given? := some (mkNode ``drBy #[mkNullNode, mkAtomFrom name "by ", mkNullNode, mkNullNode #[word]]) }
      | none => reason
    return .claim #[withObjectsOfClaim (← slot `claim)] facts reason .plain false
  | ``Move.calculate =>
    let chain ← slot `calculation
    -- What the sentence gives is for the links that do not say why they hold.
    let links := (chain.getArgs.extract 1 chain.getNumArgs).map fun link =>
      { claim := link[0], right := link[0][2]
        facts
        -- "a = b = c by arithmetic" says why each of them holds that does not say so itself.
        reason := { notes := link[1].getArgs, given? := if link[1].getNumArgs == 0 then slot `reason else none } }
    return .calculate chain[0] links
  | ``Move.apply =>
    let terms ← slot `terms
    let terms := if terms.getNumArgs == 3 && terms[0].isAtom then terms[1] else terms
    return .apply terms.getSepArgs (← slot `claim) reason
  | ``Move.reduce =>
    -- "It suffices to find an x such that P"
    if let some phrase := slot `described then
      let there := mkNullNode #[mkAtom "there", mkAtom "is", mkAtom "a"]
      return .reduce (mkNode dpProp #[mkNode dpExists #[there, mainPhrase phrase]]) reason facts
    return .reduce (← slot `goal) reason facts
  -- "We derive a contradiction" has no slot for its goal.
  | ``Move.prove => return .prove ((slot `goal <|> slot `relation).getD (mkIdent ``False) |> withObjectsOfClaim) reason
  | ``Move.split => return .split #[] (if (slot `parts).isNone then .directions else .parts) reason
  | ``Move.cases =>
    let count := (slot `count).bind fun n => caseCountOfWord? (n.reprint.getD "").trimAscii.toString
    if !facts.isEmpty then return .cases (some (anyOf facts)) (count <|> some facts.size)
    return .cases (slot `claim <|> slot `about) count
  | ``Move.case =>
    let objects := (slot `objects).elim #[] extractVarList
    let facts := (slot `claim).elim facts extractFactList
    if objects.isEmpty then if let #[fact] := facts then if let some (facts, names) := factsAboutSome? fact then
      return .case facts names
    return .case facts (objects.map (·.getId.eraseMacroScopes))
  | ``Move.obtain =>
    let sources := (slot `sources).elim #[] extractFactList
    if let some claim := slot `claim then
      -- "Write m = 2 * a and n = 2 * b with a, b ∈ ℤ"
      let claim := match slots.find? `described with
        | some phrase => mkNode dpProp #[mkNode dpFor #[mainReading claim,
            mkNullNode #[mkAtomFrom phrase "for", mkAtomFrom phrase "some"], mkNullNode #[mainPhrase phrase[0]]]]
        | none => claim
      -- "Write b = 2 * y, where y is a positive integer"
      if !facts.isEmpty then return .obtain #[] (#[claim] ++ facts) sources reason
      -- "Write n = 2 * k" names what is new in it.
      let some (facts, names) := factsAboutSome? claim | return .obtain #[] #[claim] sources reason
      return .obtain (names.map (mkIdent ·)) facts sources reason
    -- A phrase such as "an even integer n" names the objects itself.
    if let some phrase := slot `described then
      let (objects, facts) := (plainObject? phrase).getD (#[], #[phrase])
      return .obtain objects facts sources reason
    let objects := (slot `object).toArray ++
      (slot `objects).elim #[] (extractVarList · |>.map (·.raw))
    return .obtain objects facts sources reason
  | ``Move.witness =>
    -- "The integer 3 is a counterexample"
    let ofKind (value : Syntax) := (slot `kind).elim value fun noun => called noun[0] ⟨value⟩
    if let some value := slot `value then return .witness #[mkIdent .anonymous] #[ofKind value] false facts
    let (objects, values) ← valuesOf (← slot `values)
    return .witness objects (values.map ofKind) (slot `works).isSome facts
  | ``Move.define =>
    if let some value := slot `itsValue then return .define #[← slot `object] #[mainReading value]
    let (objects, values) ← valuesOf (← slot `values)
    return .define objects values
  | ``Move.sameCase => return .sameCase (← slot `claim)
  | ``Move.suppose => return .suppose (← slot `claim)
  | ``Move.contradiction =>
    if let some said := slots.find? `minimality then return .contradiction #[minimalityOf said] reason
    return .contradiction facts reason
  | ``Move.contrapose => return .contrapose (slot `goal)
  | ``Move.induct => return .induct (slot `about) (slots.contains `strong)
  | ``Move.inductionCase =>
    return .inductionCase (slots.contains `inductive) (slots.contains `closes)
  | ``Move.supposeFor => return .supposeFor (← slot `object)
  | ``Move.wlog =>
    -- "Choose one with a + b + c minimal", "Let n be the smallest counterexample"
    if (slots.find? `minimal).isSome then
      let measure ← slot `measure <|> slot `object
      let word := ((slots.find? `solution).bind (·.find? (·.isAtom))).getD (mkAtomFrom measure "")
      let numbers := (slots.find? `tuple).elim #[] (·[1].getSepArgs)
      let chosen := mkNode ``smallestTerm #[word, measure, mkNullNode numbers]
      return .wlog (mkNode dpProp #[mkNode dpTerm #[chosen, mkNullNode]])
    return .wlog (← slot `claim)
  | ``Move.done => return .done
  | ``Move.omit => return .omit
  | _ => none

end Distill.English
