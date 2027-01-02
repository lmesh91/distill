import Distill.Core.Registry
import Distill.Core.UsualInstances

/-!
# Concepts: nouns, adjectives and verbs

A library says once how each of its concepts is said, and both directions of Distill use that:

```lean
distill noun Set "set[ of {α}]"
distill noun "subset of {B}" (A : Set α) := A ⊆ B
distill adjective Function.Injective "injective"
distill phrase Dvd.dvd "{1} divides {2}"
```

A *form* is words and slots. A slot is the name of a parameter, or the position of an explicit one.
Words in `[...]` can be left out. The parameter that no slot mentions is the *subject*: the thing
that is a subset of `B`, or is injective.

What a concept becomes in Lean depends on its meaning (`Sense`): a set is an object of the type
`Set α`, a group is a type with an instance of `Group`, and a subset of `B` is an object with a
property. `Distill.English.Grammar` has the grammar of the sentences, and `Distill.Core.Sentences`
puts Lean in the same words.

Forms are found by their words, one after another, so reading does not slow down as libraries grow.
They add no tokens to Lean, so `set` or `even` can still be the name of a variable.
-/

namespace Distill.Core

open Lean Meta Elab Command Term

/-! ## What is stored -/

/-- How a concept is used in a sentence. -/
inductive WordClass where
  /-- "X is a …" -/
  | noun
  /-- "X is …" -/
  | adjective
  /-- "X divides Y" -/
  | verb
  /-- "the square of X", which is an object -/
  | operation
  deriving Inhabited, Repr, BEq, Hashable

/-- What a concept says about its subject. -/
inductive Sense where
  /-- It is the type of the subject: `X : Set α`. -/
  | type
  /-- It is a property of a type: `[Group X]`. -/
  | ofType
  /-- It is a property of an object: `Injective f`. -/
  | property
  /-- It is an object: `square n`. -/
  | value
  deriving Inhabited, Repr, BEq

inductive FormPart where
  | word (s : String)
  | slot (param : Name)
  deriving Inhabited, Repr, BEq

/-- A concept with one way to say it. -/
structure Concept where
  id : Name
  wordClass : WordClass
  sense : Sense
  /-- The definition that it is about, if it is one. -/
  decl? : Option Name
  /-- What it means, as a function of its parameters. -/
  value : Expr
  levelParams : List Name
  /-- What it is said of. There are two in "A and B are disjoint", and none for a type. -/
  subjects : Array Name := #[]
  /-- These words leave out something that the reader finds in the context: "the image of A", if there is only
  one function. They are read, but never written. -/
  leavesOut : Bool := false
  /-- It is a type with one parameter for another type that the words do not mention: "set". -/
  isOpen : Bool := false
  /-- It is about a certain kind of a relation, such as "b is an upper bound of A" for `b ∈ upperBounds A`.
  Then the words say more than the notation of the relation does. -/
  isSpecific : Bool := false
  /-- Without the subject, an article or "is": `subset of {B}`, `injective`, `divides {b}`. -/
  singular : Array FormPart
  plural : Array FormPart
  /-- What the author says about it. -/
  doc? : Option String := none
  deriving Inhabited

/-- Left at the words of a concept that was read, for showing what they mean. -/
structure ConceptUse where
  id : Name
  deriving Inhabited, TypeName

/-- Left where a concept that is not about a definition gets its words. -/
structure ConceptMade where
  id : Name
  deriving Inhabited, TypeName

/-- What has been read of a form so far. -/
structure FormNode where
  /-- The concepts whose form ends here, and whether it is in the plural. -/
  done : Array (Name × Bool) := #[]
  /-- The object can be named here: "a subset B of A". -/
  afterHead : Bool := false
  deriving Inhabited

structure ConceptState where
  byId : Std.HashMap Name Concept := {}
  byHead : Std.HashMap Name (Array Name) := {}
  /-- What each beginning of a form can lead to. -/
  nodes : Std.HashMap String FormNode := {}
  /-- Words that can come after a formula, so the formula may end before them. -/
  followers : Std.HashSet String := {}
  /-- The first word of each form and all of its words, for suggestions. -/
  starts : Std.HashMap WordClass (Array (String × String)) := {}
  deriving Inhabited

/-! ## Words -/

/-- Words that end the head of a noun: the plural of "subset of" is "subsets of". -/
def prepositions : Array String :=
  #["of", "from", "to", "in", "on", "at", "over", "under", "with", "between", "by", "for", "modulo"]

/-- Words worth pointing at: not the "to" in "function from A to B". -/
def areTelling (words : List String) : Bool := words.any (!prepositions.contains ·)

def pluralize (word : String) : String :=
  let endsIn (s : List String) := s.any (word.endsWith ·)
  if endsIn ["series", "species"] then word
  else if endsIn ["matrix", "vertex", "index"] then (word.dropEnd 2).toString ++ "ices"
  else if endsIn ["s", "x", "z", "ch", "sh"] then word ++ "es"
  else if word.endsWith "y" && !endsIn ["ay", "ey", "iy", "oy", "uy"] then
    (word.dropEnd 1).toString ++ "ies"
  else word ++ "s"

/-- The verb without its third person: "divide" for "divides". -/
def baseVerb (verb : String) : String :=
  let endsIn (s : List String) := s.any (verb.endsWith ·)
  let drop (n : Nat) := (verb.dropEnd n).toString
  if verb == "has" then "have"
  else if verb.endsWith "ies" then drop 3 ++ "y"
  else if endsIn ["sses", "shes", "ches", "xes", "zes", "oes"] then drop 2
  else if verb.endsWith "s" then drop 1
  else verb

/-- "dividing" for "divide" -/
def gerund (base : String) : String :=
  let drop (n : Nat) := (base.dropEnd n).toString
  if base.endsWith "ie" then drop 2 ++ "ying"
  else if base.endsWith "e" && !["ee", "ye", "oe"].any (base.endsWith ·) && base != "be" then drop 1 ++ "ing"
  else base ++ "ing"

def indefiniteArticle (word : String) : String :=
  if ["a", "e", "i", "o", "u"].any (word.toLower.startsWith ·) &&
      !["uni", "use", "eu", "one"].any (word.toLower.startsWith ·) || ["hour", "hono", "hones", "heir"].any (word.toLower.startsWith ·) ||
      word.startsWith "unin" || word.startsWith "unim" then "an" else "a"

/-- Where a noun is in its plural: at its last word before a preposition or a slot. -/
def headOf (form : Array FormPart) : Nat :=
  let isEnd : FormPart → Bool
    | .slot _ => true
    | .word w => prepositions.contains w
  ((form.findIdx? isEnd).getD form.size) - 1

private def step (key : String) : FormPart → String
  | .word w => s!"{key} {w}"
  | .slot _ => key ++ " {}"

/-- The key of a class of words before anything is read. -/
def WordClass.key : WordClass → String
  | .noun => "noun"
  | .adjective => "adjective"
  | .verb => "verb"
  | .operation => "operation"

/-- The key after one more word. -/
def nextWord (key word : String) : String := s!"{key} {word}"

/-- The key after a slot. -/
def nextSlot (key : String) : String := key ++ " {}"

/-- The words of a concept, with "…" for what fills its slots: "subset of …". -/
def Concept.wordsAndSlots (c : Concept) : String :=
  " ".intercalate (c.singular.toList.map fun
    | FormPart.word w => w
    | .slot _ => "…")

private def ConceptState.addForm (st : ConceptState) (c : Concept) (form : Array FormPart)
    (isPlural : Bool) : ConceptState := Id.run do
  let head := headOf form
  let mut st := st
  let mut key := c.wordClass.key
  for part in form, i in [0:form.size] do
    if let .word w := part then
      let afterSlot := c.wordClass == .verb && i == 0 ||
        (i > 0 && form[i - 1]! matches .slot _)
      if afterSlot then st := { st with followers := st.followers.insert w }
    key := step key part
    let isHead := c.wordClass == .noun && i == head
    let extend (n? : Option FormNode) : Option FormNode :=
      let n := n?.getD {}
      some { n with afterHead := n.afterHead || isHead }
    st := { st with nodes := st.nodes.alter key extend }
  let finish (n : FormNode) : FormNode :=
    if n.done.any (·.1 == c.id) then n else { n with done := n.done.push (c.id, isPlural) }
  return { st with nodes := st.nodes.modify key finish }

/-- What the expressions that a concept can match have at their head. -/
def headKey (e : Expr) : Name :=
  match e.getAppFn.consumeMData with
  | .const c _ => c
  | .sort _ => `«sort»
  | .forallE .. => `«forall»
  | _ => .anonymous

/-- The head of what a concept means, under its parameters. -/
def valueHead : Expr → Name
  | .lam _ _ b _ => valueHead b
  | e => headKey e

initialize conceptExt : SimpleScopedEnvExtension Concept ConceptState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st c =>
      let st := { st with
        byId := st.byId.insert c.id c
        byHead := if c.leavesOut then st.byHead else st.byHead.alter (valueHead c.value) fun ids? =>
          let ids := ids?.getD #[]
          some (if ids.contains c.id then ids else ids.push c.id)
        starts := match c.singular[0]? with
          | some (FormPart.word w) => st.starts.alter c.wordClass fun ws? =>
            some ((ws?.getD #[]).push (w, c.wordsAndSlots))
          | _ => st.starts }
      let st := st.addForm c c.singular false
      let st := if c.plural == c.singular then st else st.addForm c c.plural true
      -- "a prime p dividing n" is said as "a prime p less than n" is.
      match c.wordClass, (c.plural[0]? : Option FormPart) with
      | .verb, some (.word base) =>
        st.addForm { c with wordClass := .adjective } (c.plural.set! 0 (.word (gerund base))) false
      | _, _ => st
  }

def getConcepts (env : Environment) : ConceptState := conceptExt.getState env

/-- Whether `word` is the last word in the name of a kind of objects: "number" in "natural number". -/
def endsNoun (env : Environment) (word : String) : Bool :=
  (getConcepts env).byId.any fun _ c => c.wordClass == .noun &&
    ((c.singular.takeWhile (· matches .word _)).back?.any (· == .word word))

/-- The concepts that are said with the words and slots in `key`. What this file names comes before
what it imports. -/
def conceptsSaid (env : Environment) (key : String) : Array Concept :=
  let st := getConcepts env
  (((st.nodes[key]?).elim #[] (·.done)).filterMap fun (id, _) => st.byId[id]?)

/-! ## Names that are words

An author of Lean who writes `class Field` or `structure Point` has said what these are called. So "field" and "point" are words for them,
if nobody has given that word to something else. Nothing is stored for that: a name is looked up when a word is not known, and the other
way around. -/

/-- "partially ordered set" for `PartiallyOrderedSet` and `partially_ordered_set`, and "ring" for a class `IsRing` -/
def wordsOfName (name : Name) : String :=
  -- A word ends before a capital letter, and "HTTP" in `HTTPServer` is one word, which is written as it is.
  let rec split : List Char → String → List String
    | [], word => [word]
    | '_' :: rest, word => word :: split rest ""
    | c :: rest, word =>
      let isStart := c.isUpper && !word.isEmpty && (!word.back.isUpper || rest.head?.any (·.isLower))
      if isStart then word :: split rest c.toString else split rest (word.push c)
  let words := (split name.getString!.toList "").map fun w => if w.length > 1 && w.all (!·.isLower) then w else w.toLower
  " ".intercalate <| if words.length > 1 && words.head? == some "is" then words.drop 1 else words

/-- The concept that the name of `decl` gives, for a type without parameters or a class of structures on a type. -/
def conceptOfName? (env : Environment) (decl : Name) : Option Concept := do
  let .inductInfo info ← definedAs? env decl | none
  guard <| !isOfLibrary env decl && !decl.isInternal && !decl.hasMacroScopes && (decl matches .str ..)
  let st := getConcepts env
  guard <| ((st.byHead.getD decl #[]).filterMap st.byId.get?).isEmpty
  let words := (wordsOfName decl).splitOn " "
  -- `S` is a letter, and no word.
  guard <| (words.any (·.length > 2)) && words.all fun w => !w.isEmpty && w.front.isAlpha
  -- "integer a" is an integer that is called `a`, also if there is an `IntegerA`.
  guard <| (words.getLast?.any (·.length > 1))
  let singular := words.toArray.map FormPart.word
  let key := words.foldl nextWord WordClass.noun.key
  guard <| ((st.nodes[key]?).elim #[] (·.done)).isEmpty
  let plural := singular.modify (singular.size - 1) fun | .word w => .word (pluralize w) | p => p
  let concept : Concept := { id := decl, wordClass := .noun, sense := .type, decl? := decl, singular, plural
                             value := .const decl (info.levelParams.map .param), levelParams := info.levelParams }
  match info.type with
  | .sort l => if l.isZero then none else some concept
  | .forallE x (.sort l) rest .default =>
    guard <| isClass env decl && !l.isZero && onlyInstances rest
    some { concept with sense := .ofType, subjects := #[x] }
  | _ => none
where onlyInstances : Expr → Bool
  | .forallE _ _ b .instImplicit => onlyInstances b
  | .sort _ => true
  | _ => false

/-- The words for `name`, for a definition that is written like one in a textbook: the ones that somebody has given to it, or else its name.
Nothing if these words mean something else already. "The natural numbers are defined inductively by …" would be about `Nat` for a reader. -/
def wordsFor? (env : Environment) (name : Name) : Option String :=
  match findByDecl? env name with
  | some entry => entry.phrase
  | none => do
    let words := wordsOfName name
    guard <| (words.splitOn " ").any (·.length > 2)
    guard <| (((getConcepts env).nodes[(words.splitOn " ").foldl nextWord WordClass.noun.key]?).elim #[] (·.done)).isEmpty
    return words

def conceptById? (env : Environment) (id : Name) : Option Concept :=
  (getConcepts env).byId.get? id <|> conceptOfName? env id

/-- Where a name is looked for: in the namespaces around it, the innermost first, and then in what is open. -/
def wordNamespaces (current : Name) (opened : List OpenDecl) : List (List Name) :=
  let rec inside : Name → List Name
    | .anonymous => []
    | .str p s => .str p s :: inside p
    | .num p n => .num p n :: inside p
  (inside current).map ([·]) ++ [.anonymous :: opened.filterMap fun | .simple ns _ => some ns | _ => none]

/-- The names that `words` are made of, and whether they are said in the plural. Several names mean that the word is ambiguous. As in Lean,
what an inner namespace has hides what is further out. -/
def namesOfWords (env : Environment) (namespaces : List (List Name)) (words : List String) : Array (Name × Bool) := Id.run do
  let some last := words.getLast? | return #[]
  -- What has this plural
  let drop (n : Nat) := (last.dropEnd n).toString
  let singulars := ([drop 1, drop 2, drop 3 ++ "y", drop 4 ++ "ex", drop 4 ++ "ix"]).filter fun w => !w.isEmpty && pluralize w == last
  for level in namespaces do
    let mut found := #[]
    for (last, isPlural) in (last, false) :: singulars.map (·, true) do
      let words := words.dropLast ++ [last]
      let camel := String.join (words.map String.capitalize)
      for name in [camel, "Is" ++ camel, "_".intercalate words, "_".intercalate (words.map String.capitalize)].eraseDups do
        for ns in level do
          let decl := ns ++ .mkSimple name
          let some c := conceptOfName? env decl | continue
          if c.singular == words.toArray.map FormPart.word && !found.any (·.1 == decl) then found := found.push (decl, isPlural)
    unless found.isEmpty do return found
  return #[]

/-- Whether a concept was named in this file. -/
def Concept.isLocal (env : Environment) (c : Concept) : Bool :=
  c.decl?.any fun d => (env.getModuleIdxFor? d).isNone

/-- What a concept is about, however it is said: "congruent" for "congruent to r modulo b" and for "{m} and {n} are congruent modulo b", and "even"
for "even number". -/
private def Concept.telling (c : Concept) : List String :=
  let isLink (w : String) : Bool := !w.any Char.isAlpha || ["a", "an", "the", "and", "is", "are", "be", "has", "have", "each", "other", "to", "with", "modulo", "mod",
    "from", "by", "of", "as", "in", "on", "number", "integer"].contains w
  c.singular.toList.filterMap fun
    | .word w => if isLink w.toLower then none else some w.toLower
    | .slot _ => none

/-- The declaration that `c` is only another name for: `Congruent` for "congruent to b modulo n", and nothing for "positive", which is `0 < n`. -/
private def Concept.named? (c : Concept) : Option Name :=
  let body := c.value.getLambdaBody
  if body.getAppArgs.all (·.isBVar) then body.getAppFn.constName? else none

/-- A document that defines "congruent" has one meaning for it, and `theirs` is the same word with the meaning that a library gives it: in another form, or for
other objects. Nobody would see that these are two. Returns what the document defines. -/
def ownMeaning? (env : Environment) (theirs : Concept) : Option Concept := do
  guard <| theirs.sense != .type && !theirs.isLocal env && !theirs.telling.isEmpty
  let st := getConcepts env
  (declaredHere env).findSome? fun d => ((st.byHead.getD d #[]).filterMap st.byId.get?).find? fun mine =>
    mine.sense != .type && mine.decl? == some d && mine.telling == theirs.telling &&
      -- A definition can say itself that it is the same.
      !(((definedAs? env d).bind (·.value?)).any fun v =>
        let body := v.getLambdaBody
        body.getAppArgs.all (·.isBVar) && body.getAppFn.isConst && body.getAppFn.constName? == theirs.named?)

/-- The words that a constant of a library, such as the one behind the sign `≡`, has there. The signs of Lean itself are no words: every reader knows `=`,
`<`, `⊆` and `*`, also if a document says what a "square" is or when two of its objects are "equivalent". These are declared with Lean, or they are operations of a
class. -/
def wordsOfSign (env : Environment) (c : Name) : Array Concept :=
  let isOfLean := match env.getModuleIdxFor? c with
    | none => true
    | some i => (env.header.moduleNames[i.toNat]?).any fun m => [`Init, `Std, `Lean].contains m.getRoot
  if isOfLean || env.isProjectionFn c then #[] else
    let st := getConcepts env
    ((st.byHead.getD c #[]).filterMap st.byId.get?).filter (·.named? == some c)

/-- What a concept is called, without what fills its slots: "upper bound" for "upper bound of S". -/
def Concept.words (c : Concept) : String :=
  let words := c.singular.toList.filterMap fun
    | FormPart.word w => some w
    | .slot _ => none
  let name := (words.reverse.dropWhile (prepositions.contains ·)).reverse
  " ".intercalate (if name.isEmpty then words else name)

/-- The registered forms whose first word is spelled most like `word`. -/
def similarWords (env : Environment) (classes : List WordClass) (word : String) : Array String :=
  Id.run do
    if word.length < 2 then return #[]
    let limit := if word.length ≤ 4 then 1 else 2
    let mut found : Array (Nat × String) := #[]
    let candidates := classes.toArray.flatMap fun c => (getConcepts env).starts.getD c #[]
    for (w, form) in candidates do
      if found.any (·.2 == form) then continue
      -- `editDistance` goes through both words, so first compare what is quick.
      if w.length + limit < word.length || word.length + limit < w.length then continue
      if let some d := Lean.EditDistance.levenshtein word w limit then found := found.push (d, form)
    return (found.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).map (·.2) |>.take 3

/-! ## Reading a form -/

/-- Split `"set[ of {α}]"` into the forms it stands for: `set of {α}` and `set`. -/
private partial def expandOptional (s : String) : Except String (List String) := do
  match s.splitOn "[" with
  | [_] => if s.contains ']' then throw "']' without '['" else return [s]
  | first :: rest =>
    let rest := "[".intercalate rest
    match rest.splitOn "]" with
    | [_] => throw "'[' without ']'"
    | inside :: after =>
      let after ← expandOptional ("]".intercalate after)
      return after.map (first ++ inside ++ ·) ++ after.map (first ++ ·)
    | [] => return []
  | [] => return []

private def readForm (s : String) : Except String (Array FormPart) := do
  let mut parts := #[]
  for piece in s.split Char.isWhitespace do
    let piece := piece.toString
    if piece.isEmpty then continue
    -- In "{a}, {b}, and {c} are coprime", the commas are those of any list.
    let piece := if piece.startsWith "{" && piece.endsWith "}," then (piece.dropEnd 1).toString else piece
    if piece.startsWith "{" && piece.endsWith "}" then
      parts := parts.push (.slot ((piece.drop 1).dropEnd 1).toString.toName)
    else if piece.all fun c => c.isAlphanum || c == '-' || c == '\'' || c == '_' || c.val > 127 then
      parts := parts.push (.word piece)
    else throw s!"'{piece}' is not a word or a slot such as \{x}"
  return parts

/-- A sentence such as `{a} divides {b}` as a verb, an adjective or a noun with its subjects. -/
private def readSentence (parts : Array FormPart) :
    Except String (WordClass × Array Name × Array FormPart) := do
  let rest (n : Nat) := parts.extract n parts.size
  -- "{a} {b} and {c} form a triangle": the commas are not written here.
  let listed := parts.takeWhile (· matches .slot _)
  let isList := listed.size > 1 && parts[listed.size]? == some (.word "and") && parts[listed.size + 1]? matches some (.slot _)
  if isList then
    let subjects := (listed.push parts[listed.size + 1]!).filterMap fun | .slot x => some x | _ => none
    let start := subjects.size + 1
    if parts[start]? == some (.word "are") && parts.size > start + 1 then return (.adjective, subjects, rest (start + 1))
    if parts[start]? matches some (.word _) then return (.verb, subjects, rest start)
  match parts.toList with
  | .slot x :: .word "is" :: .word "a" :: _ :: _ | .slot x :: .word "is" :: .word "an" :: _ :: _ =>
    return (.noun, #[x], rest 3)
  | .slot x :: .word "is" :: _ :: _ => return (.adjective, #[x], rest 2)
  | .slot x :: .word "and" :: .slot y :: .word "are" :: _ :: _ => return (.adjective, #[x, y], rest 4)
  | .slot x :: .word _ :: _ => return (.verb, #[x], rest 1)
  | _ => throw "a sentence starts with a slot and a verb, as in \"{a} divides {b}\" or \"{f} is injective\""

/-! ## Registering -/

/-- The parameters of a concept: names, types and binders. -/
private def withParams (value : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let type ← inferType value
  forallTelescope type fun xs _ => do k xs ((mkAppN value xs).headBeta)

/-- Say what each slot is about: `{1}` is the first explicit parameter. -/
private def resolveSlots (xs : Array Expr) (names : Array Name) : MetaM (Array Name) := do
  let decls ← xs.mapM (·.fvarId!.getDecl)
  let explicit := decls.filter (·.binderInfo.isExplicit)
  names.mapM fun n => do
    if let some i := n.toString.toNat? then
      let some d := explicit[i - 1]? | throwError "there is no explicit argument {i}"
      return d.userName
    let some d := decls.find? (·.userName.eraseMacroScopes == n)
      | throwError "'\{{n}}' is not a parameter. The parameters are {(decls.map (·.userName.eraseMacroScopes)).toList}"
    return d.userName

/-- Add the words `form` for `value`. `sentence` if the form includes its subject and verb. -/
def registerConcept (wordClass? : Option WordClass) (form : String) (decl? : Option Name)
    (value : Expr) (levelParams : List Name) (plural? : Option String := none)
    (doc? : Option String := none) : MetaM Unit := do
  let ofExcept {α} : Except String α → MetaM α
    | .ok a => return a
    | .error e => throwError e
  let plurals ← plural?.elim (pure []) (ofExcept ∘ expandOptional)
  let forms ← ofExcept (expandOptional form)
  for (form, i) in forms.zipIdx do
    let parts ← ofExcept (readForm form)
    let (wordClass, subjects, said) ← match wordClass? with
      | some c => pure (c, #[], parts)
      | none => ofExcept (readSentence parts)
    if !(said[0]? matches some (FormPart.word _)) then throwError "'{form}' must start with a word"
    let concept ← withParams value fun xs body => do
      let slots := said.filterMap fun | .slot n => some n | _ => none
      let resolved ← resolveSlots xs slots
      -- An operation can give a function, such as `g ∘ f`. What that is applied to is no parameter.
      let names ← xs.mapM (·.fvarId!.getUserName)
      let count := if wordClass != .operation then xs.size else
        match (Array.range xs.size).reverse.find? fun i => resolved.contains names[i]! with
        | some last => last + 1
        | none => xs.size
      let body := (← mkLambdaFVars (xs.extract count xs.size) body).eta
      let xs := xs.extract 0 count
      let mut subjects ← resolveSlots xs subjects
      let decls ← xs.mapM (·.fvarId!.getDecl)
      -- "b is positive" is no object that the words have to name. Whoever uses them has to know it.
      let conditions ← decls.filterMapM fun d => return if ← isProp d.type then some d.userName else none
      let isCondition (d : LocalDecl) := conditions.contains d.userName
      let said := said.map fun
        | FormPart.slot n => .slot ((slots.zip resolved).findSome? (fun (a, b) => if a == n then some b else none)).get!
        | w => w
      let isType ← do
        let type ← whnf (← inferType body)
        pure (type.isSort && !type.isProp && !(← isClassApp body))
      if wordClass == .operation && (← isProp body) then
        throwError "this is a proposition. Use `distill phrase` for it"
      if isType && wordClass != .noun then throwError "a type is named by a noun"
      if !isType && subjects.isEmpty && wordClass != .operation then
        let free := decls.filter fun d => !resolved.contains d.userName && !isCondition d
        let some subject := (free.find? (·.binderInfo.isExplicit)) <|> free.back?
          | throwError "nothing is left for what '{form}' is said of. Leave one parameter out of the slots"
        subjects := #[subject.userName]
      -- "image of A[ under f]" can leave out `f`.
      let isSaidElsewhere (x : Name) : Bool := wordClass == .operation &&
        forms.any fun f => (f.splitOn s!"\{{x.eraseMacroScopes}}").length > 1
      let mut leavesOut := false
      for d in decls do
        if isSaidElsewhere d.userName && !resolved.contains d.userName then leavesOut := true; continue
        if d.binderInfo.isExplicit && !isCondition d && !isType && !(subjects ++ resolved).contains d.userName then
          throwError "'{form}' does not say what '{d.userName.eraseMacroScopes}' is. Add a slot for it"
      let sense ← match subjects[0]? with
        | none => pure (if wordClass == .operation then Sense.value else .type)
        | some s =>
          let some d := decls.find? (·.userName == s) | unreachable!
          pure (if d.type.isSort && !d.type.isProp then .ofType else .property)
      let plural ← match plurals[i]? with
        | some p => do
          let ps ← ofExcept (readForm p)
          -- Slots are the same as in the singular.
          let mut slotNames := resolved.toList
          let mut out := #[]
          for part in ps do
            match part, slotNames with
            | .slot _, n :: rest => out := out.push (.slot n); slotNames := rest
            | .slot _, [] => throwError "the plural has more slots than the singular"
            | w, _ => out := out.push w
          pure out
        | none => pure (inflect wordClass said (isOfSeveral := subjects.size > 1))
      let id := (decl?.getD (← getCurrNamespace)) ++
        .mkSimple s!"{wordClass.key} {form}" ++ .num .anonymous (hash value).toNat
      let isOpen := sense == .type &&
        (decls.filter fun d => d.type.isSort && !d.type.isProp && !resolved.contains d.userName).size == 1
      let info := (← getFunInfoNArgs body.getAppFn body.getAppNumArgs).paramInfo
      let isSpecific := (body.getAppArgs.zip info).any fun (a, p) => p.isExplicit && a.isApp && !a.isAppOf ``OfNat.ofNat
      return { id, wordClass, sense, decl?, isOpen, isSpecific, leavesOut, value, levelParams, subjects, singular := if wordClass == .verb && subjects.size > 1 then ofOne said else said, plural, doc? : Concept }
    conceptExt.add concept
    if decl?.isNone then
      pushInfoLeaf (.ofCustomInfo { stx := ← getRef, value := Dynamic.mk ({ id := concept.id } : ConceptMade) })
where
  isClassApp (e : Expr) : MetaM Bool := return (← isClass? e).isSome
  /-- Several objects "form a triangle". Nobody says "c forms a triangle", but the reader of sentences has to see that "a, b, and c form …" is not that. -/
  ofOne (form : Array FormPart) : Array FormPart := form.modify 0 fun
    | .word "have" => .word "has"
    | .word w => .word (if w.endsWith "s" || w.endsWith "sh" || w.endsWith "ch" || w.endsWith "x" then w ++ "es" else w ++ "s")
    | part => part
  inflect (wordClass : WordClass) (form : Array FormPart) (isOfSeveral : Bool) : Array FormPart :=
    let change (i : Nat) (f : String → String) := form.modify i fun
      | .word w => .word (f w)
      | p => p
    match wordClass with
    | .noun => change (headOf form) pluralize
    | .verb => if isOfSeveral then form else change 0 baseVerb
    | .adjective | .operation => form

/-- Add words for a declaration. -/
def registerConceptOf (wordClass? : Option WordClass) (form : String) (decl : Name)
    (plural? : Option String := none) (doc? : Option String := none) : MetaM Unit := do
  let info ← getConstInfo decl
  registerConcept wordClass? form (some decl) (.const decl (info.levelParams.map .param))
    info.levelParams plural? doc?
  -- So that "by the definition of injective" can be said too.
  if (findByDecl? (← getEnv) decl).isNone && info.isDefinition && !info.type.isSort then
    let isProperty ← forallTelescope info.type fun _ t => return t.isProp
    if isProperty then
      let concept? := (((getConcepts (← getEnv)).byHead.getD decl #[]).filterMap
        (getConcepts (← getEnv)).byId.get?)[0]?
      -- "The definition of form a triangle" is no name.
      if let some c := concept?.filter fun c => !(c.wordClass == .verb && c.subjects.size > 1) then registerDistillName decl c.words

/-- Name a declaration, as `registerDistillName` does. If it is a type, that is also a noun. -/
def registerName (decl : Name) (phrase : String) (kind? : Option ConceptKind := none) : CoreM Unit := do
  registerDistillName decl phrase (kind? := kind?)
  let isType ← MetaM.run' <| forallTelescope (← getConstVal decl).type fun xs t => do
    -- "a ring" for `class IsRing (R : Type)`. What a class such as `IsTrans α r` says of two things is a property.
    let explicit ← xs.filterM fun x => return (← x.fvarId!.getBinderInfo).isExplicit
    let isAboutOne := explicit.size == 1
    return t.isSort && (!t.isProp || isClass (← getEnv) decl && isAboutOne)
  if isType then MetaM.run' (registerConceptOf (some .noun) phrase decl)

/-- The concepts that a declaration has words for. -/
def conceptsFor (env : Environment) (decl : Name) : List Concept :=
  (getConcepts env).byId.toList.filterMap fun (_, c) => if c.decl? == some decl then some c else none

/-- The words in `env` that a definition has, whether they are about it or written for what it is applied to -/
def wordsGivenTo (env : Environment) (decl : Name) : Array String :=
  let st := getConcepts env
  (st.byHead.getD decl #[]).filterMap st.byId.get? |>.map (·.words)

private def severalSlots (xs : List Name) : String :=
  " ".intercalate (xs.dropLast.map fun x => s!"\{{x}}") ++ s!" and \{{xs.getLast?.getD .anonymous}}"

/-- The words of a concept as an attribute or a command writes them: `adjective "even"`. -/
def Concept.written (c : Concept) : String × String :=
  let form := " ".intercalate <| (if c.wordClass == .verb && c.subjects.size > 1 then c.plural else c.singular).toList.map fun
    | .word w => w
    | .slot n => s!"\{{n}}"
  match c.wordClass, c.subjects.toList with
  | .noun, _ => ("noun", form)
  | .operation, _ => ("operation", form)
  | .adjective, [x, y] => ("phrase", s!"\{{x}} and \{{y}} are {form}")
  | .adjective, x :: y :: z :: rest => ("phrase", s!"{severalSlots (x :: y :: z :: rest)} are {form}")
  | .adjective, _ => ("adjective", form)
  | .verb, x :: y :: rest => ("phrase", s!"{severalSlots (x :: y :: rest)} {form}")
  | .verb, xs => ("phrase", s!"\{{(xs[0]?).getD .anonymous}} {form}")

/-- The attributes that give a declaration its words, for showing it in Lean. -/
def conceptAttributes (env : Environment) (decl : Name) : List String :=
  let written := (conceptsFor env decl).map fun c =>
    let (keyword, form) := c.written
    s!"distill_{keyword} \"{form}\""
  written.mergeSort

/-! ## Commands and attributes -/

syntax conceptPlural := " with " &"plural " str

/-- `distill noun Set "set"`, or with what it means: `distill noun "subset of {B}" (A : Set α) := A ⊆ B`. -/
syntax (name := conceptCmd) (docComment)? "distill " (&"noun " <|> &"adjective " <|> &"operation " <|> &"phrase ")
  (ident)? str (conceptPlural)? (ppSpace bracketedBinder)* (" := " term)? : command

private def wordClassOf (keyword : String) : Option WordClass :=
  match keyword with
  | "noun" => some .noun
  | "adjective" => some .adjective
  | "operation" => some .operation
  | _ => none

/-- The parts of the command for `form` with that keyword. -/
def partsOfConcept (keyword form : String) : PartsOfWords := fun stx => do
  guard (stx.isOfKind ``conceptCmd && stx[0].isNone && stx[3].isNone && stx[5].isNone && !stx[7].isNone)
  guard ((stx[2].reprint.getD "").trimAscii.toString == keyword && stx[4].isStrLit? == some form)
  return (stx[6].getArgs, ⟨stx[7][1]⟩)

@[command_elab conceptCmd] def elabConceptCmd : CommandElab := fun stx => do
  let wordClass? := wordClassOf ((stx[2].reprint.getD "").trimAscii.toString)
  let some form := stx[4].isStrLit? | throwUnsupportedSyntax
  let plural? := stx[5][0][2].isStrLit?
  let doc? ← stx[0].getOptional?.mapM fun doc => getDocStringText ⟨doc⟩
  let doc? := doc?.map (·.trimAscii.toString)
  let binders := stx[6].getArgs
  withRef stx[4] do
  if stx[7].isNone then
    if stx[3].isNone then
      throwError "say what this means: name a definition before it, or add `(x : T) := …` after it"
    if !binders.isEmpty then throwErrorAt stx[6] "parameters need a meaning: add `:= …`"
    let decl ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[3][0])
    liftTermElabM (registerConceptOf wordClass? form decl plural? doc?)
  else
    if !stx[3].isNone then throwErrorAt stx[3] "leave out either the name or the meaning"
    let (value, levelParams) ← runTermElabM fun _ => withoutErrToSorry <|
      withAutoBoundImplicit <| elabBinders binders fun xs => do
        let body ← elabTerm stx[7][1] none
        synthesizeSyntheticMVarsNoPostponing
        let xs ← addAutoBoundImplicits xs none
        let value ← levelMVarToParam (← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars body)))
        return (value, (collectLevelParams {} value).params.toList)
    if value.hasExprMVar then throwErrorAt stx[7] "Distill cannot tell what this means"
    liftTermElabM (registerConcept wordClass? form none value levelParams plural? doc?)

/-- `@[distill_noun "set"]`: see `Distill.Core.Concepts`. -/
syntax (name := distillNounAttr) "distill_noun " str (conceptPlural)? : attr
/-- `@[distill_adjective "injective"]`: see `Distill.Core.Concepts`. -/
syntax (name := distillAdjectiveAttr) "distill_adjective " str : attr
/-- `@[distill_operation "square of {n}"]`: see `Distill.Core.Concepts`. -/
syntax (name := distillOperationAttr) "distill_operation " str : attr
/-- `@[distill_phrase "{a} divides {b}"]`: see `Distill.Core.Concepts`. -/
syntax (name := distillPhraseAttr) "distill_phrase " str : attr

private def addConceptAttr (wordClass? : Option WordClass) (decl : Name) (stx : Syntax) : AttrM Unit := do
  let some form := stx[1].isStrLit? | throwUnsupportedSyntax
  withRef stx[1] <| MetaM.run' <| registerConceptOf wordClass? form decl stx[2][0][2].isStrLit?

initialize registerBuiltinAttribute {
  name := `distillNounAttr
  descr := "Say what a kind of object is called in English."
  add := fun decl stx _ => addConceptAttr (some .noun) decl stx
}

initialize registerBuiltinAttribute {
  name := `distillAdjectiveAttr
  descr := "Say what a property is called in English."
  add := fun decl stx _ => addConceptAttr (some .adjective) decl stx
}

initialize registerBuiltinAttribute {
  name := `distillOperationAttr
  descr := "Say what an object that is made of others is called in English."
  add := fun decl stx _ => addConceptAttr (some .operation) decl stx
}

initialize registerBuiltinAttribute {
  name := `distillPhraseAttr
  descr := "Give a sentence that says what a proposition means."
  add := fun decl stx _ => addConceptAttr none decl stx
}

private def attrWordToString (stx : Syntax) : String :=
  let raw := stx.reprint.getD ""
  raw.trimAscii.toString

initialize registerBuiltinAttribute {
  name := `distillNameAttr
  descr := "Register an English mathematical name for a Lean definition, type, or theorem."
  add := fun declName stx _kind => do
    match stx with
    | `(attr| distill_name $words*) =>
      let parts := words.map (fun w => attrWordToString w.raw)
      let phrase := String.intercalate " " parts.toList
      registerName declName phrase
    | _ => throwError "invalid @[distill_name] attribute syntax"
}

/-! ## In Lean -/

open PrettyPrinter PrettyPrinter.Delaborator SubExpr in
/-- `congruent n 1 4`, without the proof that 4 is positive: Lean finds it again when it reads this, and it would print the proof as `⋯`, which it
cannot read. -/
@[delab app]
def delabWithoutFound : Delab := do
  let e ← getExpr
  let .const f _ := e.getAppFn | failure
  unless (getConcepts (← getEnv)).byHead.contains f do failure
  if ← getPPOption getPPExplicit then failure
  -- How many of the last arguments are proofs that Lean finds. An object that it fills in is a part of what is said.
  let mut type := (← getConstInfo f).type
  let mut count := 0
  for a in e.getAppArgs do
    let .forallE _ t b _ := type | failure
    count := if t.isAppOf ``autoParam && (← isProof a) then count + 1 else 0
    type := b
  if count == 0 then failure
  match ← delabApp with
  | `($f $args*) => if args.size > count then `($f $(args.extract 0 (args.size - count))*) else failure
  | _ => failure

end Distill.Core
