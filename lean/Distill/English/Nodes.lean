import Lean
import Distill.Core.Letters

/-!
# What a sentence says

`Grammar.lean` makes nodes of Lean's `Syntax`, so that a sentence can be a part of a file of Lean, with positions for each word. What stands where in a
node is written here, and nowhere else: whoever asks what a sentence says calls `Claim.of`, and gets one of a few cases with names for their parts.

"If P, then Q", "P implies Q" and "Q whenever P" are one case, and so are "for every x, P", "P for all x", and "every x is …". `Claim.parts` says what
holds at each part: which objects it is about, what is supposed there, and whether it is claimed. A function that goes through a sentence uses that, and
does not have to know the cases at all. If there is a new case, the compiler names every function that does.
-/

namespace Distill.English

open Lean

/-! ## Syntax kinds

The nodes that `Grammar.lean` makes. `Distill.English.PropElab` says what each one means. -/

/-- A proposition, as `choice` if it can be read in several ways. -/
def dpProp : SyntaxNodeKind := `Distill.English.dpProp
/-- `[formula, ["holds"]]` -/
def dpTerm : SyntaxNodeKind := `Distill.English.dpTerm
/-- `[P, words, Q, words, R]` -/
def dpAnd : SyntaxNodeKind := `Distill.English.dpAnd
def dpOr : SyntaxNodeKind := `Distill.English.dpOr
/-- `[P, words, Q]` -/
def dpImplies : SyntaxNodeKind := `Distill.English.dpImplies
def dpWhenever : SyntaxNodeKind := `Distill.English.dpWhenever
def dpIff : SyntaxNodeKind := `Distill.English.dpIff
/-- `["if", P, [",", "then"], Q]` -/
def dpIf : SyntaxNodeKind := `Distill.English.dpIf
/-- `[words, [described, words, described, …], P]` -/
def dpForEvery : SyntaxNodeKind := `Distill.English.dpForEvery
/-- `[words, described, words, described, …]`, where the last of the first words says how many. -/
def dpExists : SyntaxNodeKind := `Distill.English.dpExists
/-- `[words, P]` -/
def dpNot : SyntaxNodeKind := `Distill.English.dpNot
/-- `["neither", P, "nor", Q]` -/
def dpNeither : SyntaxNodeKind := `Distill.English.dpNeither
/-- `[words, P, words]`, which means the same as `P`: "either …", "( … )". -/
def dpSame : SyntaxNodeKind := `Distill.English.dpSame
/-- `[[X, words, Y, …], predicate]` -/
def dpSays : SyntaxNodeKind := `Distill.English.dpSays
/-- `[x]`, instead of the first words of `dpSame`: this can only be meant if `x` is known. -/
def dpKnown : SyntaxNodeKind := `Distill.English.dpKnown
/-- `[message]`: this reading makes no sense, for a reason that does not depend on types -/
def dpFailed : SyntaxNodeKind := `Distill.English.dpFailed
/-- `[message]`: why a sentence cannot be read, if no other reading makes sense -/
def dpProblem : SyntaxNodeKind := `Distill.English.dpProblem
/-- `[P, words, Q]`: "P unless Q" -/
def dpUnless : SyntaxNodeKind := `Distill.English.dpUnless
/-- `[P, words, [described, words, described, …]]`: "x < y for some y" -/
def dpFor : SyntaxNodeKind := `Distill.English.dpFor
/-- `[described]`, which says of objects with these names what kind they are: "x, y ∈ ℤ", or "x, y ∈ ℤ
are odd", which is "x, y ∈ ℤ that are odd". In the same way "f : A → B is injective" is "a function f : A → B that is injective". -/
def dpObjects : SyntaxNodeKind := `Distill.English.dpObjects
/-- `[words]`: "the previous two relations are true". The second to last word says how many. -/
def dpPrevious : SyntaxNodeKind := `Distill.English.dpPrevious
/-- `[described]` in a slot: "a set X" in "subsets of a set X", which introduces `X` as well. See `introducedInSlots`. -/
def objectInSlot : SyntaxNodeKind := `Distill.English.newInSlot
/-- `[words, described]`: "the set of even integers" -/
def setOfObjects : SyntaxNodeKind := `Distill.English.objectsAsSet
/-- `[word, described, predicate]` -/
def dpSaysOf : SyntaxNodeKind := `Distill.English.dpSaysOf

/-- `[["is", "not"], [adjective, words, adjective, …]]`. The words before an adjective can have a "not". -/
def dvAdjectives : SyntaxNodeKind := `Distill.English.dvAdjectives
/-- `[["is", "not", "a"], described]` -/
def dvNoun : SyntaxNodeKind := `Distill.English.dvNoun
/-- `[["has", "a"], described]`, where the noun is of the subject: "S has an upper bound" -/
def dvHas : SyntaxNodeKind := `Distill.English.dvHas
/-- Stands for the subject in `dvHas`, and for the object in "an integer that is even". -/
def theSubject : Name := `Distill.subject
/-- The sides of the equation that a sentence is about: "both sides are 0". -/
def leftSide : Name := `Distill.leftSide
def rightSide : Name := `Distill.rightSide
/-- The two cases of the last "P or Q": "the first is false". -/
def theFirst : Name := `Distill.theFirst
def theSecond : Name := `Distill.theSecond
/-- What is to be shown: "the statement is true". -/
def theGoal : Name := `Distill.theGoal
/-- The two objects that the sentence before was about: "their sum", "both are even". -/
def theirFirst : Name := `Distill.theirFirst
def theirSecond : Name := `Distill.theirSecond
/-- An object that a sentence talks about without naming it: "every element of A is in B". -/
def unnamed : Name := `Distill.unnamed
def otherUnnamed : Name := `Distill.otherUnnamed
/-- "it" in "since n is not even, it is odd": what the sentence was about before. -/
def theIt : Name := `Distill.it
/-- `["satisfies", P]`, which says `P` and mentions the subject by its name -/
def dvSatisfies : SyntaxNodeKind := `Distill.English.dvSatisfies
/-- `["the", noun, name]`, as the subject of a sentence -/
def dsThe : SyntaxNodeKind := `Distill.English.dsThe
/-- `[["does", "not"], verb]` -/
def dvVerb : SyntaxNodeKind := `Distill.English.dvVerb

/-- `[adjectives, [noun], names, [relation], more adjectives, [words, P]]`. `P` can also be a predicate. -/
def dnpDescribed : SyntaxNodeKind := `Distill.English.dnpDescribed

/-- The words of a concept, with a `dcSlot` for each slot. -/
def dcNoun : SyntaxNodeKind := `Distill.English.dcNoun
def dcAdjective : SyntaxNodeKind := `Distill.English.dcAdjective
def dcVerb : SyntaxNodeKind := `Distill.English.dcVerb
def dcOperation : SyntaxNodeKind := `Distill.English.dcOperation
/-- `[value, words, value, …]`, or `[[words], value, words, value, …]` as in "both A and B" -/
def dcSlot : SyntaxNodeKind := `Distill.English.dcSlot
/-- Names inside a noun: "a subset B of A". -/
def dcNames : SyntaxNodeKind := `Distill.English.dcNames
/-- Words that should be a concept but are not. -/
def dcUnknown : SyntaxNodeKind := `Distill.English.dcUnknown
/-- The declaration whose name the words before it are -/
def dcNamed : SyntaxNodeKind := `Distill.English.dcNamed

/-- Whether these words have one of `ws` in them. -/
def hasWord (words : Syntax) (ws : List String) : Bool :=
  -- At the beginning of a sentence, a word has a capital letter.
  (words.find? fun | .atom _ a => ws.contains a || ws.contains a.decapitalize | _ => false).isSome

/-- Whether a sentence or a part of it says "in both cases" or "either way", at its beginning or later. This is the only place that decides it. -/
def saysAllCases (words : Syntax) : Bool :=
  (words.find? fun s => (s.isOfKind `Distill.English.dlaWord || s.isOfKind `Distill.English.daWord) &&
    (hasWord s ["case", "cases"] || (hasWord s ["either"] && hasWord s ["way"]))).isSome

/-- Whether a sentence is the first one of its line -/
def startsLine (source : String) (sentence : Syntax) : Bool := match sentence.getPos? with
  | some p => ((String.Pos.Raw.extract source 0 p).splitOn "\n").getLast?.any (·.trimAscii.isEmpty)
  | none => false

/-- The items of a list `[x, words, y, words, z]`. -/
def listItems (stx : Syntax) : Array Syntax := Id.run do
  let mut items := #[]
  for a in stx.getArgs, i in [0:stx.getNumArgs] do if i % 2 == 0 then items := items.push a
  return items

/-- The names that a noun phrase gives to objects. -/
def namesOf (described : Syntax) : Array Name :=
  let inNoun := described[1][0].getArgs.filter (·.isOfKind dcNames) |>.flatMap listItems
  let related := if described[3].getNumArgs == 1 then (described[3][0].find? (·.isIdent)).toArray else #[]
  (inNoun ++ listItems described[2] ++ related).map (·.getId)

/-- "x, y ∈ ℤ" and "f : A → B" as the names in it. -/
def namesInRelation (described : Syntax) : Array Syntax :=
  let isTyped := described[3].getNumArgs == 2
  listItems described[2] ++ if isTyped then #[] else (described[3].getArgs.back?.bind (·.find? (·.isIdent))).toArray

/-- What stands in a noun phrase: "a nonempty subset A ⊆ ℤ of B that is finite such that P". -/
structure ObjectPhrase where
  adjectives : Array Syntax
  noun? : Option Syntax
  names : Array Syntax
  /-- `x ∈ A`, with the last name in it, or the type after a colon -/
  relation? : Option Syntax
  isTyped : Bool
  /-- "such that P", or a predicate after "that" -/
  condition? : Option Syntax

def ObjectPhrase.of (described : Syntax) : ObjectPhrase where
  adjectives := (described[0].getArgs ++ described[4].getArgs).filter fun a => a.isOfKind dcAdjective || a.isOfKind dcUnknown
  noun? := described[1].getArgs[0]?
  names := listItems described[2]
  relation? := described[3].getArgs.back?
  isTyped := described[3].getNumArgs == 2
  condition? := described[5].getArgs[1]?

/-- Whether the phrase says what kind of object this is, by a noun, a type or a relation. "For all n" does not. -/
def ObjectPhrase.saysKind (phrase : ObjectPhrase) : Bool := phrase.noun?.isSome || phrase.relation?.isSome

/-- "ε > 0" and "natural number", from "Let ε > 0 be a natural number", as one phrase: "a natural number ε > 0" -/
def withObjectsOf (objects kind : Syntax) : Syntax := (kind.setArg 2 objects[2]).setArg 3 objects[3]

/-- Whether nothing but names, a relation and "such that P" is there, as in "x ∈ A" and "f : A → B". -/
def isInSymbols (described : Syntax) : Bool := described[0].getNumArgs + described[1].getNumArgs + described[4].getNumArgs == 0

/-- Whether the names are all that is there: "x and y" -/
def isOnlyNames (described : Syntax) : Bool := isInSymbols described && described[3].getNumArgs + described[5].getNumArgs == 0

/-- The phrase without "such that P". -/
def withoutCondition (described : Syntax) : Syntax := described.setArg 5 mkNullNode

/-! ## Claims -/

inductive HowMany where
  | some | none | one
  deriving BEq, Repr

/-- What a sentence says, one level deep. What is inside are nodes again, for `Claim.of`. -/
inductive Claim where
  /-- A formula, or a letter that stands for a proposition -/
  | formula (formula : Syntax)
  /-- "P, Q and R" -/
  | and (parts : Array Syntax)
  | or (parts : Array Syntax)
  /-- "if P, then Q", "P implies Q", "Q whenever P" -/
  | implies (condition claim : Syntax)
  | iff (left right : Syntax)
  /-- "P unless Q" -/
  | unless (claim exception : Syntax)
  | not (claim : Syntax)
  /-- "neither P nor Q" -/
  | neither (left right : Syntax)
  /-- "for every x and y, P", "P for all x". The phrases are `dnpDescribed`. -/
  | forEvery (objects : Array Syntax) (claim : Syntax)
  /-- "there is an x such that P", "P for some x". Without a claim, all that is said of the objects is in the phrases. -/
  | thereIs (howMany : HowMany) (objects : Array Syntax) (claim? : Option Syntax)
  /-- "Every x is …", "no x is …", "some x is …": the predicate is about the object of the phrase. -/
  | says (howMany : Option HowMany) (object : Syntax) (predicate : Syntax)
  /-- "x and y are …" -/
  | saysOf (subjects : Array Syntax) (predicate : Syntax)
  /-- "x, y ∈ ℤ", "f : A → B": what kind of objects these are -/
  | kind (described : Syntax)
  /-- The same as `claim`. With `name?`, only if that is known. -/
  | same (claim : Syntax) (name? : Option Syntax)
  /-- "the previous two are true" -/
  | previous
  /-- Several readings, or no proposition of the grammar -/
  | other
  deriving Inhabited

private def phrasesIn (stx : Syntax) : Array Syntax := stx.getArgs.filter (·.isOfKind dnpDescribed)

/-- What `stx` says. It is one node of the grammar: `mainReading` has chosen one of several. -/
def Claim.of (stx : Syntax) : Claim :=
  match stx.getKind with
  | ``dpTerm => .formula stx[0]
  | ``dpAnd => .and (listItems stx)
  | ``dpOr => .or (listItems stx)
  | ``dpIf => .implies stx[1] stx[3]
  | ``dpImplies => .implies stx[0] stx[2]
  | ``dpWhenever => .implies stx[2] stx[0]
  | ``dpIff => .iff stx[0] stx[2]
  | ``dpUnless => .unless stx[0] stx[2]
  | ``dpNot => .not stx[1]
  | ``dpNeither => .neither stx[1] stx[3]
  | ``dpForEvery => .forEvery (phrasesIn stx[1]) stx[2]
  | ``dpFor =>
    if stx[1].getArgs.back?.any fun word => hasWord word ["some"] then .thereIs .some (phrasesIn stx[2]) stx[0] else .forEvery (phrasesIn stx[2]) stx[0]
  | ``dpExists =>
    let howMany := if hasWord stx[0] ["no", "not"] then HowMany.none
      else if hasWord stx[0] ["unique"] || (hasWord stx[0] ["one"] && !hasWord stx[0] ["least"]) then .one else .some
    .thereIs howMany (phrasesIn stx) none
  | ``dpSaysOf =>
    let howMany := if hasWord stx[0] ["some"] then some HowMany.some else if hasWord stx[0] ["no"] then some .none else none
    .says howMany stx[1] stx[2]
  | ``dpSays => .saysOf (listItems stx[0]) stx[1]
  | ``dpObjects => .kind stx[0]
  | ``dpSame => .same stx[1] (if stx[0].isOfKind dpKnown then some stx[0][0] else none)
  | ``dpProp => .same stx[0] none
  | ``dpPrevious => .previous
  | _ => .other

/-- What is said of a subject. `isNegated`: "is not". -/
inductive Predicate where
  /-- "is even and positive": the adjectives with the words between them, as `dvAdjectives` has them -/
  | adjectives (list : Syntax)
  /-- "is an even integer" -/
  | noun (described : Syntax) (isNegated : Bool)
  /-- "has an upper bound" -/
  | has (described : Syntax)
  | verb (verb : Syntax)
  /-- "satisfies P" -/
  | satisfies (claim : Syntax)
  | other

def Predicate.of (stx : Syntax) : Predicate :=
  match stx.getKind with
  | ``dvAdjectives => .adjectives stx[1]
  | ``dvNoun => .noun stx[1] (hasWord stx[0] ["not"])
  | ``dvHas => .has stx[1]
  | ``dvVerb => .verb stx[1]
  | ``dvSatisfies => .satisfies stx[1]
  | _ => .other

/-- `x` for "the integer x", and any other subject as it is -/
def withoutNoun (subject : Syntax) : Syntax := if subject.isOfKind dsThe then subject[2] else subject

/-! ### Making nodes -/

def mkIfThen (condition claim : Syntax) : Syntax := mkNode dpIf #[mkNullNode, condition, mkNullNode, claim]
def mkForEvery (objects : Array Syntax) (claim : Syntax) : Syntax := mkNode dpForEvery #[mkNullNode, mkNullNode objects, claim]
/-- A claim that says nothing -/
def mkNothing : Syntax := mkNode dpTerm #[mkCIdent ``True, mkNullNode]

/-! ### Going through a sentence -/

/-- A part of a sentence, and what holds where it stands. -/
structure Part where
  claim : Syntax
  /-- The objects that the sentence introduces for this part, as noun phrases. They are its own, and mean nothing outside of it, but a reader goes on
  with the `x` of "there is an x" if `goesOn`. -/
  objects : Array Syntax := #[]
  goesOn : Bool := false
  /-- What is supposed here. In "P or Q", that is nothing: a reader takes `Q` for a claim about all cases. -/
  given : Array Syntax := #[]
  /-- The whole sentence claims this part, for all its objects, if what is given holds. A condition is no claim, and neither is `P` in "P or Q". -/
  isClaimed : Bool := true

def Claim.parts : Claim → Array Part
  | .formula _ | .saysOf .. | .kind _ | .previous | .other | .says .. => #[]
  | .and parts => parts.map ({ claim := · })
  | .or parts => parts.map ({ claim := ·, isClaimed := false })
  | .implies condition claim => #[{ claim := condition, isClaimed := false }, { claim, given := #[condition] }]
  | .iff left right => #[{ claim := left, given := #[right] }, { claim := right, given := #[left] }]
  | .unless claim exception => #[{ claim }, { claim := exception, isClaimed := false }]
  | .not claim => #[{ claim, isClaimed := false }]
  | .neither left right => #[{ claim := left, isClaimed := false }, { claim := right, isClaimed := false }]
  | .forEvery objects claim => #[{ claim, objects }]
  | .thereIs _ objects claim? => claim?.toArray.map ({ claim := ·, objects, goesOn := true })
  | .same claim _ => #[{ claim }]

/-- The objects that a claim is about, and that it introduces itself -/
def Claim.objects : Claim → Array Syntax
  | .forEvery objects _ | .thereIs _ objects _ => objects
  | .says _ object _ => #[object]
  | _ => #[]


/-! ## Powers of what stands side by side -/

/-- Each of these can be a product of numbers that is written without a sign: `n(k + 1)`, `(a + b)(c + d)`, `f⁻¹(x)`, `ka_{n + 1}`. Only the types say whether it is. -/
def sideBySide : List SyntaxNodeKind :=
  [`Distill.English.fnAppNoSpace, `Distill.English.juxtaposed, `Distill.English.inverseAt, `Distill.English.parenInverseAt, `Distill.English.valueAt]

/-- Whether an exponent after `s` would not belong to all of it, or `s`, as an exponent, has more than one factor: `2 x`, `2 y^2` and `-2 y`. In Lean, `f x` is a
function with its argument. `isNumber` says for which `f` that cannot be meant. -/
partial def beginsSideBySide (isNumber : Syntax → Bool) (s : Syntax) : Bool :=
  if s.isOfKind ``Parser.Term.app then isNumber s[0]
  else if s.isOfKind `«term_^_» || s.isOfKind `Distill.English.paperPower then beginsSideBySide isNumber s[0]
  else if s.isOfKind `«term-_» then beginsSideBySide isNumber s[1]
  else sideBySide.contains s.getKind

/-- `2 x` and `(n + 1) x`: nobody writes a function like that. -/
def isSurelyNumber (s : Syntax) : Bool := s.isNatLit?.isSome || s.isOfKind ``Parser.Term.paren

/-- `base ^ exponent` as on paper, where the exponent belongs to the last factor: `ak^2` is `a * k^2`, and `(a + b)(a + b)^2` is a third power. Whoever makes a power
from what somebody has written goes through here. For Lean, the exponent would belong to all of the product. -/
def powerOnPaper (info : SourceInfo) (base sign exponent : Syntax) : Syntax :=
  let isLong : Bool := match base.getId with
    | .str .anonymous s => base.isIdent && (Core.lettersOf s).any (·.size ≥ 2)
    | _ => false
  .node info (if isLong || beginsSideBySide (fun _ => true) base || beginsSideBySide (fun _ => true) exponent then `Distill.English.paperPower else `«term_^_») #[base, sign, exponent]

/-- All powers in something that somebody has written in a sentence. The reader of sentences calls this, and so whatever Lean's parser has read in one is read as on paper,
and Lean below it is not. -/
partial def powersOnPaper (stx : Syntax) : Syntax := match stx with
  | .node info kind args =>
    let args := args.map powersOnPaper
    match kind, args with
    | `«term_^_», #[base, sign, exponent] => powerOnPaper info base sign exponent
    | _, _ => .node info kind args
  | _ => stx

end Distill.English
