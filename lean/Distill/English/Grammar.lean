import Distill.Core.Concepts

/-!
# The grammar of propositions

This module reads a proposition in English, such as

    for every even integer n, n is positive or n is not a prime number

It has no words for any mathematics: those are the concepts that libraries register (see
`Distill.Core.Concepts`). It is close to ForTheL, the language of Naproche.

```
proposition := "if" proposition [","] ["then"] proposition
             | "for" ("every" | "all" | …) described ("and" …)* "," proposition
             | "there" ("exists" | "is" | …) ["no" | "a unique" | …] described
             | "it is not the case that" proposition
             | list [("implies" | "whenever" | "if and only if" | …) proposition]
             | list "for" ("every" | "all" | "some" | …) described
list        := chain | chain ("," chain)* ", and" chain | chain ("," chain)* ", or" chain
chain       := simple ("and" simple)* | simple ("or" simple)*
simple      := formula ["holds"] | subject predicate | "neither" simple "nor" simple
             | "either" … "or" … | "both" … "and" … | "(" proposition ")"
subject     := formula | "the" noun name | formula ("," formula)* "and" formula | ("every" | "no" | "some" | …) described
predicate   := ("is" | "are") ["not"] (adjectives | ["a"] described)
             | ["does not"] verb | "satisfies" proposition
described   := adjectives noun names [relation] adjectives* [("such that" | "with") proposition]
```

**What binds more tightly** is lower in this list, so "P and Q implies R" is (P and Q) implies R.
A comma before "and" or "or" makes it bind less: "P and Q, or R" is (P and Q) or R. "P and Q or R"
without a comma can be read in two ways, and is an error that says so. "if", "for every" and "there
exists" go on for as long as possible: "if P, then Q and R" is if P, then (Q and R).

**Where a formula ends** is not marked in English, and Lean would read `A and B` as `A` applied to
`and` and `B`. A formula can end before a comma or a word that can come after it: a word of this
grammar, of a sentence around it (`sentenceWords`), or of a registered form. All readings that
follow from this are kept, and Lean's types decide between them (`Distill.English.PropElab`).
-/

namespace Distill.English

open Lean Parser Distill.Core

/-! ## The words of the grammar -/

/-- Words that relate propositions, or a subject to what is said of it. No formula goes past them. -/
private def grammarWords : Std.HashSet String := .ofList [
  "and", "or", "nor", "but", "implies", "whenever", "iff", "only", "if", "then", "is", "are", "does",
  "do", "holds", "hold", "both", "satisfies", "satisfy", "fails", "fail", "has", "have", "be",
  "exactly", "precisely", "when", "provided", "together", "such", "that", "which", "for", "there", "satisfying", "exists"]

/-- Words of the sentences that a proposition can be in: "x ∈ A by …", "x ∈ A, so …". -/
private def sentenceWords : Std.HashSet String := .ofList [
  "by", "since", "because", "as", "from", "with", "so", "hence", "thus", "therefore", "whence",
  "consequently", "gives", "yields", "proves", "shows", "giving", "yielding", "proving", "showing",
  "also", "still", "already", "clearly", "certainly", "immediately", "directly", "obviously",
  "evidently", "indeed", "likewise", "similarly", "symmetrically", "moreover", "furthermore",
  "however", "plainly", "simply", "naturally", "trivially", "automatically", "unconditionally",
  "equivalently", "easily", "readily", "always", "separately", "be"]

/-- Words that start a remark in parentheses after a formula: "x ∈ A (by assumption)". -/
private def remarkWords : Std.HashSet String := .ofList [
  "by", "since", "as", "because", "from", "which", "so", "hence", "thus", "therefore", "whence",
  "giving", "yielding", "proving", "showing"]

/-- Words after "and" that start another step instead of another proposition. -/
private def stepWords : Std.HashSet String := .ofList [
  "therefore", "thus", "hence", "so", "let", "take", "fix", "suppose", "assume", "we"]

/-- Words that start a proposition, and so are not the name of a function in `every x`. -/
private def openingWords : Std.HashSet String := .ofList [
  "there", "every", "each", "no", "neither", "either", "both", "some", "all", "any", "it", "not"]

private def quantifiers : Std.HashSet String := .ofList ["every", "all", "any", "each"]

/-! ## Syntax kinds

The nodes that the parser below makes. `Distill.English.PropElab` says what each one means. -/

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
/-- `[words, described]`, where the last word says how many. -/
def dpExists : SyntaxNodeKind := `Distill.English.dpExists
/-- `[words, P]` -/
def dpNot : SyntaxNodeKind := `Distill.English.dpNot
/-- `["neither", P, "nor", Q]` -/
def dpNeither : SyntaxNodeKind := `Distill.English.dpNeither
/-- `[words, P, words]`, which means the same as `P`: "either …", "( … )". -/
def dpSame : SyntaxNodeKind := `Distill.English.dpSame
/-- `[[X, words, Y, …], predicate]` -/
def dpSays : SyntaxNodeKind := `Distill.English.dpSays
/-- `[P, words, [described, words, described, …]]`: "x < y for some y" -/
def dpFor : SyntaxNodeKind := `Distill.English.dpFor
/-- `[word, described, predicate]` -/
def dpSaysOf : SyntaxNodeKind := `Distill.English.dpSaysOf

/-- `[["is", "not"], [adjective, words, adjective, …]]` -/
def dvAdjectives : SyntaxNodeKind := `Distill.English.dvAdjectives
/-- `[["is", "not", "a"], described]` -/
def dvNoun : SyntaxNodeKind := `Distill.English.dvNoun
/-- `[["has", "a"], described]`, where the noun is of the subject: "S has an upper bound" -/
def dvHas : SyntaxNodeKind := `Distill.English.dvHas
/-- Stands for the subject in `dvHas`. -/
def theSubject : Name := `Distill.subject
/-- `["satisfies", P]`, which says `P` and mentions the subject by its name -/
def dvSatisfies : SyntaxNodeKind := `Distill.English.dvSatisfies
/-- `["the", noun, name]`, as the subject of a sentence -/
def dsThe : SyntaxNodeKind := `Distill.English.dsThe
/-- `[["does", "not"], verb]` -/
def dvVerb : SyntaxNodeKind := `Distill.English.dvVerb

/-- `[adjectives, [noun], names, [relation], more adjectives, [words, P]]` -/
def dnpDescribed : SyntaxNodeKind := `Distill.English.dnpDescribed

/-- The words of a concept, with a `dcSlot` for each slot. -/
def dcNoun : SyntaxNodeKind := `Distill.English.dcNoun
def dcAdjective : SyntaxNodeKind := `Distill.English.dcAdjective
def dcVerb : SyntaxNodeKind := `Distill.English.dcVerb
def dcOperation : SyntaxNodeKind := `Distill.English.dcOperation
/-- `[value, words, value, …]` -/
def dcSlot : SyntaxNodeKind := `Distill.English.dcSlot
/-- Names inside a noun: "a subset B of A". -/
def dcNames : SyntaxNodeKind := `Distill.English.dcNames
/-- Words that should be a concept but are not. -/
def dcUnknown : SyntaxNodeKind := `Distill.English.dcUnknown

def WordClass.kind : WordClass → SyntaxNodeKind
  | .noun => dcNoun
  | .adjective => dcAdjective
  | .verb => dcVerb
  | .operation => dcOperation

/-! ## Reading -/

/-- One way to read the text from some position. -/
private structure Reading where
  stx : Syntax
  stop : String.Pos.Raw
  /-- How far-fetched it is. Among readings of the same text, cheaper ones are tried first. -/
  cost : Nat := 0
  deriving Inhabited

private structure Context where
  parser : ParserContext
  state : ParserState
  concepts : ConceptState
  /-- What is read ends here at the latest. -/
  limit : String.Pos.Raw

private structure Memo where
  formulas : Std.HashMap (Nat × Nat) (Array Reading) := {}
  propositions : Std.HashMap (Nat × Nat) (Array Reading) := {}
  lists : Std.HashMap (Nat × Nat) (Array Reading) := {}
  simple : Std.HashMap (Nat × Nat) (Array Reading) := {}
  /-- A sentence that can be read in two ways. -/
  ambiguity? : Option (String.Pos.Raw × String) := none

private abbrev ReadM := ReaderT Context (StateM Memo)

/-- Readings beyond this many are dropped. Real sentences have a few. -/
private def maxReadings := 24

private def isWordChar (c : Char) : Bool :=
  isIdRest c || (0xC0 ≤ c.val && c.val ≤ 0x24F && c != '×' && c != '÷')

/-- The end of the word at `p`, which is `p` if there is none. A hyphen can be inside a word. -/
private partial def wordEnd (input : String) (p limit : String.Pos.Raw) : String.Pos.Raw :=
  if p < limit then
    let c := p.get input
    let next := p.next input
    if isWordChar c then wordEnd input next limit
    else if c == '-' && next < limit && isWordChar (next.get input) then
      wordEnd input next limit
    else p
  else p

private def skipSpace (p : String.Pos.Raw) : ReadM String.Pos.Raw := do
  let { parser, state, limit, .. } ← read
  let s := whitespace parser { state with pos := p }
  return if s.pos < limit then s.pos else limit

/-- The word at `p`. -/
private def wordAt (p : String.Pos.Raw) : ReadM String := do
  let { parser, limit, .. } ← read
  if !(p < limit) || (p.get parser.inputString).isDigit then return ""
  return p.extract parser.inputString (wordEnd parser.inputString p limit)

/-- The text from `p` to `stop` and the space after it, as one atom. -/
private def atomTo (p stop : String.Pos.Raw) : ReadM Reading := do
  let input := (← read).parser.inputString
  let next ← skipSpace stop
  let info := .original { str := input, startPos := p, stopPos := p } p
    { str := input, startPos := stop, stopPos := next } stop
  return { stx := .atom info (p.extract input stop), stop := next }

/-- Read these words one after another, as a list of atoms. The first can have a capital. -/
private def words? (p : String.Pos.Raw) (words : List String) : ReadM (Option Reading) := do
  let mut atoms := #[]
  let mut pos := p
  for word in words do
    let found ← wordAt pos
    let same := found == word || (atoms.isEmpty && found.decapitalize == word)
    if !same then return none
    let atom ← atomTo pos (pos + word)
    atoms := atoms.push atom.stx
    pos := atom.stop
  return some { stx := mkNullNode atoms, stop := pos }

/-- The first of several phrases that can be read. -/
private def oneOf? (p : String.Pos.Raw) (phrases : List (List String)) : ReadM (Option Reading) :=
  phrases.findSomeM? (words? p ·)

/-- Read a sign such as a comma. -/
private def sign? (p : String.Pos.Raw) (sign : String) : ReadM (Option Reading) := do
  let { parser, limit, .. } ← read
  if p + sign ≤ limit && p.extract parser.inputString (p + sign) == sign then
    return some (← atomTo p (p + sign))
  return none

private def joined (parts : Array Syntax) : Syntax :=
  mkNullNode (parts.flatMap fun p => if p.isOfKind nullKind then p.getArgs else #[p])

private def noWords : Syntax := mkNullNode

/-! ### Formulas -/

/-- Where the formula at `p` can end, and whether it certainly ends there. -/
private partial def formulaEnds (p : String.Pos.Raw) : ReadM (Array (String.Pos.Raw × Bool)) := do
  let { parser, concepts, limit, .. } ← read
  let input := parser.inputString
  let isSpace (q : String.Pos.Raw) := (q.get input).isWhitespace
  -- The end of a string that is open at `q`.
  let rec skipString (q : String.Pos.Raw) : String.Pos.Raw :=
    if !(q < limit) then limit
    else if q.get input == '"' then q.next input
    else if q.get input == '\\' then skipString ((q.next input).next input)
    else skipString (q.next input)
  let rec go (q : String.Pos.Raw) (depth : Nat) (ends : Array (String.Pos.Raw × Bool)) :
      Array (String.Pos.Raw × Bool) :=
    if !(q < limit) then ends.push (limit, true) else
    let c := q.get input
    let next := q.next input
    let afterSpace := q > p && isSpace (q.prev input)
    if c == '"' then go (skipString next) depth ends
    else if "([{⟨".contains c then
      let isRemark := c == '(' && depth == 0 && afterSpace &&
        remarkWords.contains (next.extract input (wordEnd input next limit))
      if isRemark then ends.push (q, true) else go next (depth + 1) ends
    else if ")]}⟩".contains c then
      if depth == 0 then ends.push (q, true) else go next (depth - 1) ends
    else if depth > 0 then go next depth ends
    else if c == ';' then ends.push (q, true)
    else if c == ',' then go next depth (ends.push (q, false))
    else if isWordChar c then
      let stop := wordEnd input q limit
      let stop := if stop > q then stop else next
      let word := q.extract input stop
      if !afterSpace then go stop depth ends
      else if grammarWords.contains word || sentenceWords.contains word then ends.push (q, true)
      else if concepts.followers.contains word then go stop depth (ends.push (q, false))
      else go stop depth ends
    else go next depth ends
  return go p 0 #[]

/-- Read what Lean's parser `parse` reads, if it is not empty and ends at `stop`. -/
private def parseLean (parse : ParserFn) (p stop : String.Pos.Raw) (mustReach : Bool) :
    ReadM (Option Reading) := do
  let { parser, state, .. } ← read
  let bounded := if h : stop ≤ parser.endPos then
    parser.setEndPos stop (Nat.le_trans h parser.endPos_valid) else parser
  -- The cache does not know where the input ends, so start with an empty one.
  let s := parse bounded { state with
    pos := p, stxStack := .empty, errorMsg := none, recoveredErrors := #[]
    cache := initCacheForInput parser.inputString }
  if s.hasError || !s.recoveredErrors.isEmpty || s.stxStack.size != 1 || s.pos ≤ p then return none
  let s := whitespace bounded s
  if mustReach && s.pos < stop then return none
  return some { stx := s.stxStack.back, stop := s.pos }

/-- The formulas at `p`, with each place where they can end. -/
private def formulas (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let key := (p.byteIdx, (← read).limit.byteIdx)
  if let some known := (← get).formulas[key]? then return known
  let input := (← read).parser.inputString
  let found ← do
    let word := (← wordAt p)
    let next := p + word
    let opens := openingWords.contains word.decapitalize && next < (← read).limit &&
      (next.get input).isWhitespace && !(← wordAt (← skipSpace next)).isEmpty
    if !(p < (← read).limit) || opens || grammarWords.contains word || sentenceWords.contains word then
      pure #[]
    else
      let mut found : Array Reading := #[]
      for (stop, isEnd) in ← formulaEnds p do
        if stop ≤ p then continue
        if let some r ← parseLean (categoryParser `term 0).fn p stop (mustReach := !isEnd) then
          -- It is unusual for a formula to go past a word that can follow it.
          unless found.any (·.stop == r.stop) do found := found.push { r with cost := 2 * found.size }
      pure found
  modify fun m => { m with formulas := m.formulas.insert key found }
  return found

/-- The name of an object at `p`. -/
private def name? (p : String.Pos.Raw) : ReadM (Option Reading) := do
  let word ← wordAt p
  if word.isEmpty || grammarWords.contains word || sentenceWords.contains word || word == "in" then
    return none
  let some r ← parseLean ident.fn p (p + word) (mustReach := true) | return none
  -- Read it again, so that the space after it belongs to it.
  let stop ← skipSpace r.stop
  let some r ← parseLean ident.fn p stop (mustReach := true) | return none
  return some r

/-- "x", "x and y" or "x, y, and z", ending as late as possible, with the names before that. -/
private partial def names (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let some first ← name? p | return #[]
  go #[first.stx] first.stop #[{ first with stx := mkNullNode #[first.stx] }]
where
  go (parts : Array Syntax) (p : String.Pos.Raw) (found : Array Reading) : ReadM (Array Reading) := do
    let mut found := found
    let comma? ← sign? p ","
    let afterComma := comma?.elim p (·.stop)
    let and? ← words? afterComma ["and"]
    if comma?.isNone && and?.isNone then return found
    let separators := (comma?.toArray.map (·.stx)) ++ and?.elim #[] (·.stx.getArgs)
    let some next ← name? (and?.elim afterComma (·.stop)) | return found
    let parts := (parts ++ separators).push next.stx
    found := found.push { stx := mkNullNode parts, stop := next.stop }
    if and?.isSome then return found else go parts next.stop found

/-- The formula relates the name at its start to something: `x ∈ A`, `n > 2`. -/
private def isRelation (stx : Syntax) : Bool :=
  let relates : Syntax → Bool
    -- `x = 3` says which object it is, and does not introduce one.
    | .node _ _ #[.ident .., .atom _ sign, _] => sign != "="
    | _ => false
  relates stx || (stx.isOfKind choiceKind && stx.getArgs.any relates)

/-- Whether another object or step begins here instead of the next item of a list: "g a function" in
"Let f be a function from A to B and g a function from B to C", or "we are done". -/
private def introducesAnother (p : String.Pos.Raw) : ReadM Bool := do
  let word ← wordAt p
  if word.isEmpty then return false
  if stepWords.contains word then return true
  return ["a", "an", "be"].contains (← wordAt (← skipSpace (p + word)))

/-! ### Concepts -/

private def flat (rs : Array (Array Reading)) : Array Reading := rs.flatMap id

/-- "P, Q, and R": lists of what `item` reads, of at least two. -/
private partial def listOf (item : String.Pos.Raw → ReadM (Array Reading)) (joiners : List String)
    (p : String.Pos.Raw) : ReadM (Array Reading) := do
  flat <$> (← item p).mapM fun first => go #[first.stx] first.cost first.stop
where
  go (parts : Array Syntax) (cost : Nat) (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let comma? ← sign? p ","
    let afterComma := comma?.elim p (·.stop)
    let joiner? ← joiners.findSomeM? fun w => words? afterComma [w]
    if comma?.isNone && joiner?.isNone then return #[]
    if ← introducesAnother (joiner?.elim afterComma (·.stop)) then return #[]
    let separator := joined (comma?.toArray.map (·.stx) ++ joiner?.toArray.map (·.stx))
    flat <$> (← item (joiner?.elim afterComma (·.stop))).mapM fun next => do
      let parts := (parts.push separator).push next.stx
      let cost := cost + next.cost
      let more ← go parts cost next.stop
      if joiner?.isSome then return more.push { stx := mkNullNode parts, stop := next.stop, cost }
      else return more

mutual

/-- What can fill a slot: a formula, several, or a kind of object as in "set of integers". -/
private partial def slotValues (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let objects ← theOperation p
  let kinds := (← concept .noun p).filterMap fun (r, isType) =>
    if isType then some { r with stx := mkNode dcSlot #[r.stx] } else none
  let one := (← formulas p).map fun r =>
    let isKind := kinds.any (·.stop == r.stop)
    { r with stx := mkNode dcSlot #[r.stx], cost := r.cost + if isKind then 2 else 0 }
  let several := (← listOf formulas ["and"] p).map fun r =>
    { r with stx := mkNode dcSlot r.stx.getArgs, cost := r.cost + 1 }
  return kinds ++ (objects.map fun r => { r with stx := mkNode dcSlot #[r.stx] }) ++ one ++ several

/-- "the square of n" -/
private partial def theOperation (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let some the ← words? p ["the"] | return #[]
  return (← concept .operation the.stop).map fun (r, _) => { r with
    stx := mkNode `Distill.English.conceptTerm #[mkNullNode #[the.stx[0]], r.stx, noWords] }

/-- The concepts whose words are at `p`, and whether each can be the type of an object. -/
private partial def concept (wordClass : WordClass) (p : String.Pos.Raw)
    (canName : Bool := false) (isBase : Option Bool := none) : ReadM (Array (Reading × Bool)) :=
  go wordClass.key #[] p 0 canName
where
  go (key : String) (parts : Array Syntax) (p : String.Pos.Raw) (cost : Nat) (canName : Bool) :
      ReadM (Array (Reading × Bool)) := do
    let concepts := (← read).concepts
    let mut found := #[]
    let node := concepts.nodes.getD key {}
    let done := node.done.filter fun (id, isPlural) =>
      isBase.all (· == isPlural) || (concepts.byId[id]?).any fun c => c.singular == c.plural
    if !done.isEmpty then
      let isType := done.any fun (id, _) => (concepts.byId[id]?).any (·.sense == .type)
      found := found.push ({ stx := mkNode (WordClass.kind wordClass) parts, stop := p, cost }, isType)
    let word ← wordAt p
    if !word.isEmpty then
      for w in if parts.isEmpty && word.decapitalize != word then [word, word.decapitalize] else [word] do
        let next := nextWord key w
        if concepts.nodes.contains next then
          let atom ← atomTo p (p + word)
          found := found ++ (← go next (parts.push atom.stx) atom.stop cost canName)
    if concepts.nodes.contains (nextSlot key) then
      for value in ← slotValues p do
        found := found ++
          (← go (nextSlot key) (parts.push value.stx) value.stop (cost + value.cost) canName)
    if canName && node.afterHead then
      for named in ← names p do
        let more ← go key (parts.push (mkNode dcNames named.stx.getArgs)) named.stop cost false
        found := found ++ more.filter fun (r, _) => r.stop > named.stop
    return found

end

/-- The nouns at `p` whose last words "of X" are left out, because the sentence said what `X` is:
"S has an upper bound". -/
private partial def nounOfSubject (p : String.Pos.Raw) : ReadM (Array Reading) :=
  go WordClass.noun.key #[] p
where
  go (key : String) (parts : Array Syntax) (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let nodes := (← read).concepts.nodes
    let mut found := #[]
    for link in ["of", "for"] do
      let whole := nextSlot (nextWord key link)
      if (nodes[whole]?).any (!·.done.isEmpty) then
        let slot := mkNode dcSlot #[mkIdent theSubject]
        found := found.push { stx := mkNode dcNoun (parts ++ #[mkAtom link, slot]), stop := p }
    let word ← wordAt p
    if !word.isEmpty && nodes.contains (nextWord key word) then
      let atom ← atomTo p (p + word)
      found := found ++ (← go (nextWord key word) (parts.push atom.stx) atom.stop)
    return found

/-- Words that no concept has, up to where something else must start. -/
private def unknownWords (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let mut atoms := #[]
  let mut pos := p
  repeat
    let word ← wordAt pos
    if word.isEmpty || grammarWords.contains word || sentenceWords.contains word then break
    let atom ← atomTo pos (pos + word)
    atoms := atoms.push atom.stx
    pos := atom.stop
  if atoms.isEmpty then return #[]
  return #[{ stx := mkNode dcUnknown atoms, stop := pos, cost := 100 }]

private def adjective (p : String.Pos.Raw) : ReadM (Array Reading) :=
  return (← concept .adjective p).map (·.1)

private def hasSlot (stx : Syntax) : Bool := stx.getArgs.any (·.isOfKind dcSlot)

/-- Words that say that an object can be any object of its kind, which `Let` means anyway. -/
private def anyWords : Std.HashSet String := .ofList ["arbitrary", "given", "fixed", "certain", "particular"]

/-- Adjectives before a noun, which have no slots: "closed, bounded". -/
private partial def adjectivesBefore (p : String.Pos.Raw) (parts : Array Syntax := #[]) :
    ReadM (Array Reading) := do
  if anyWords.contains (← wordAt p) then
    let word ← atomTo p (p + (← wordAt p))
    return ← adjectivesBefore word.stop (parts.push word.stx)
  let here : Reading := { stx := mkNullNode parts, stop := p, cost := parts.size }
  let mut start := p
  let mut separators := #[]
  if !parts.isEmpty then
    if let some comma ← sign? start "," then
      separators := separators.push comma.stx; start := comma.stop
    if let some and_ ← words? start ["and"] then
      separators := separators ++ and_.stx.getArgs; start := and_.stop
  let mut found := #[]
  for a in ← adjective start do
    if hasSlot a.stx then continue
    found := found ++ (← adjectivesBefore a.stop (parts ++ separators |>.push a.stx))
  return found.push here

private def isPluralWord (word : String) : Bool := word == "are" || word == "do"

mutual

/-- See the grammar at the top. `named` if it must name an object, as after "for every". -/
private partial def described (p : String.Pos.Raw) (named : Bool) (canBeLong : Bool := true)
    (ofSubject : Bool := false) : ReadM (Array Reading) := do
  let mut found := #[]
  for adjectives in ← adjectivesBefore p do
    let nouns ← if ofSubject then nounOfSubject adjectives.stop
      else (·.map (·.1)) <$> concept .noun adjectives.stop (canName := true)
    for noun in nouns do
      let isNamed := noun.stx.getArgs.any (·.isOfKind dcNames)
      let start := { noun with cost := noun.cost + adjectives.cost }
      let parts := #[adjectives.stx, mkNullNode #[noun.stx]]
      if isNamed then found := found ++ (← afterNames parts noWords noWords start)
      else found := found ++ (← withNames parts start (canOmit := true))
    -- A word that names a kind of object is not the name of one.
    if nouns.isEmpty && !ofSubject && (adjectives.stop > p || named) then
      found := found ++ (← withNames #[adjectives.stx, noWords] adjectives (canOmit := !named))
  if found.isEmpty && !ofSubject then
    found := (← unknownWords p).map fun r =>
      { r with stx := mkNode dnpDescribed #[noWords, mkNullNode #[r.stx], noWords, noWords, noWords, noWords] }
  return found
where
  /-- The names, and what the last one is related to: "x, y ∈ A". -/
  withNames (parts : Array Syntax) (start : Reading) (canOmit : Bool) : ReadM (Array Reading) := do
    let mut found := #[]
    for r in ← names start.stop do
      found := found ++ (← afterNames parts r.stx noWords { r with cost := start.cost })
      if let some type ← typeAfter r then
        found := found ++ (← afterNames parts r.stx type.stx { type with cost := start.cost + type.cost })
      -- The last name starts the relation.
      let before := r.stx.getArgs.pop
      let some last := r.stx.getArgs.back?.bind (·.getPos?) | continue
      for f in ← formulas last do
        if isRelation f.stx then
          found := found ++ (← afterNames parts (mkNullNode before) (mkNullNode #[f.stx])
            { f with cost := start.cost + f.cost })
    if canOmit then found := found ++ (← afterNames parts noWords noWords start)
    return found
  typeAfter (r : Reading) : ReadM (Option Reading) := do
    let some colon ← sign? r.stop ":" | return none
    let some type := (← formulas colon.stop)[0]? | return none
    return some { type with stx := mkNullNode #[colon.stx, type.stx] }
  /-- Adjectives after the names, and a condition. -/
  afterNames (parts : Array Syntax) (nameNode relation : Syntax) (start : Reading) :
      ReadM (Array Reading) := do
    let mut found := #[]
    for after in ← adjectivesAfter start.stop #[] start.cost do
      let node (condition : Syntax) := mkNode dnpDescribed (parts ++ #[nameNode, relation, after.stx, condition])
      found := found.push { after with stx := node noWords }
      if !canBeLong then continue
      let start? ← oneOf? after.stop [["such", "that"], ["with"], ["satisfying"], ["for", "which"]]
      if let some words := start? then
        for p in ← proposition words.stop do
          found := found.push { p with stx := node (mkNullNode #[words.stx, p.stx]), cost := after.cost + p.cost }
    return found
  adjectivesAfter (p : String.Pos.Raw) (parts : Array Syntax) (cost : Nat) : ReadM (Array Reading) := do
    let mut found := #[]
    for a in ← adjective p do
      if hasSlot a.stx then
        found := found ++ (← adjectivesAfter a.stop (parts.push a.stx) (cost + a.cost))
    return found.push { stx := mkNullNode parts, stop := p, cost }

/-- What is said of a subject. -/
private partial def predicate (p : String.Pos.Raw) (isPlural : Bool) : ReadM (Array Reading) := do
  if let some is ← oneOf? p (if isPlural then [["are"]] else [["is"]]) then
    let not? ← words? is.stop ["not"]
    let both? ← words? (not?.elim is.stop (·.stop)) ["both"]
    let verb := joined (#[is.stx] ++ not?.toArray.map (·.stx) ++ both?.toArray.map (·.stx))
    let start := both?.elim (not?.elim is.stop (·.stop)) (·.stop)
    let mut found := #[]
    if let some article ← oneOf? start [["a"], ["an"]] then
      for d in ← described article.stop (named := false) (canBeLong := false) do
        found := found.push { d with stx := mkNode dvNoun #[joined #[verb, article.stx], d.stx] }
    else
      let one := (← adjective start).map fun a => { a with stx := mkNullNode #[a.stx] }
      let several ← listOf adjective ["and", "or"] start
      let isUnclear := not?.isSome && both?.isNone
      if isUnclear && !several.isEmpty then
        ambiguous start "'is not … and …' can be read in two ways. Say 'is not both … and …', or 'is not' again"
      let adjectives := if isUnclear then one else one ++ several
      found := adjectives.map fun a => { a with stx := mkNode dvAdjectives #[verb, a.stx] }
      if isPlural then
        for d in ← described start (named := false) (canBeLong := false) do
          unless d.cost ≥ 100 do found := found.push { d with stx := mkNode dvNoun #[verb, d.stx] }
      if found.isEmpty then
        found := (← unknownWords start).map fun u =>
          { u with stx := mkNode dvAdjectives #[verb, mkNullNode #[u.stx]] }
    return found
  if let some has ← words? p [if isPlural then "have" else "has"] then
    if let some count ← oneOf? has.stop [["a", "unique"], ["exactly", "one"], ["at", "least", "one"], ["no"], ["an"], ["a"], ["some"]] then
      return (← described count.stop (named := false) (ofSubject := true)).map fun r =>
        { r with stx := mkNode dvHas #[joined #[has.stx, count.stx], r.stx] }
  if let some word ← words? p [if isPlural then "satisfy" else "satisfies"] then
    return (← proposition word.stop).map fun r => { r with stx := mkNode dvSatisfies #[word.stx[0], r.stx] }
  let negated? ← words? p (if isPlural then ["do", "not"] else ["does", "not"])
  let (start, isBase) := negated?.elim (p, isPlural) fun r => (r.stop, true)
  let verbs ← concept .verb start (isBase := some isBase)
  let found := verbs.map fun (v, _) => { v with stx := mkNode dvVerb #[negated?.elim noWords (·.stx), v.stx] }
  if !found.isEmpty || (← wordAt p) != "in" then return found
  -- "x in A" is short for "x is in A".
  return (← adjective p).map fun a => { a with stx := mkNode dvAdjectives #[noWords, mkNullNode #[a.stx]] }

private partial def ambiguous (p : String.Pos.Raw) (message : String) : ReadM Unit :=
  modify fun m => if m.ambiguity?.isSome then m else { m with ambiguity? := some (p, message) }

private partial def simple (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let key := (p.byteIdx, (← read).limit.byteIdx)
  if let some known := (← get).simple[key]? then return known
  let mut found := #[]
  let first ← wordAt p
  match first.decapitalize with
  | "neither" =>
    if let some neither ← words? p ["neither"] then
      for a in ← simple neither.stop do
        if let some nor ← words? a.stop ["nor"] then
          for b in ← simple nor.stop do
            found := found.push { b with
              stx := mkNode dpNeither #[neither.stx, a.stx, nor.stx, b.stx], cost := a.cost + b.cost }
  | "the" =>
    if let some the ← words? p ["the"] then
      for (noun, _) in ← concept .noun the.stop do
        if let some name ← name? noun.stop then
          let subject := mkNode dsThe #[the.stx[0], noun.stx, name.stx]
          for v in ← predicate name.stop (isPlural := false) do
            found := found.push { v with
              stx := mkNode dpSays #[mkNullNode #[subject], v.stx], cost := noun.cost + v.cost }
  | "either" | "both" =>
    if first.decapitalize == "both" then
      if let some both ← words? p ["both"] then
        -- "Both a and b are odd"
        for fs in ← listOf formulas ["and"] both.stop do
          for v in ← predicate fs.stop (isPlural := true) do
            found := found.push { v with stx := mkNode dpSays #[fs.stx, v.stx], cost := fs.cost + v.cost }
    if let some opening ← oneOf? p [["either"], ["both"]] then
      let kind := if first.decapitalize == "either" then dpOr else dpAnd
      for r in ← chain opening.stop do
        if r.stx.isOfKind kind then
          let hold? ← oneOf? r.stop [["hold"], ["are", "true"]]
          found := found.push { r with
            stx := mkNode dpSame #[opening.stx, r.stx, hold?.elim noWords (·.stx)], stop := hold?.elim r.stop (·.stop) }
  | "every" | "each" | "no" | "some" | "all" =>
    if let some quantifier ← oneOf? p [["every"], ["each"], ["no"], ["some"], ["all"]] then
      for d in ← described quantifier.stop (named := false) do
        for isPlural in [true, false] do
          for v in ← predicate d.stop isPlural do
            found := found.push { v with
              stx := mkNode dpSaysOf #[quantifier.stx, d.stx, v.stx], cost := d.cost + v.cost }
  | _ => pure ()
  if let some opening ← sign? p "(" then
    if let some close := closingOf (← read) p then
      let inner ← withReader ({ · with limit := close }) (proposition opening.stop)
      for r in inner do
        if r.stop == close && !r.stx.isOfKind dpTerm then
          if let some closing ← sign? close ")" then
            found := found.push { r with
              stx := mkNode dpSame #[opening.stx, r.stx, closing.stx], stop := closing.stop }
  for f in (← theOperation p) ++ (← formulas p) do
    let holds? ← oneOf? f.stop [["holds"], ["is", "true"]]
    if let some fails ← oneOf? f.stop [["does", "not", "hold"], ["is", "not", "true"], ["is", "false"], ["fails"]] then
      found := found.push { fails with
        stx := mkNode dpNot #[fails.stx, mkNode dpTerm #[f.stx, noWords]], cost := f.cost }
    -- A number is not a proposition, so "6 is divisible by 2 and 3" has one reading.
    unless f.stx.isOfKind `num do
      found := found.push { f with stx := mkNode dpTerm #[f.stx, holds?.elim noWords (·.stx)], stop := holds?.elim f.stop (·.stop) }
    for v in ← predicate f.stop (isPlural := false) do
      found := found.push { v with
        stx := mkNode dpSays #[mkNullNode #[f.stx], v.stx], cost := f.cost + v.cost }
  if found.isEmpty || !(← read).concepts.nodes.isEmpty then
    for fs in ← listOf formulas ["and"] p do
      let asProps (k : SyntaxNodeKind) :=
        mkNode k (fs.stx.getArgs.mapIdx fun i s => if i % 2 == 0 then mkNode dpTerm #[s, noWords] else s)
      if let some not_ ← oneOf? fs.stop [["cannot", "both", "hold"], ["do", "not", "both", "hold"], ["are", "not", "both", "true"]] then
        found := found.push { not_ with stx := mkNode dpNot #[not_.stx, asProps dpAnd], cost := fs.cost }
      if (← oneOf? fs.stop [["together", "imply"]]).isSome then
        found := found.push { fs with stx := asProps dpAnd }
      if let some hold ← oneOf? fs.stop [["both", "hold"], ["both", "are", "true"], ["are", "both", "true"], ["hold"], ["are", "true"]] then
        found := found.push { hold with
          stx := mkNode dpSame #[noWords, asProps dpAnd, hold.stx], cost := fs.cost }
      for v in ← predicate fs.stop (isPlural := true) do
        found := found.push { v with stx := mkNode dpSays #[fs.stx, v.stx], cost := fs.cost + v.cost }
  let result := found.take maxReadings
  modify fun m => { m with simple := m.simple.insert key result }
  return result
where
  closingOf (c : Context) (p : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
    let input := c.parser.inputString
    let mut depth := 0
    let mut q := p
    while q < c.limit do
      if q.get input == '(' then depth := depth + 1
      if q.get input == ')' then
        depth := depth - 1
        if depth == 0 then return some q
      q := q.next input
    return none

/-- "P and Q and R", or "P or Q or R". -/
private partial def chain (p : String.Pos.Raw) : ReadM (Array Reading) := do
  flat <$> (← simple p).mapM fun first => go none #[first.stx] first
where
  finish (kind? : Option SyntaxNodeKind) (parts : Array Syntax) (r : Reading) : Reading :=
    match kind? with
    | some kind => { r with stx := mkNode kind parts }
    | none => r
  go (kind? : Option SyntaxNodeKind) (parts : Array Syntax) (last : Reading) : ReadM (Array Reading) := do
    let some word ← oneOf? last.stop [["and", "that"], ["and"], ["or"]] | return #[finish kind? parts last]
    if stepWords.contains (← wordAt word.stop) then return #[finish kind? parts last]
    let kind := if word.stx[0].getAtomVal == "or" then dpOr else dpAnd
    let next ← openEnded word.stop
    if next.isEmpty then return #[finish kind? parts last]
    if kind?.any (· != kind) then
      ambiguous word.stop
        "'and' and 'or' together can be read in two ways. Add a comma or parentheses, as in 'P and Q, or R'"
      return #[]
    flat <$> next.mapM fun n =>
      go (some kind) (parts ++ #[word.stx, n.stx]) { n with cost := last.cost + n.cost }

/-- The next part of a list, which can also be a proposition that goes on to the end. -/
private partial def openEnded (p : String.Pos.Raw) : ReadM (Array Reading) :=
  return (← simple p) ++ (← prefixed p)

/-- Chains with a comma before "and" or "or". -/
private partial def list (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let key := (p.byteIdx, (← read).limit.byteIdx)
  if let some known := (← get).lists[key]? then return known
  let chains ← chain p
  let longer ← flat <$> chains.mapM fun first => go none #[first.stx] first
  let result := (longer ++ chains).take maxReadings
  modify fun m => { m with lists := m.lists.insert key result }
  return result
where
  go (kind? : Option SyntaxNodeKind) (parts : Array Syntax) (last : Reading) : ReadM (Array Reading) := do
    let some comma ← sign? last.stop "," | return #[]
    if let some word ← oneOf? comma.stop [["and", "that"], ["and"], ["or"]] then
      if stepWords.contains (← wordAt word.stop) then return #[]
      let kind := if word.stx[0].getAtomVal == "or" then dpOr else dpAnd
      if kind?.any (· != kind) then
        ambiguous word.stop
          "'and' and 'or' together can be read in two ways. Use parentheses to say which is meant"
        return #[]
      let next := (← chain word.stop) ++ (← prefixed word.stop)
      flat <$> next.mapM fun n => do
        let parts := parts ++ #[joined #[comma.stx, word.stx], n.stx]
        let r := { n with cost := last.cost + n.cost }
        return (← go (some kind) parts r).push { r with stx := mkNode kind parts }
    else if kind?.isSome then return #[]
    else
      flat <$> (← chain comma.stop).mapM fun n =>
        go none (parts ++ #[mkNullNode #[comma.stx], n.stx]) { n with cost := last.cost + n.cost }

/-- Propositions that start with a word and go on for as long as possible. -/
private partial def prefixed (p : String.Pos.Raw) : ReadM (Array Reading) := do
  match (← wordAt p).decapitalize with
  | "if" => do
    let some if_ ← words? p ["if"] | return #[]
    flat <$> (← proposition if_.stop).mapM fun a => do
      let comma? ← sign? a.stop ","
      let start := comma?.elim a.stop (·.stop)
      let then? ← words? start ["then"]
      if comma?.isNone && then?.isNone then return #[]
      let separator := joined (comma?.toArray.map (·.stx) ++ then?.toArray.map (·.stx))
      return (← proposition (then?.elim start (·.stop))).map fun b => { b with
        stx := mkNode dpIf #[if_.stx[0], a.stx, separator, b.stx], cost := a.cost + b.cost }
  | "for" | "given" => do
    let some for_ ← oneOf? p [["for"], ["given"]] | return #[]
    if let some some_ ← words? for_.stop ["some"] then
      return ← flat <$> (← described some_.stop (named := true)).mapM fun d => do
        let some comma ← sign? d.stop "," | return #[]
        return (← proposition comma.stop).map fun b => { b with
          stx := mkNode dpFor #[b.stx, joined #[for_.stx, some_.stx], mkNullNode #[d.stx]], cost := d.cost + b.cost }
    let some quantifier ← quantifier? for_.stop | return #[]
    let start := { quantifier with stx := joined #[for_.stx, quantifier.stx] }
    flat <$> (← objects quantifier.stop #[]).mapM fun ds => do
      let comma? ← sign? ds.stop ","
      if comma?.isNone && (← wordAt ds.stop) != "there" then return #[]
      let start' := comma?.elim ds.stop (·.stop)
      let have? ← oneOf? start' [["we", "have", "that"], ["we", "have"], ["it", "holds", "that"]]
      let words := comma?.toArray.map (·.stx) ++ have?.toArray.map (·.stx)
      return (← proposition (have?.elim start' (·.stop))).map fun b => { b with
        stx := mkNode dpForEvery #[start.stx, joined (#[ds.stx] ++ words), b.stx]
        cost := ds.cost + b.cost }
  | "there" => do
    if let some start ← oneOf? p [["there", "does", "not", "exist"], ["there", "do", "not", "exist"],
        ["there", "is", "not"]] then
      let article? ← oneOf? start.stop [["an"], ["a"], ["any"]]
      let ds ← described (article?.elim start.stop (·.stop)) (named := article?.isNone)
      return ds.map fun d => { d with
        stx := mkNode dpExists #[joined (#[start.stx] ++ article?.toArray.map (·.stx)), d.stx] }
    let some start ← oneOf? p [["there", "exists"], ["there", "exist"], ["there", "is"], ["there", "are"]]
      | return #[]
    let mut found := #[]
    let counts := [["a", "unique"], ["exactly", "one"], ["one", "and", "only", "one"], ["unique"],
      ["at", "least", "one"], ["an"], ["a"], ["some"], ["no"]]
    let count? ← oneOf? start.stop counts
    if let some count := count? then
      for d in ← described count.stop (named := false) do
        found := found.push { d with stx := mkNode dpExists #[joined #[start.stx, count.stx], d.stx] }
    -- `a` can also be the name of the object.
    if count?.isNone || found.isEmpty then
      for d in ← described start.stop (named := true) do
        found := found.push { d with stx := mkNode dpExists #[start.stx, d.stx], cost := d.cost + 1 }
    return found
  | "it" => do
    let some start ← oneOf? p [["it", "is", "not", "the", "case", "that"], ["it", "is", "not", "true", "that"],
        ["it", "is", "false", "that"]] | return #[]
    return (← proposition start.stop).map fun a => { a with stx := mkNode dpNot #[start.stx, a.stx] }
  | _ => return #[]
where
  quantifier? (p : String.Pos.Raw) : ReadM (Option Reading) := do
    let some q ← oneOf? p [["every"], ["all"], ["any"], ["each"]] | return none
    let some count ← oneOf? q.stop [["two"], ["three"], ["four"]] | return some q
    return some { count with stx := joined #[q.stx, count.stx] }
  /-- "integer n and every set A" -/
  objects (p : String.Pos.Raw) (parts : Array Syntax) : ReadM (Array Reading) := do
    flat <$> (← described p (named := true)).mapM fun d => do
      let parts := parts.push d.stx
      let here := { d with stx := mkNullNode parts }
      let comma? ← sign? d.stop ","
      let some and_ ← words? (comma?.elim d.stop (·.stop)) ["and"] | return #[here]
      let quantifier? ← quantifier? and_.stop
      let separator := joined (comma?.toArray.map (·.stx) ++ #[and_.stx] ++ quantifier?.toArray.map (·.stx))
      let more ← objects (quantifier?.elim and_.stop (·.stop)) (parts.push separator)
      return (more.map fun m => { m with cost := m.cost + d.cost }).push here

private partial def proposition (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let key := (p.byteIdx, (← read).limit.byteIdx)
  if let some known := (← get).propositions[key]? then return known
  let opened ← prefixed p
  let lists ← list p
  -- "P for all x" says `P` first.
  let trailing ← flat <$> lists.mapM fun a => do
    let some for_ ← words? (((← sign? a.stop ",").map (·.stop)).getD a.stop) ["for"] | return #[]
    let some quantifier ← oneOf? for_.stop [["every"], ["all"], ["any"], ["each"], ["some"]] | return #[]
    return (← described quantifier.stop (named := true)).map fun d => { d with
      stx := mkNode dpFor #[a.stx, joined #[for_.stx, quantifier.stx], mkNullNode #[d.stx]], cost := a.cost + d.cost }
  let related ← flat <$> lists.mapM fun a => do
    let words := [["if", "and", "only", "if"], ["iff"], ["exactly", "when"], ["precisely", "when"],
      ["only", "if"], ["only", "when"], ["implies", "that"], ["implies"], ["together", "imply"],
      ["whenever"], ["provided", "that"], ["provided"], ["if"], ["when"]]
    let some word ← oneOf? a.stop words | return #[a]
    let kind := match word.stx.getArgs.toList.map (·.getAtomVal) with
      | ["if", "and", "only", "if"] | ["iff"] | ["exactly", "when"] | ["precisely", "when"] => dpIff
      | ["if"] | ["when"] | ["whenever"] | ["provided"] | ["provided", "that"] => dpWhenever
      | _ => dpImplies
    let next ← if kind == dpImplies then proposition word.stop
      else pure ((← prefixed word.stop) ++ (← list word.stop))
    if next.isEmpty then return #[a]
    if kind == dpIff then
      for n in next do
        if (← oneOf? n.stop words).isSome then
          ambiguous n.stop "this can be read in two ways. Use parentheses to say which is meant"
          return #[]
    return next.map fun b => { b with stx := mkNode kind #[a.stx, word.stx, b.stx], cost := a.cost + b.cost }
  let result := (opened ++ trailing ++ related).take maxReadings
  modify fun m => { m with propositions := m.propositions.insert key result }
  return result

end

/-! ## Parsers for Lean -/

/-- Where the sentence that `p` is in ends: at a full stop, or a bracket that was opened before. -/
private partial def sentenceEnd (input : String) (p limit : String.Pos.Raw) : String.Pos.Raw :=
  go p 0
where
  go (q : String.Pos.Raw) (depth : Nat) : String.Pos.Raw :=
    if !(q < limit) then limit else
    let c := q.get input
    let next := q.next input
    if "([{⟨".contains c then go next (depth + 1)
    else if ")]}⟩".contains c then if depth == 0 then q else go next (depth - 1)
    else if c == '.' && depth == 0 && (!(next < limit) || (next.get input).isWhitespace) then q
    else go next depth

/-- Keep the longest readings, with the likeliest first. -/
private def best (rs : Array Reading) : Array Reading :=
  let stop := rs.foldl (fun stop r => if r.stop > stop then r.stop else stop) 0
  let longest := rs.filter (·.stop == stop)
  let distinct := longest.foldl (init := #[]) fun out r => if out.any (·.stx == r.stx) then out else out.push r
  distinct.insertionSort (·.cost < ·.cost)

private def readWith (what : String) (kind : SyntaxNodeKind) (reader : String.Pos.Raw → ReadM (Array Reading)) :
    ParserFn := fun c s =>
  let limit := sentenceEnd c.inputString s.pos c.endPos
  let context : Context := { parser := c, state := s, concepts := getConcepts c.env, limit }
  let (readings, memo) := (reader s.pos).run context |>.run {}
  let readings := best readings
  match readings.toList, memo.ambiguity? with
  | [], some (pos, message) => { s with pos }.mkUnexpectedError message [] false
  | [], none => s.mkError what
  | r :: rest, ambiguity? =>
    match ambiguity? with
    | some (pos, message) =>
      if pos ≥ r.stop then { s with pos }.mkUnexpectedError message [] false else done s r rest
    | none => done s r rest
where
  done (s : ParserState) (r : Reading) (rest : List Reading) : ParserState :=
    let inner := if rest.isEmpty then r.stx else
      mkNode choiceKind (#[r.stx] ++ (rest.map (·.stx)).toArray)
    -- How likely each reading is, for the ones that Lean has to decide between.
    let costs := (r :: rest).map (·.cost)
    let rank := costs.eraseDups.toArray
    let inner := if rest.isEmpty then inner else
      mkNode choiceKind (inner.getArgs.zip costs.toArray |>.map fun (stx, cost) =>
        mkNode (.num `Distill.English.dpRank ((rank.idxOf? cost).getD 0)) #[stx])
    { s with pos := r.stop, stxStack := s.stxStack.push (mkNode kind #[inner]) }

/-- A proposition in English. -/
def propositionParser : Parser where
  fn := readWith "a proposition" dpProp proposition
  info := { firstTokens := .unknown }

/-- What comes after "Let X be a": "compact set", "finite subset of B", "function from A to B". -/
def descriptionParser : Parser where
  fn := readWith "a description" `Distill.English.dnpDescription (described · (named := false))
  info := { firstTokens := .unknown }

/-- What comes after "Let" or "for every": "x ∈ A", "an even integer n". -/
def objectsParser : Parser where
  fn := readWith "an object" `Distill.English.dnpDescription (described · (named := true))
  info := { firstTokens := .unknown }

open PrettyPrinter in
@[combinator_parenthesizer propositionParser, combinator_parenthesizer descriptionParser,
  combinator_parenthesizer objectsParser]
def propositionParser.parenthesizer : Parenthesizer := Parenthesizer.visitToken
open PrettyPrinter in
@[combinator_formatter propositionParser, combinator_formatter descriptionParser,
  combinator_formatter objectsParser]
def propositionParser.formatter : Formatter := Formatter.visitAtom Name.anonymous

end Distill.English
