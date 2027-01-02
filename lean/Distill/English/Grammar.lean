import Distill.Core.Concepts
import Distill.Core.Letters
import Distill.English.Nodes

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
             | related ["for" ("every" | "all" | "some" | …) described]
related     := list [("implies" | "whenever" | "if and only if" | …) list]
             | related (", and" related)*
list        := chain | chain ("," chain)* ", and" chain | chain ("," chain)* ", or" chain
chain       := simple ("and" simple)* | simple ("or" simple)*
simple      := formula ["holds"] | subject predicate | name ("," name)* "∈" formula [predicate]
             | "the previous" number noun ["are true"] | "neither" simple "nor" simple
             | "either" … "or" … | "both" … "and" … | "(" proposition ")" | "not" simple
subject     := formula | "the" noun name | formula ("," formula)* ("and" | "or") formula
             | ("every" | "no" | "some" | …) described
predicate   := ("is" | "are") ["not"] (adjectives | ["a"] described)
             | ["does not"] verb | "satisfies" proposition
described   := adjectives noun names [relation] adjectives* [("such that" | "with") proposition | "that" predicate]
```

**What binds more tightly** is lower in this list, so "P and Q implies R" is (P and Q) implies R.
A comma before "and" or "or" makes it bind less: "P and Q, or R" is (P and Q) or R. "if", "for every"
and "there exists" go on for as long as possible: "if P, then Q and R" is if P, then (Q and R). They end
where another one starts that is not about the same objects (`outOfScope?`), so "if P then Q, and if R
then S" says two things.

**What can be read in two ways** is an error that says so, and never a guess: "P and Q or R" without a
comma, "P, and Q implies R", "x is not in A and B".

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
  "exactly", "precisely", "when", "provided", "together", "such", "that", "which", "for", "there", "satisfying", "exists",
  "unless", "imply", "must", "can", "cannot", "where", "were", "would"]

/-- Words of the sentences that a proposition can be in: "x ∈ A by …", "x ∈ A, so …". -/
private def sentenceWords : Std.HashSet String := .ofList [
  "by", "since", "because", "as", "from", "with", "into", "so", "hence", "thus", "therefore", "whence",
  "consequently", "gives", "yields", "proves", "shows", "giving", "yielding", "proving", "showing",
  "also", "we", "still", "already", "clearly", "certainly", "immediately", "directly", "obviously",
  "evidently", "indeed", "likewise", "similarly", "symmetrically", "moreover", "furthermore",
  "however", "plainly", "simply", "naturally", "trivially", "automatically", "unconditionally",
  "equivalently", "again", "easily", "readily", "always", "separately", "be", "work", "works"]

/-- Words that start a remark in parentheses after a formula: "x ∈ A (by assumption)". -/
private def remarkWords : Std.HashSet String := .ofList [
  "by", "since", "as", "because", "from", "which", "so", "hence", "thus", "therefore", "whence",
  "giving", "yielding", "proving", "showing"]

/-- Words after "and" that start another step instead of another proposition. -/
private def stepWords : Std.HashSet String := .ofList [
  "therefore", "thus", "hence", "so", "let", "take", "fix", "suppose", "assume", "we", "contradiction"]

/-- Words that can come after the names of some objects: "for every x, y such that P". -/
private def afterNames : Std.HashSet String := .ofList [
  "and", "or", "such", "with", "in", "where", "if", "is", "are", "be", "satisfying", "satisfy", "so", "for", "there",
  "with", "which", "that", "then", "implies", "whenever"]

/-- Words that start a proposition, and so are not the name of a function in `every x`. -/
private def openingWords : Std.HashSet String := .ofList [
  "there", "every", "each", "no", "neither", "either", "both", "some", "all", "any", "it", "not", "at", "exactly", "of"]

private def quantifiers : Std.HashSet String := .ofList ["every", "all", "any", "each"]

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
  /-- Of readings that cost the same, those with less doubt are kept if there are too many. This does not
  choose between them: only types can. -/
  doubt : Nat := 0
  deriving Inhabited

private structure Context where
  parser : ParserContext
  state : ParserState
  concepts : ConceptState
  /-- What is read ends here at the latest. -/
  limit : String.Pos.Raw
  /-- These are facts, and what follows from them comes after: "since P, x ∈ A" is not about `P, x ∈ A`. -/
  areFacts : Bool := false
  /-- Where the proposition starts that is all of this, if one does. -/
  start? : Option String.Pos.Raw := none

private structure Memo where
  formulas : Std.HashMap (Nat × Nat) (Array Reading) := {}
  propositions : Std.HashMap (Nat × Nat) (Array Reading) := {}
  lists : Std.HashMap (Nat × Nat) (Array Reading) := {}
  simple : Std.HashMap (Nat × Nat) (Array Reading) := {}
  nouns : Std.HashMap (Nat × Nat × Bool × Option Bool) (Array (Reading × Bool)) := {}
  /-- What is wrong with the sentence, if it cannot be read past this place. -/
  problem? : Option (String.Pos.Raw × String) := none

private abbrev ReadM := ReaderT Context (StateM Memo)

/-- What it costs to read words that nobody knows. Any other reading is better. -/
private def unknownCost := 100

/-- Readings beyond this many are dropped, if they all end at the same place. Real sentences have a few. -/
private def maxReadings := 12

/-- The best readings for each place where one ends. So a long sentence does not have more and more of
them, and what is dropped can never be the only way to go on. -/
private def trimBy (reading : α → Reading) (xs : Array α) : Array α := Id.run do
  let mut count : Std.HashMap Nat Nat := {}
  let mut kept := #[]
  let isBetter (x y : α) : Bool :=
    let (x, y) := (reading x, reading y)
    x.cost < y.cost || (x.cost == y.cost && x.doubt ≤ y.doubt)
  for x in if xs.size ≤ maxReadings then xs.toList else xs.toList.mergeSort isBetter do
    let stop := (reading x).stop.byteIdx
    let n := count.getD stop 0
    if n < maxReadings then
      kept := kept.push x
      count := count.insert stop (n + 1)
  return kept

private def trim (rs : Array Reading) : Array Reading := trimBy id rs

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

/-- Where `- `, `1. `, `(1) ` or `(i) ` ends, if there is one at `p`. -/
def bulletAt? (input : String) (p : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
  let isSpace (q : String.Pos.Raw) := q.get input == ' '
  if p.get input == '-' then
    let q := p.next input
    return if isSpace q then some q else none
  let isBracketed := p.get input == '('
  let mut q := if isBracketed then p.next input else p
  let start := q
  while !q.atEnd input && (q.get input).isAlphanum do q := q.next input
  let word := start.extract input q
  let isNumber := word.isNat || (word != "" && word.length ≤ 4 && word.toList.all ("ivx".contains ·)) || (isBracketed && word.length == 1)
  unless isNumber && ((if isBracketed then ")" else ".)").contains (q.get input)) do return none
  q := q.next input
  return if isSpace q then some q else none

/-- What ends the first part of a sentence: a comma, or a colon before a formula, as in "For every integer n: P" and "If P, then: Q". A type
comes after a colon, too, so both ways to read it are tried where a name is before it. Before a list of laws,
it does not end anything: `- a` is no negative number there. -/
private def pause? (p : String.Pos.Raw) : ReadM (Option Reading) := do
  if let some comma ← sign? p "," then return some comma
  let some colon ← sign? p ":" | return none
  let c ← read
  -- The next thing is somewhere else: atoms go over the space after them.
  let after := p + ":"
  let next ← skipSpace after
  let isOnNextLine := (after.extract c.parser.inputString next).any (· == '\n')
  let isBeforeList := isOnNextLine && (bulletAt? c.parser.inputString next).isSome
  return if after < c.limit && (after.get c.parser.inputString).isWhitespace && !isBeforeList then some colon else none

private def joined (parts : Array Syntax) : Syntax :=
  mkNullNode (parts.flatMap fun p => if p.isOfKind nullKind then p.getArgs else #[p])

private def noWords : Syntax := mkNullNode

/-- Say what is wrong with the sentence at `p`, in case nothing is found that goes on after it. -/
private def problem (p : String.Pos.Raw) (message : String) : ReadM Unit :=
  modify fun m => if m.problem?.any (p ≤ ·.1) then m else { m with problem? := some (p, message) }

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

/-- `parse` for the text from `start` to `stop`. The cache does not know where a text ends, so this starts with an empty one:
what was read before could go beyond `stop`. -/
def runWithin (c : ParserContext) (s : ParserState) (parse : ParserFn) (start stop : String.Pos.Raw) (h : stop ≤ c.endPos) :
    ParserState :=
  parse (c.setEndPos stop (Nat.le_trans h c.endPos_valid))
    { s with pos := start, stxStack := .empty, errorMsg := none, recoveredErrors := #[], cache := initCacheForInput c.inputString }

/-- What a formula in a sentence cannot be, and what its signs stand for: "a | b", which `Syntax.lean` gives the precedence of `a ∣ b`, is that
from here on, and `{n}` is a set and no structure. -/
private partial def onPaper (stx : Syntax) : Syntax := match stx with
  | .node info `Distill.English.dividesBar args =>
    let (a, bar, b) := (args[0]!, args[1]!, args.back!)
    let sign : Syntax := .atom (match bar.getRange? with
      | some r => .synthetic r.start r.stop (canonical := true)
      | none => .none) "∣"
    .node info `«term_∣_» #[onPaper a, sign, onPaper b]
  | .node info `Distill.English.timesOnPaper #[a, .atom sign _, b] => .node info `Distill.English.paperProduct #[onPaper a, .atom sign "×", onPaper b]
  | .node info `Distill.English.minusOnPaper #[a, .atom sign _, b] => .node info `«term_\_» #[onPaper a, .atom sign "\\", onPaper b]
  | .node info kind args =>
    let args := args.map onPaper
    if kind != choiceKind then .node info kind args else
    match args.filter (!·.isOfKind ``Lean.Parser.Term.structInst) with
    | #[] => .node info kind args
    | #[only] => only
    | others => .node info kind others
  | _ => stx

/-- `{2n | n}` is a set that nobody can read, and not the set with "2n divides n" in it. -/
private partial def hasBarInBraces (stx : Syntax) : Bool := match stx with
  | .node _ _ args =>
    let isBar (s : Syntax) := s.isOfKind `Distill.English.dividesBar
    (args[0]?.any (·.isToken "{") && args.any fun a => isBar a || (a.isOfKind nullKind && a.getArgs.any isBar)) || args.any hasBarInBraces
  | _ => false

/-- In a sentence, `×` is the sign of `timesOnPaper` in `Syntax.lean`, with the precedence that it has on paper: for Lean it is about types, and
`A × C ⊆ B × C` would be `A × (C ⊆ B) × C`. If the author has a notation with `×`, that one counts. The sign that stands for it is as long as `×`,
since Lean goes on reading behind it, and is one that nobody writes: Unicode has U+0091 for private use.
In the same way, `∖` is the sign of `minusOnPaper`. -/
private def tokensOnPaper (c : ParserContextCore) : TokenTable :=
  let known (sign : String) := (((getParserCategory? c.env `term).bind (·.tables.trailingTable.get? (.mkSimple sign))).getD []).length
  let tokens := if known "×" == 1 then c.tokens.insert "×" "\u0091" else c.tokens
  if known "∖" == 0 then tokens.insert "∖" "\ue05c" else tokens

/-- Read what Lean's parser `parse` reads, if it is not empty and ends at `stop`. -/
private def parseLean (parse : ParserFn) (p stop : String.Pos.Raw) (mustReach : Bool) :
    ReadM (Option Reading) := do
  let { parser, state, .. } ← read
  let some fits := (if h : stop ≤ parser.endPos then some (PLift.up h) else none) | return none
  -- What stands in braces is read as a sentence inside of one, and in a file of Lean it is Lean's.
  let read (noBar : Bool) : Option Reading :=
    let s := runWithin parser state (fun c s =>
      let s := adaptUncacheableContextFn (fun c =>
        { c with tokens := tokensOnPaper c, options := (c.options.setBool `distill.inSentence true).setBool `distill.noBar noBar }) parse c s
      if s.hasError then s else whitespace c s) p stop fits.down
    if s.hasError || !s.recoveredErrors.isEmpty || s.stxStack.size != 1 || s.pos ≤ p || (mustReach && s.pos < stop) then none
    else if hasBarInBraces s.stxStack.back then none
    else some { stx := onPaper s.stxStack.back, stop := s.pos }
  -- A notation of the author with bars, such as `|a|`, comes before the bar that says "divides".
  if !(p.extract parser.inputString stop).contains '|' then return read true
  return match read true, read false with
    | some own, some divides => some (if own.stop ≥ divides.stop then own else divides)
    | own?, divides? => own? <|> divides?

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
        if let some r ← parseLean (categoryParser `term 0).fn p stop (mustReach := false) then
          if !isEnd && r.stop < stop then continue
          -- It is unusual for a formula to go past a word that can follow it.
          unless found.any (·.stop == r.stop) do
            found := found.push { r with stx := powersOnPaper r.stx, cost := 2 * found.size }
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

/-- `x`, `k₁` or `x'`: a name that cannot be a word with a mistake in it. -/
private def looksLikeVariable (stx : Syntax) : Bool := isOneLetter stx.getId.toString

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
    let separator := joined (comma?.toArray.map (·.stx) ++ and?.toArray.map (·.stx))
    let start := and?.elim afterComma (·.stop)
    -- "for every x in A, and every y in B"
    let word ← wordAt start
    if quantifiers.contains word then return found
    -- "a natural number n and a set A"
    if word == "a" || word == "an" then
      let next ← wordAt (← skipSpace (start + word))
      if next.length > 1 && !afterNames.contains next then return found
    let some next ← name? start | return found
    -- "for some integer k, absurd." does not end in a second integer: beside a letter, a word at the end of a sentence is no name.
    let isWord (stx : Syntax) := (stx.getId.toString.toList.takeWhile (·.isAlpha)).length > 1
    let input := (← read).parser.inputString
    let isPlural := parts[0]?.any fun first => (first.getPos?.map fun p =>
      ((String.Pos.Raw.extract input 0 p).trimAsciiEnd.toString.endsWith "s")).getD false
    if !isPlural && parts[0]?.any (fun first => first.isIdent && !isWord first) && next.stx.isIdent && isWord next.stx then
      let rest ← skipSpace next.stop
      if !(rest < (← read).limit) || (← sign? rest ".").isSome then return found
    -- "for every x, f a = b" and "for every x, we have that P": the list has ended before the comma.
    if and?.isNone then
      if stepWords.contains (← wordAt start) then return found
      let after ← skipSpace next.stop
      let word ← wordAt after
      if !word.isEmpty && !afterNames.contains word || (← sign? after "(").isSome then return found
    let parts := (parts.push separator).push next.stx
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
  flat <$> (← item p).mapM fun first => go joiners #[first.stx] first.cost first.stop
where
  go (joiners : List String) (parts : Array Syntax) (cost : Nat) (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let comma? ← sign? p ","
    let afterComma := comma?.elim p (·.stop)
    let joiner? ← joiners.findSomeM? fun w => words? afterComma [w]
    if comma?.isNone && joiner?.isNone then return #[]
    if ← introducesAnother (joiner?.elim afterComma (·.stop)) then return #[]
    let separator := joined (comma?.toArray.map (·.stx) ++ joiner?.toArray.map (·.stx))
    flat <$> (← item (joiner?.elim afterComma (·.stop))).mapM fun next => do
      let parts := (parts.push separator).push next.stx
      let cost := cost + next.cost
      -- "and" and "or" do not go into one list.
      let joiners := match joiner? with | some j => [j.stx[0].getAtomVal] | none => joiners
      let more ← go joiners parts cost next.stop
      if joiner?.isSome then return more.push { stx := mkNullNode parts, stop := next.stop, cost }
      else return more

/-- `a = b`, and not `a + b` -/
private def isClaim : Syntax → Bool
  | .node _ _ #[_, .atom _ sign, _] => ["=", "≠", "<", "≤", ">", "≥", "∈", "∉", "⊆", "⊊", "∣", "∧", "∨", "→", "↔"].contains sign.trimAscii.toString
  | _ => false

/-- How many of `[P, word, Q, word, …]` hold: "at least one of them", "not two of them", or both. It is said with "and", "or" and "not", so that all
that Distill knows and checks about those is also true of "exactly one of". -/
private def howMany (parts : Array Syntax) (atLeastOne atMostOne : Bool) : Syntax := Id.run do
  let claims := (Array.range parts.size).filterMap fun i => if i % 2 == 0 then parts[i]? else none
  let mut all := if atLeastOne then #[(mkNode dpOr parts).raw] else #[]
  if atMostOne then
    for i in [0:claims.size] do
      for j in [i + 1:claims.size] do
        all := all.push (mkNode dpNot #[noWords, mkNode dpAnd #[claims[i]!, noWords, claims[j]!]])
  if let #[one] := all then return one
  return mkNode dpAnd ((all.flatMap fun claim => #[claim, noWords]).pop)

/-- "P, and Q" with a comma is two things, but "P, Q, and R" is one list. So "P, and Q implies R" does not say what implies `R`. -/
private def isPair (stx : Syntax) : Bool := stx.getNumArgs == 3 && [dpAnd, dpOr].any stx.isOfKind && hasWord stx[1] [","]
private def unclear := "this can be read in two ways. Use parentheses to say which is meant"

/-- "P or Q, but not both", for each reading of "P or Q" -/
private partial def butNotBoth (readings : Array Reading) : ReadM (Array Reading) := do
  let mut found := #[]
  for r in readings do
    let some parts := twoOf? r.stx | continue
    let start := ((← sign? r.stop ",").map (·.stop)).getD r.stop
    let some words ← oneOf? start [["but", "not", "both", "of", "them"], ["but", "not", "both"], ["and", "not", "both"]] | continue
    found := found.push { r with stx := mkNode dpSame #[noWords, howMany parts true true, words.stx], stop := words.stop }
  return found
where
  /-- `[P, "or", Q]` in "P or Q", "either P or Q" and "m or n is even" -/
  twoOf? (stx : Syntax) : Option (Array Syntax) :=
    if stx.isOfKind dpSame && hasWord stx[0] ["either"] then twoOf? stx[1]
    else if stx.isOfKind dpOr && stx.getNumArgs == 3 then some stx.getArgs
    else if stx.isOfKind dpSays && stx[0].getNumArgs == 3 && hasWord stx[0][1] ["or"] then
      some #[stx.setArg 0 (mkNullNode #[stx[0][0]]), stx[0][1], stx.setArg 0 (mkNullNode #[stx[0][2]])]
    else if stx.isOfKind dpSays && stx[0].getNumArgs == 1 && stx[1].isOfKind dvAdjectives && !hasWord stx[1][0] ["not"] &&
        !hasWord stx[1][0] ["neither"] && stx[1][1].getNumArgs == 3 && hasWord stx[1][1][1] ["or"] then
      let says (a : Syntax) := stx.setArg 1 (stx[1].setArg 1 (mkNullNode #[a]))
      some #[says stx[1][1][0], stx[1][1][1], says stx[1][1][2]]
    else none

/-- Something is said of "A and B" here, and not of both one after another. -/
private def hasBareAnd (stx : Syntax) : Bool :=
  (stx.find? fun s => s.isOfKind dcSlot && !s[0].isOfKind nullKind &&
    (s.getArgs.any fun words => words.isOfKind nullKind && hasWord words ["and"])).isSome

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
  return #[{ stx := mkNode dcUnknown atoms, stop := pos, cost := unknownCost }]

/-- Lean reads "the square of 3 = 9" with `3 = 9` in the slot. This is the square of `3`, and then `= 9`. -/
private def relationOutOfSlot? (operation : Syntax) : Option Syntax := do
  let concept := operation[1]
  let slot ← concept.getArgs.back?
  guard (slot.isOfKind dcSlot)
  let .node _ _ #[left, .atom .., _] := slot.getArgs.back! | none
  let value := concept.setArgs (concept.getArgs.pop.push (slot.setArgs (slot.getArgs.pop.push left)))
  return slot.getArgs.back!.setArg 0 (operation.setArg 1 value)

private def hasSlot (stx : Syntax) : Bool := stx.getArgs.any (·.isOfKind dcSlot)

/-- Words that say that an object can be any object of its kind, which `Let` means anyway. -/
private def anyWords : Std.HashSet String := .ofList ["arbitrary", "given", "fixed", "certain", "particular"]

/-! ### Where "if", "for every" and "there exists" end -/

/-- What the slots in `stx` introduce, and `stx` with only the names: "a set X" and "subsets of X". Whoever introduces an object with such a
phrase introduces these before it. In a claim, "A is a subset of a set X" would say that there is such a set, so there they stay and are refused. -/
partial def introducedInSlots (stx : Syntax) : Array Syntax × Syntax :=
  if stx.isOfKind objectInSlot then
    let (before, new) := introducedInSlots stx[0]
    -- Two readings of a phrase introduce the same object once.
    (if before.any (·.structEq new) then before else before.push new, new[2][0])
  else match stx with
    | .node info kind args =>
      let parts := args.map introducedInSlots
      let all := parts.foldl (init := #[]) fun all (before, _) => all ++ before.filter fun d => !all.any (·.structEq d)
      (all, .node info kind (parts.map (·.2)))
    | _ => (#[], stx)

/-- A claim that is about every object that a slot in it introduces: "for every subset A of a set X, P" is about every set `X`. That is so for the claim
itself and for what it says in the end, as in "if P, then for every …". Anywhere else, such as in "if for all subsets A of a set X, P, then Q", it is
not clear whether `Q` is about this `X`. There the object stays and is refused. -/
partial def withObjectsOfClaim (claim : Syntax) : Syntax :=
  if claim.isOfKind dpForEvery then
    let (before, objects) := introducedInSlots claim[1]
    before.foldr (init := (claim.setArg 1 objects).setArg 2 (withObjectsOfClaim claim[2])) fun d rest => mkForEvery #[d] rest
  else if claim.isOfKind dpIf then claim.setArg 3 (withObjectsOfClaim claim[3])
  else if claim.isOfKind dpImplies then claim.setArg 2 (withObjectsOfClaim claim[2])
  else if [choiceKind, dpProp, `Distill.English.dpProposition].contains claim.getKind || claim.getKind matches .num .. then
    claim.setArgs (claim.getArgs.map withObjectsOfClaim)
  else claim

/-- Whether `stx` says something about one of these objects. -/
private partial def mentions (names : Array Name) (stx : Syntax) : Bool :=
  if names.isEmpty then false
  else if stx.isIdent then names.contains stx.getId || names.contains stx.getId.getRoot
  else
    let own := (Claim.of stx).objects.flatMap namesOf
    let names := names.filter (!own.contains ·)
    stx.getArgs.any (mentions names)

/-- The names in `stx` that something else can be about, too: `B` in "for every x ∈ A, x ∈ B", and `A`, but not `x`. In "there is x ∈ A", it is, since a
reader goes on with the `x` that there is. -/
partial def freeNames (stx : Syntax) : Array Name :=
  if stx.isIdent then #[stx.getId] else
  let own := match Claim.of stx with
    | .thereIs .some .. | .says (some .some) .. => #[]
    | claim => claim.objects.flatMap namesOf
  (stx.getArgs.flatMap freeNames).filter (!own.contains ·)

/-- `[P, words, Q, …]` as one node. `P and Q` in a list of "and" is two items of it. -/
private def mkList (kind : SyntaxNodeKind) (parts : Array Syntax) : Syntax :=
  if parts.size == 1 then parts[0]! else
  mkNode kind (parts.flatMap fun p => if p.isOfKind kind then p.getArgs else #[p])

/-- "if", "for every" and "there exists" go on for as long as possible, but another one that says
nothing about the same objects is a claim of its own: "for every x ∈ A, x ∈ B, and for every x ∈ B, x ∈ A".
Returns what is still about `names`, and what is not, with the words between them. `openers` are the
kinds of propositions that can start the second part, and with `comma` any other can after a comma. -/
private partial def outOfScope? (names : Array Name) (openers : List SyntaxNodeKind) (body : Syntax)
    (comma : Bool := false) : Option (Syntax × Syntax × Syntax) := do
  if body.isOfKind dpIf then
    let (inside, words, outside) ← outOfScope? names (openers.filter (· == dpForEvery)) body[3]
    return (body.setArg 3 inside, words, outside)
  guard (body.isOfKind dpAnd)
  let parts := body.getArgs
  for i in [2:parts.size:2] do
    if openers.any parts[i]!.isOfKind || (comma && hasWord parts[i - 1]! [","]) then
      let rest := parts.extract i parts.size
      if !rest.any (mentions names) then
        return (mkList dpAnd (parts.extract 0 (i - 1)), parts[i - 1]!, mkList dpAnd rest)
  let (inside, words, outside) ← outOfScope? names openers parts.back!
  return (mkList dpAnd (parts.pop.push inside), words, outside)

/-- Make a node with `body`, except for what is not in its scope. -/
private def withScope (names : Array Name) (openers : List SyntaxNodeKind) (body : Syntax)
    (make : Syntax → Syntax) (comma : Bool := false) : Syntax :=
  match outOfScope? names openers body comma with
  | some (inside, words, outside) => mkList dpAnd #[make inside, words, outside]
  | none => make body

/-- Make a node with a condition on objects, except for what is not about them: "there is an integer k such that n = 2k, if and only if n is even". On paper,
what comes after "if and only if" and "implies" belongs to the condition only if it says something of the objects. -/
private partial def withCondition (names : Array Name) (condition : Syntax) (make : Syntax → Syntax) : Syntax :=
  if [dpIff, dpImplies, dpWhenever, dpUnless].any condition.isOfKind && mentions names condition[0] && !mentions names condition[2] then
    condition.setArg 0 (withCondition names condition[0] make)
  else withScope names [dpExists] condition make

/-- Ways to say how a sentence goes on, and what each means. -/
private def relations : List (List String × SyntaxNodeKind) := [
  (["if", "and", "only", "if"], dpIff), (["iff"], dpIff), (["exactly", "when"], dpIff),
  (["precisely", "when"], dpIff), (["only", "if"], dpImplies), (["only", "when"], dpImplies),
  (["implies", "that"], dpImplies), (["implies"], dpImplies), (["together", "imply"], dpImplies),
  (["imply", "that"], dpImplies), (["imply"], dpImplies), (["whenever"], dpWhenever),
  (["provided", "that"], dpWhenever), (["provided"], dpWhenever), (["if"], dpWhenever),
  (["when"], dpWhenever), (["unless"], dpUnless)]

/-- "in positive integers", and where it ends -/
private def inNumbers (p : String.Pos.Raw) : ReadM (Syntax × String.Pos.Raw) := do
  let kinds := [["in", "positive", "integers"], ["in", "nonnegative", "integers"], ["in", "integers"], ["in", "positive", "natural", "numbers"],
    ["in", "natural", "numbers"], ["in", "positive", "whole", "numbers"]]
  match ← oneOf? p kinds with
  | some r => return (mkAtomFrom r.stx (" ".intercalate ((r.stx.getArgs.toList.drop 1).map (·.getAtomVal))), r.stop)
  | none => return (mkAtom "", p)

-- What can be read in a slot is anything that can be read, so all of this is one recursion, and Lean compiles it in one piece.
set_option maxHeartbeats 800000 in
mutual

/-- What can fill a slot: a formula, several, or a kind of object as in "set of integers". -/
private partial def slotValues (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let objects ← theOperation p
  let kinds := (← concept .noun p).filterMap fun (r, isType) =>
    if isType then some { r with stx := mkNode dcSlot #[r.stx] } else none
  let one := (← formulas p).map fun r =>
    let isKind := kinds.any (·.stop == r.stop)
    { r with stx := mkNode dcSlot #[r.stx], cost := r.cost + if isKind then 2 else 0 }
  -- In "since 2 divides p, 2 = 1 or 2 = p" the number that 2 divides is `p`.
  let several := (← listOf formulas ["and", "or"] p).filterMap fun r =>
    if (r.stx.getArgs.extract 1 r.stx.getNumArgs).any isClaim then none
    else some { r with stx := mkNode dcSlot r.stx.getArgs, cost := r.cost + 1 }
  let mut paired := #[]
  for (first, joiner) in [("both", "and"), ("either", "or"), ("neither", "nor")] do
    if let some first ← words? p [first] then
      paired := paired ++ (← listOf formulas [joiner] first.stop).map fun r =>
        { r with stx := mkNode dcSlot (#[first.stx] ++ r.stx.getArgs) }
  let introduced ← newObject p
  -- "a set X" is no function `a` with two arguments.
  let isArticle (s : Syntax) := s matches .ident _ _ `a _ || s matches .ident _ _ `an _
  -- In "a finite set X" as well, also if nobody knows the word "finite".
  let isBeforeWord (s : Syntax) := s.isOfKind ``Lean.Parser.Term.app && isArticle s[0] && s[1][0].isIdent && !looksLikeVariable s[1][0]
  -- "even integers" is no function `even` of something called `integers`. Only one word can be a name: `even`, if the author has an object with it.
  let words ← plainObjects p
  let isWords (r : Reading) := r.stx.isOfKind ``Lean.Parser.Term.app && words.any (r.stop ≤ ·.stop)
  let one := one.map fun r => if words.any (·.stop == r.stop) then { r with cost := r.cost + 2 } else r
  let isOwn (r : Reading) := !(r.stx.getArgs.any fun a => isWords { r with stx := a }) && (r.stx.find? fun s => isBeforeWord s || (isArticle s && !introduced.isEmpty)).isNone
  return kinds ++ (objects.map fun r => { r with stx := mkNode dcSlot #[r.stx] }) ++ introduced ++ (one ++ several ++ paired).filter isOwn

/-- "a set X", "a finite set X" -/
private partial def newObject (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let some article ← oneOf? p [["a"], ["an"]] | return #[]
  let mut found := #[]
  let adjectives := (← concept .adjective article.stop).map fun (r, _) => ({ r with stx := mkNullNode #[r.stx] } : Reading)
  for before in adjectives.push { stx := noWords, stop := article.stop } do
    for (noun, _) in ← concept .noun before.stop do
      for xs in ← names noun.stop do
        -- "a function from a set A to B, and C": only one name belongs to "a".
        if xs.stx.getNumArgs == 1 && looksLikeVariable xs.stx[0] then
          let new := mkNode dnpDescribed #[before.stx, mkNullNode #[noun.stx], xs.stx, noWords, noWords, noWords]
          found := found.push { xs with stx := mkNode dcSlot #[mkNode objectInSlot #[new]], cost := before.cost + noun.cost }
  return found

/-- "the square of n" -/
private partial def theOperation (p : String.Pos.Raw) : ReadM (Array Reading) := do
  if let some their ← words? p ["their"] then return ← ofThem their
  let some the ← words? p ["the"] | return #[]
  let operations := (← concept .operation the.stop).map fun (r, _) => { r with
    stx := mkNode `Distill.English.conceptTerm #[mkNullNode #[the.stx[0]], r.stx, noWords] }
  let some set ← oneOf? the.stop [["set", "of", "all"], ["set", "of"]] | return operations
  let saysMore (d : Syntax) := (listItems d[2] ++ d[3].getArgs ++ d[4].getArgs ++ d[5].getArgs).size > 0
  let objects := (← plainObjects set.stop) ++ (← described set.stop (named := false)).filter fun r => saysMore r.stx && r.stx[1].getNumArgs > 0
  return operations ++ objects.map fun r =>
    { r with stx := mkNode setOfObjects #[mkNullNode (the.stx.getArgs ++ set.stx.getArgs), r.stx] }

/-- "their sum" is the sum of the two objects that the sentence before was about. -/
private partial def ofThem (their : Reading) : ReadM (Array Reading) := do
  let nodes := (← read).concepts.nodes
  let word ← wordAt their.stop
  if word.isEmpty then return #[]
  let key := nextSlot (nextWord (nextSlot (nextWord (nextWord WordClass.operation.key word) "of")) "and")
  unless (nodes[key]?).any (!·.done.isEmpty) do return #[]
  let atom ← atomTo their.stop (their.stop + word)
  let slot (x : Name) := mkNode dcSlot #[mkIdentFrom atom.stx x]
  let parts := #[atom.stx, mkAtomFrom atom.stx "of", slot theirFirst, mkAtomFrom atom.stx "and", slot theirSecond]
  return #[{ atom with
    stx := mkNode `Distill.English.conceptTerm #[mkNullNode #[their.stx[0]], mkNode dcOperation parts, noWords] }]

/-- The concepts whose words are at `p`, and whether each can be the type of an object. -/
private partial def concept (wordClass : WordClass) (p : String.Pos.Raw)
    (canName : Bool := false) (isBase : Option Bool := none) (unsaid : List String := []) : ReadM (Array (Reading × Bool)) := do
  -- Words that the sentence leaves out, before `p`.
  let words : Array Syntax := unsaid.toArray.map fun word => .atom .none word
  if wordClass != .noun then return ← go (unsaid.foldl nextWord wordClass.key) words p 0 canName
  -- "sets of sets of integers" asks for the same words again and again.
  let key := (p.byteIdx, (← read).limit.byteIdx, canName, isBase)
  if let some known := (← get).nouns[key]? then return known
  let found ← nouns
  modify fun m => { m with nouns := m.nouns.insert key found }
  return found
where
  nouns : ReadM (Array (Reading × Bool)) := do
  let found ← go wordClass.key #[] p 0 canName
  let found := found ++ (← setsOf p isBase)
  -- "integer pair" is an `IntegerPair`, and not an integer that is called "pair". The longest name counts, wherever it comes from.
  let last (found : Array (Reading × Bool)) : Nat := found.foldl (fun n (r, _) => max n r.stop.byteIdx) 0
  let names ← named p
  if names.isEmpty then return found
  let words ← if canName then go wordClass.key #[] p 0 false else pure found
  return if last (← named p false) > last words then names else found
  /-- Words that are the name of a structure, a class or an inductive type: see `Core/Concepts.lean`. The longest name counts. -/
  named (p : String.Pos.Raw) (canName := canName) : ReadM (Array (Reading × Bool)) := do
    let { parser, .. } ← read
    let mut words : Array String := #[]
    let mut parts : Array Syntax := #[]
    let mut pos := p
    let mut found : Option (Array Name × Array Syntax × String.Pos.Raw) := none
    let namespaces := wordNamespaces parser.currNamespace parser.openDecls
    for _ in [0:6] do
      let word ← wordAt pos
      if word.isEmpty then break
      let atom ← atomTo pos (pos + word)
      words := words.push (if words.isEmpty then word.decapitalize else word)
      parts := parts.push atom.stx
      pos := atom.stop
      let decls := (namesOfWords parser.env namespaces words.toList).filter fun (_, isPlural) => isBase.all (· == isPlural)
      unless decls.isEmpty do found := some (decls.map (·.1), parts, pos)
    let some (decls, said, stop) := found | return #[]
    let isType := decls.any fun decl => (conceptOfName? parser.env decl).any (·.sense == .type)
    let node := said.push (mkNode dcNamed (decls.map (mkIdent ·)))
    let plain := #[({ stx := mkNode dcNoun node, stop }, isType)]
    if !canName then return plain
    return plain ++ (← names stop).map fun called => ({ stx := mkNode dcNoun (node.push (mkNode dcNames called.stx.getArgs)), stop := called.stop }, isType)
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
      let ofTwo := nextSlot (nextWord (nextSlot key) "and")
      let takesTwo := wordClass == .operation && (concepts.nodes[ofTwo]?).any (!·.done.isEmpty)
      for value in ← slotValues p do
        found := found ++
          (← go (nextSlot key) (parts.push value.stx) value.stop (cost + value.cost) canName)
        -- "The union of A, B, and C" is that of `A ∪ B` and `C`. `elabConceptTerm` checks that it could as well be that of `A` and `B ∪ C`.
        let items := listItems value.stx
        if takesTwo && items.size > 2 && (value.stx.getArgs.any fun s => s.isOfKind nullKind && hasWord s ["and"]) then
          let at_ (word : String) := mkAtomFrom value.stx word
          let ofPair (a b : Syntax) : Syntax := .node .none (WordClass.kind wordClass) (parts ++ #[(mkNode dcSlot #[a]).raw, at_ "and", (mkNode dcSlot #[b]).raw])
          let inner := (items.extract 1 (items.size - 1)).foldl (init := items[0]!) fun a b =>
            (mkNode `Distill.English.conceptTerm #[mkNullNode #[at_ "the", at_ "list"], ofPair a b, noWords]).raw
          found := found ++ (← go ofTwo (ofPair inner items.back!).getArgs value.stop (cost + value.cost) canName)
    if canName && node.afterHead then
      for named in ← names p do
        let more ← go key (parts.push (mkNode dcNames named.stx.getArgs)) named.stop cost false
        found := found ++ more.filter fun (r, _) => r.stop > named.stop
    return found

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

private partial def adjective (p : String.Pos.Raw) : ReadM (Array Reading) :=
  return (← concept .adjective p).map (·.1)

/-- An adjective in a list, which can have its own "not": "in A but not in B". -/
private partial def adjectiveInList (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let some not_ ← words? p ["not"] | adjective p
  return (← adjective not_.stop).map fun a => { a with stx := mkNode dvAdjectives #[not_.stx, a.stx] }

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

/-- "even integers" and "primes": some of the objects of a type, where nothing else is said of them -/
private partial def plainObjects (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let mut found := #[]
  for adjectives in ← adjectivesBefore p do
    for (noun, isType) in ← concept .noun adjectives.stop do
      -- "integers" are a type by themselves, and "primes" are some of the numbers.
      if adjectives.stop > p || !(isType || hasSlot noun.stx) then found := found.push { noun with
        stx := mkNode dnpDescribed #[adjectives.stx, mkNullNode #[noun.stx], noWords, noWords, noWords, noWords]
        cost := adjectives.cost + noun.cost }
  return found

/-- "a set of even integers" is a subset of the set of all of them. -/
private partial def setsOf (p : String.Pos.Raw) (isBase : Option Bool) : ReadM (Array (Reading × Bool)) := do
  let mut found := #[]
  for (word, isPlural) in [("set", false), ("sets", true)] do
    unless isBase.all (· == isPlural) do continue
    let some set ← words? p [word, "of"] | continue
    for objects in ← plainObjects set.stop do
      let atom (word : String) := mkAtomFrom set.stx word
      let slot := mkNode dcSlot #[mkNode setOfObjects #[set.stx, objects.stx]]
      found := found.push ({ objects with stx := mkNode dcNoun #[atom "subset", atom "of", slot] }, false)
  return found

/-- See the grammar at the top. `named` if it must name an object, as after "for every". -/
private partial def described (p : String.Pos.Raw) (named : Bool)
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
    if nouns.isEmpty && !ofSubject then
      -- "a positive number": the author does not say of which kind, and is asked about it.
      if let some number := (← words? adjectives.stop ["number"]).or (← words? adjectives.stop ["numbers"]) then
        found := found ++ (← withNames #[adjectives.stx, noWords] { number with cost := adjectives.cost } (canOmit := true))
      if adjectives.stop > p || named then
        found := found ++ (← withNames #[adjectives.stx, noWords] adjectives (canOmit := !named))
      else
        -- "there is an x in A"
        found := found ++ (← withNames #[adjectives.stx, noWords] adjectives (canOmit := false)).filter fun r =>
          (r.stx[3].getArgs ++ r.stx[4].getArgs ++ r.stx[5].getArgs).size > 0 &&
            (namesOf r.stx).all (looksLikeVariable <| mkIdent ·)
        -- "Let x be in A"
        found := found ++ (← afterNames #[adjectives.stx, noWords] noWords noWords
          { adjectives with cost := adjectives.cost + 3 }).filter (·.stx[4].getNumArgs > 0)
  if !ofSubject && !found.any (·.stx[1].getNumArgs > 0) then
    -- "elephant e": the last word can be a name.
    for r in ← unknownWords p do
      let words := r.stx.getArgs
      let node (noun names : Array Syntax) := mkNode dnpDescribed
        #[noWords, mkNullNode #[mkNode dcUnknown noun], mkNullNode names, noWords, noWords, noWords]
      let name := mkIdent (words.back!.getAtomVal.toName)
      let named := words.size > 1 && looksLikeVariable name
      found := found.push { r with stx := if named then node words.pop #[name] else node words #[] }
  return found
where
  /-- The names, and what the last one is related to: "x, y ∈ A". -/
  withNames (parts : Array Syntax) (start : Reading) (canOmit : Bool) : ReadM (Array Reading) := do
    let mut found := #[]
    for r in ← names start.stop do
      -- "Every prime number" is about no prime that is called "number".
      let start := { start with cost := start.cost + if (listItems r.stx).all looksLikeVariable then 0 else 1 }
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
      let conditions := [["such", "that"], ["with"], ["satisfying"], ["for", "which"], ["where"]]
      let comma? ← sign? after.stop ","
      let start? ← oneOf? (comma?.elim after.stop fun (c : Reading) => c.stop) conditions
      if start?.isNone then
        if let some such ← words? after.stop ["such"] then problem such.stop "write 'such that' here"
        if let some that ← oneOf? after.stop [["that"], ["which"]] then
          for isPlural in [false, true] do
            for v in ← predicate that.stop isPlural do
              found := found.push { v with stx := node (mkNullNode #[that.stx, v.stx]), cost := after.cost + v.cost }
      if let some words := start? then
        let said := joined ((comma?.map fun (c : Reading) => c.stx).toArray ++ #[words.stx])
        for p in ← proposition words.stop do
          found := found.push { p with stx := node (mkNullNode #[said, p.stx]), cost := after.cost + p.cost }
    return found
  adjectivesAfter (p : String.Pos.Raw) (parts : Array Syntax) (cost : Nat) : ReadM (Array Reading) := do
    let mut found := #[]
    for a in ← adjective p do
      if hasSlot a.stx then
        found := found ++ (← adjectivesAfter a.stop (parts.push a.stx) (cost + a.cost))
    return found.push { stx := mkNullNode parts, stop := p, cost }

/-- What is said of a subject. -/
private partial def predicate (p : String.Pos.Raw) (isPlural : Bool) : ReadM (Array Reading) := do
  -- "n therefore divides m"
  if let some adverb ← adverb? p then
    return (← predicate adverb.stop isPlural).map fun r => { r with
      stx := r.stx.setArg 0 (joined #[adverb.stx, r.stx[0]]) }
  -- "If x were in A, then x would be in B" says no more than "If x is in A, then x is in B".
  let is? ← oneOf? p [[if isPlural then "are" else "is"], ["must", "be"], ["were"], ["would", "be"]]
  let isNot? ← oneOf? p [["cannot", "be"], ["would", "not", "be"], [if isPlural then "fail" else "fails", "to", "be"]]
  if let some is := is? <|> isNot? then
    -- "cannot be" and "fails to be" say "not" already. Its atom takes no space in the text.
    let implied? := isNot?.map fun r => { r with stx := mkNullNode #[mkAtom "not"] }
    let not? ← if implied?.isSome then pure implied? else words? is.stop ["not"]
    -- "is therefore odd", "is not even either"
    let not? := (← adverb? (not?.elim is.stop (·.stop))).elim not? fun a =>
      some { a with stx := joined (not?.toArray.map (·.stx) ++ #[a.stx]) }
    let both? ← oneOf? (not?.elim is.stop (·.stop)) (if isPlural then [["both"], ["all"], ["each"]] else [["both"]])
    let verb := joined (#[is.stx] ++ not?.toArray.map (·.stx) ++ both?.toArray.map (·.stx))
    let isNegated := hasWord verb ["not"]
    let start := both?.elim (not?.elim is.stop (·.stop)) (·.stop)
    let mut found := #[]
    if let some article ← oneOf? start [["a"], ["an"], ["any"], ["some"]] then
      for d in ← described article.stop (named := false) do
        -- "a symmetric" with no noun is only the start of "a symmetric and transitive relation".
        let cost := d.cost + if d.stx[1].getNumArgs == 0 then 4 else 0
        found := found.push { d with stx := mkNode dvNoun #[joined #[verb, article.stx], d.stx], cost }
      -- "n is a + b"
      if found.isEmpty then found := (← value start).map fun a => { a with stx := mkNode dvAdjectives #[verb, mkNullNode #[a.stx]] }
    else
      let values ← value start
      -- "n^2 is 0 or 1 modulo 8" is "n^2 is congruent to 0 or 1 modulo 8".
      let remainders := ((← concept .adjective start (unsaid := ["congruent", "to"])).map (·.1)).filter (hasWord ·.stx ["modulo", "mod"])
      let one := ((← adjective start) ++ remainders ++ values).map fun a => { a with stx := mkNullNode #[a.stx] }
      let several ← listOf (if isNegated then adjective else adjectiveInList) ["and", "but", "or"] start
      -- "is not even or odd" is neither, but "is not even and odd" can be one of them.
      let (unclear, several) := several.partition fun a =>
        isNegated && both?.isNone && !a.stx.getArgs.any fun s => s.isOfKind nullKind && hasWord s ["or"]
      unless unclear.isEmpty do problem (unclear.foldl (max · ·.stop) start) isNotAnd
      -- "is 0 or 1"
      let quality (p : String.Pos.Raw) : ReadM (Array Reading) := return (← adjective p) ++ (← value p)
      -- In "divisible by 2 or 3", the 3 is no value of its own.
      let isRight (a : Reading) := (Array.range a.stx.getNumArgs).all fun i =>
        i < 2 || i % 2 == 1 || !isValue a.stx[i] || isValue a.stx[i - 2] || !hasSlot a.stx[i - 2]
      let severalValues := (← listOf quality ["or"] start).filter fun a => a.stx.getArgs.any isValue && isRight a
      let adjectives := one ++ several ++ severalValues
      found := adjectives.map fun a => { a with stx := mkNode dvAdjectives #[verb, a.stx] }
      if both?.isNone && !isNegated then
        for (first, joiner) in [("either", "or"), ("neither", "nor")] do
          if let some first ← words? start [first] then
            found := found ++ ((← listOf quality [joiner] first.stop).filter isRight).map fun a =>
              { a with stx := mkNode dvAdjectives #[joined #[verb, first.stx], a.stx] }
      if isPlural then
        for d in ← described start (named := false) do
          unless d.cost ≥ unknownCost do found := found.push { d with stx := mkNode dvNoun #[verb, d.stx] }
      if found.isEmpty then
        found := (← unknownWords start).map fun u =>
          { u with stx := mkNode dvAdjectives #[verb, mkNullNode #[u.stx]] }
    return ← clear isNegated found
  if let some has ← words? p [if isPlural then "have" else "has"] then
    if let some count ← oneOf? has.stop [["a", "unique"], ["exactly", "one"], ["at", "least", "one"], ["no"], ["an"], ["a"], ["some"]] then
      return (← described count.stop (named := false) (ofSubject := true)).map fun r =>
        { r with stx := mkNode dvHas #[joined #[has.stx, count.stx], r.stx] }
  if let some word ← words? p [if isPlural then "satisfy" else "satisfies"] then
    return (← proposition word.stop).map fun r => { r with stx := mkNode dvSatisfies #[word.stx[0], r.stx] }
  let negated? ← oneOf? p [if isPlural then ["do", "not"] else ["does", "not"], ["would", "not"]]
  let would? ← oneOf? p [["would"], ["must"]]
  let (start, isBase) := (negated? <|> would?).elim (p, isPlural) fun r => (r.stop, true)
  let verbs ← concept .verb start (isBase := some isBase)
  let found := verbs.map fun (v, _) => { v with stx := mkNode dvVerb #[(negated? <|> would?).elim noWords (·.stx), v.stx] }
  if !found.isEmpty || (← wordAt p) != "in" then return ← clear negated?.isSome found
  if (← words? p ["in", "the", "same", "way"]).isSome then return #[]
  -- "x in A" is short for "x is in A".
  return (← adjective p).map fun a => { a with stx := mkNode dvAdjectives #[noWords, mkNullNode #[a.stx]] }

where
  /-- "n is 0" says that `n` is equal to 0. A word that nobody knows is no value, and "A is B" can say more than that they are equal. -/
  value (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let isLetters (s : Syntax) := (s.find? fun part => part.isIdent && !part.getId.isAnonymous && !looksLikeVariable part).isNone
    return ((← formulas p).filter fun f => !f.stx.isIdent && isLetters f.stx && !isClaim f.stx).map fun f =>
      { f with stx := mkNode dcAdjective #[mkAtom "equal", mkAtom "to", mkNode dcSlot #[f.stx]], cost := f.cost + 1 }
  isValue (a : Syntax) : Bool := a.isOfKind dcAdjective && a[0].isToken "equal" && a[0].getPos?.isNone
  /-- A word that says how this follows, and nothing about the subject. -/
  adverb? (p : String.Pos.Raw) : ReadM (Option Reading) :=
    oneOf? p [["therefore"], ["thus"], ["hence"], ["also"], ["clearly"], ["again"], ["indeed"], ["then"], ["always"]]
  isNotAnd := "'not … and …' can be read in two ways. Say 'not … both … and …', or say 'not' again"
  /-- "x is not in A and B" can mean that `x` is in one of them. -/
  clear (isNegated : Bool) (found : Array Reading) : ReadM (Array Reading) := do
    if !isNegated then return found
    let (unclear, found) := found.partition (hasBareAnd ·.stx)
    unless unclear.isEmpty do problem (unclear.foldl (max · ·.stop) p) isNotAnd
    return found

/-- "the sum of two odd integers", "the square of an even integer": an operation on objects without names, with the
phrases for these objects. What is said of it is about all of them. -/
private partial def ofUnnamed (p : String.Pos.Raw) : ReadM (Array (Reading × Array Syntax)) :=
  go WordClass.operation.key #[] p 0 #[]
where
  go (key : String) (parts : Array Syntax) (p : String.Pos.Raw) (cost : Nat) (objects : Array Syntax) :
      ReadM (Array (Reading × Array Syntax)) := do
    let nodes := (← read).concepts.nodes
    let mut found := #[]
    if !objects.isEmpty && (nodes[key]?).any (!·.done.isEmpty) then
      found := found.push ({ stx := mkNode dcOperation parts, stop := p, cost }, objects)
    let word ← wordAt p
    if !word.isEmpty && nodes.contains (nextWord key word) then
      let atom ← atomTo p (p + word)
      found := found ++ (← go (nextWord key word) (parts.push atom.stx) atom.stop cost objects)
    let inSlot := nextSlot key
    unless nodes.contains inSlot do return found
    let slot (x : Syntax) := mkNode dcSlot #[x]
    let free := [unnamed, otherUnnamed].find? fun x => !objects.any fun d => (d.find? (·.getId == x)).isSome
    let some x := free | return found
    if let some two ← words? p ["two"] then
      let second := nextSlot (nextWord inSlot "and")
      if objects.isEmpty && nodes.contains second then
        for d in ← described two.stop (named := false) do
          unless isKind d do continue
          let (a, b) := (mkIdentFrom two.stx unnamed, mkIdentFrom two.stx otherUnnamed)
          let and_ := mkAtomFrom two.stx "and"
          let both := d.stx.setArg 2 (mkNullNode #[a, mkNullNode #[and_], b])
          found := found ++ (← go second (parts ++ #[(slot a).raw, and_, (slot b).raw]) d.stop (cost + d.cost) #[both])
    if let some article ← oneOf? p [["a"], ["an"], ["any"], ["every"], ["each"]] then
      for d in ← described article.stop (named := false) do
        let object? := match namesOf d.stx with
          | #[] => if isKind d then some (mkIdentFrom article.stx x, d.stx.setArg 2 (mkNullNode #[mkIdentFrom article.stx x])) else none
          | #[name] => some (mkIdentFrom article.stx name, d.stx)
          | _ => none
        let some (object, d') := object? | continue
        if d.cost ≥ unknownCost then continue
        found := found ++ (← go inSlot (parts.push (slot object)) d.stop (cost + d.cost) (objects.push d'))
    unless objects.isEmpty do
      for f in ← formulas p do
        found := found ++ (← go inSlot (parts.push (slot f.stx)) f.stop (cost + f.cost) objects)
    return found
  isKind (d : Reading) : Bool :=
    (namesOf d.stx).isEmpty && d.cost < unknownCost && d.stx[1].getNumArgs > 0 && d.stx[3].getNumArgs == 0

/-- "even integers" and "squares", and not "integer" -/
private partial def saysMany (described : Syntax) : Bool :=
  described[1][0].getArgs.back?.any fun word => word.getAtomVal.endsWith "s"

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
      -- "the integer n", "the sets A and B"
      for (noun, _) in ← concept .noun the.stop do
        for xs in ← names noun.stop do
          let isPlural := xs.stx.getNumArgs > 1
          let subjects := xs.stx.getArgs.mapIdx fun i x =>
            if i % 2 == 0 then (mkNode dsThe #[the.stx[0], noun.stx, x]).raw else x
          for v in ← predicate xs.stop isPlural do
            found := found.push { v with
              stx := mkNode dpSays #[mkNullNode subjects, v.stx], cost := noun.cost + v.cost }
    found := found ++ (← previous? p).toArray
    -- "The squares modulo 3 are 0 and 1" says that each is congruent to one of them.
    if let some the ← words? p ["the"] then
      for noun in ← plainObjects the.stop do
        unless noun.cost < unknownCost && saysMany noun.stx do continue
        let some modulo ← oneOf? noun.stop [["modulo"], ["mod"]] | continue
        for m in ← formulas modulo.stop do
          let some are ← oneOf? m.stop [["are", "only"], ["are"], ["can", "only", "be"]] | continue
          for values in ← listOf formulas ["and", "or"] are.stop do
            let at_ (word : String) : Syntax := mkAtomFrom are.stx[0] word
            let items := values.stx.getArgs.mapIdx fun i s => if i % 2 == 0 then s else if hasWord s ["and"] then mkNullNode #[at_ "or"] else s
            let said := mkNode dcAdjective #[at_ "congruent", at_ "to", mkNode dcSlot items, modulo.stx[0], mkNode dcSlot #[m.stx]]
            -- The sentence begins where its first word is. A step without its beginning would have no place on the page.
            let each := mkNode dpSaysOf #[mkNullNode #[the.stx[0], at_ "all"], noun.stx, mkNode dvAdjectives #[mkNullNode #[at_ "are"], mkNullNode #[said]]]
            -- "The squares modulo 3 are 0, 1, and 2" is false. "Can only be" would be true, and so would "0, 1, or 2".
            let isExact := !hasWord are.stx ["can"] && !hasWord values.stx ["or"]
            found := found.push { values with
              stx := if isExact then mkNode dpTerm #[mkNode `Distill.English.exactListTerm #[the.stx[0], each], noWords] else each
              cost := noun.cost + values.cost }
    -- "The sum of two odd integers is even"
    if let some the ← words? p ["the"] then
      for (operation, objects) in ← ofUnnamed the.stop do
        let subject := mkNode `Distill.English.conceptTerm #[mkNullNode #[the.stx[0], mkAtom "unnamed"], operation.stx, noWords]
        let objects := objects.foldl (init := #[]) fun out d => if out.isEmpty then #[d] else out ++ #[noWords, d]
        for v in ← predicate operation.stop (isPlural := false) do
          found := found.push { v with cost := operation.cost + v.cost
                                       stx := mkNode dpForEvery #[the.stx, mkNullNode objects, mkNode dpSays #[mkNullNode #[subject], v.stx]] }
    -- "The statement says that 3 ∣ 0"
    if let some says ← oneOf? p (["statement", "claim", "result", "formula"].flatMap fun it =>
        [["says", "that"], ["says"], ["becomes"], ["reads"], ["is", "that"]].map (["the", it] ++ ·)) then
      for r in ← proposition says.stop do
        found := found.push { r with stx := mkNode dpSame #[says.stx, r.stx, noWords] }
    -- "the statement is true" is what is to be shown.
    if let some it ← oneOf? p (["statement", "claim", "result", "formula"].map (["the", ·])) then
      if let some holds ← oneOf? it.stop [["holds"], ["is", "true"], ["is", "clear"], ["is", "trivial"], ["is", "immediate"]] then
        found := found.push { holds with stx := mkNode dpTerm #[mkNode `Distill.English.goalWordTerm #[mkIdentFrom (canonical := true) it.stx theGoal], noWords] }
  | "either" | "both" =>
    if first.decapitalize == "both" then
      if let some both ← oneOf? p [["both", "of", "them"], ["both", "numbers"], ["both", "sets"], ["both"]] then
        found := found ++ (← ofBoth both)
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
  | "at" | "exactly" =>
    -- "At least one of P and Q holds", "Exactly one of m and n is even"
    if let some first ← oneOf? p [["at", "least", "one", "of"], ["exactly", "one", "of"], ["at", "most", "one", "of"]] then
      for fs in ← listOf formulas ["and"] first.stop do
        let holds : Array (Reading × (Syntax → Syntax) × Syntax) := (← oneOf? fs.stop [["holds"], ["is", "true"]]).toArray.map fun holds =>
          (holds, fun f => (mkNode dpTerm #[f, noWords]).raw, holds.stx)
        let says : Array (Reading × (Syntax → Syntax) × Syntax) := (← predicate fs.stop (isPlural := false)).map fun v =>
          (v, fun f => (mkNode dpSays #[mkNullNode #[f], v.stx]).raw, noWords)
        -- "is true" is not a word for an object.
        for (last, claim, after) in if holds.isEmpty then says else holds do
          let parts := fs.stx.getArgs.mapIdx fun i s => if i % 2 == 0 then claim s else s
          let claims := howMany parts (hasWord first.stx ["least", "exactly"]) (hasWord first.stx ["most", "exactly"])
          found := found.push { last with stx := mkNode dpSame #[first.stx, claims, after], cost := fs.cost + last.cost }
  | "they" => if let some they ← words? p ["they"] then found := found ++ (← ofBoth they)
  | "not" =>
    -- "Not every integer is even"
    if let some not_ ← words? p ["not"] then
      if ["every", "all", "each"].contains (← wordAt not_.stop) then
        for r in ← simple not_.stop do
          if r.stx.isOfKind dpSaysOf then found := found.push { r with stx := mkNode dpNot #[not_.stx, r.stx] }
      -- "Not both m and n are even"
      if (← wordAt not_.stop) == "both" then
        for r in ← simple not_.stop do
          found := found.push { r with stx := mkNode dpNot #[not_.stx, r.stx] }
  | "it" =>
    if let some it ← words? p ["it"] then
      for v in ← predicate it.stop (isPlural := false) do
        if v.cost < unknownCost then
          found := found.push { v with stx := mkNode dpSays #[mkNullNode #[mkIdentFrom (canonical := true) it.stx[0] theIt], v.stx] }
  | "any" => problem p "'any' can mean 'every' or 'some'. Say which one"
  | "every" | "each" | "no" | "some" | "all" =>
    if let some quantifier ← oneOf? p [["every"], ["each"], ["no"], ["some"], ["all"]] then
      for d in ← described quantifier.stop (named := false) do
        for isPlural in [true, false] do
          for v in ← predicate d.stop isPlural do
            found := found.push { v with
              stx := mkNode dpSaysOf #[quantifier.stx, d.stx, v.stx], cost := d.cost + v.cost }
  | word =>
    -- "Squares are 0 or 1 modulo 3" is about all of them.
    if word.length > 2 then
      for d in ← plainObjects p do
        unless d.cost < unknownCost && saysMany d.stx do continue
        for v in ← predicate d.stop (isPlural := true) do
          found := found.push { v with
            stx := mkNode dpSaysOf #[mkNullNode #[mkAtom "all"], d.stx, v.stx], cost := d.cost + v.cost + 1 }
  if let some opening ← sign? p "(" then
    if let some close := closingOf (← read) p then
      let inner ← withReader ({ · with limit := close }) (proposition opening.stop)
      for r in inner do
        if r.stop == close && !r.stx.isOfKind dpTerm then
          if let some closing ← sign? close ")" then
            found := found.push { r with
              stx := mkNode dpSame #[opening.stx, r.stx, closing.stx], stop := closing.stop }
  found := found ++ (← ofSides p)
  found := found ++ (← ofSolution p)
  found := found ++ (← typed p)
  -- "The sum of m and n is 5"
  for object in ← theOperation p do
    if let some equation := relationOutOfSlot? object.stx then
      found := found.push { object with stx := mkNode dpTerm #[equation, noWords], cost := object.cost + 1 }
    let some is ← words? object.stop ["is"] | continue
    let not? ← words? is.stop ["not"]
    for f in ← formulas (not?.elim is.stop (·.stop)) do
      let same (value : Syntax) := mkNode dpTerm #[mkNode ``«term_=_» #[object.stx, is.stx[0], value], noWords]
      -- "Their sum is 2 * j + 2 * k = 2 * (j + k)"
      let equation : Syntax := if f.stx.isOfKind ``«term_=_» then mkNode dpAnd #[same f.stx[0], noWords, mkNode dpTerm #[f.stx, noWords]]
        else same f.stx
      found := found.push { f with
        stx := match not? with | some not_ => mkNode dpNot #[not_.stx, equation] | none => equation
        cost := object.cost + f.cost + 1 }
  let not? ← words? p ["not"]
  let start := not?.elim p (·.stop)
  for f in (← theOperation start) ++ (← formulas start) do
    let holds? ← oneOf? f.stop [["holds"], ["is", "true"], ["is", "also", "true"], ["were", "true"], ["would", "be", "true"],
      ["would", "hold"], ["must", "be", "true"], ["must", "hold"]]
    if let some not_ := not? then
      unless f.stx.isOfKind `num do
        let hold? ← oneOf? f.stop [["holds"], ["is", "true"]]
        found := found.push { f with
          stx := mkNode dpNot #[not_.stx, mkNode dpTerm #[f.stx, hold?.elim noWords (·.stx)]]
          stop := hold?.elim f.stop (·.stop) }
      continue
    if let some fails ← oneOf? f.stop [["does", "not", "hold"], ["is", "not", "true"], ["is", "false"], ["fails"],
        ["is", "also", "false"], ["were", "false"], ["would", "be", "false"], ["must", "be", "false"], ["cannot", "be", "true"],
        ["cannot", "hold"]] then
      found := found.push { fails with
        stx := mkNode dpNot #[fails.stx, mkNode dpTerm #[f.stx, noWords]], cost := f.cost }
    if not?.isNone then found := found ++ (← relationChain f).toArray
    -- A number is not a proposition, so "6 is divisible by 2 and 3" has one reading.
    unless f.stx.isOfKind `num do
      found := found.push { f with stx := mkNode dpTerm #[f.stx, holds?.elim noWords (·.stx)], stop := holds?.elim f.stop (·.stop) }
    for v in ← predicate f.stop (isPlural := false) do
      -- "n * n = 2 * k is even" is an equation, and says that this number is even.
      let equation? := if f.stx.isOfKind ``«term_=_» then some f.stx[0] else none
      let said := mkNode dpSays #[mkNullNode #[equation?.getD f.stx], v.stx]
      found := found.push { v with cost := f.cost + v.cost
                                   stx := if equation?.isSome then mkNode dpAnd #[mkNode dpTerm #[f.stx, noWords], noWords, said] else said }
  if found.isEmpty || !(← read).concepts.nodes.isEmpty then
    for fs in ← listOf formulas ["or"] p do
      -- "P or Q is true"
      if let some holds ← oneOf? fs.stop [["is", "true"], ["holds"], ["must", "hold"], ["must", "be", "true"]] then
        let parts : Array Syntax := fs.stx.getArgs.mapIdx fun i s => if i % 2 == 0 then (mkNode dpTerm #[s, noWords]).raw else s
        found := found.push { holds with stx := mkNode dpSame #[noWords, mkNode dpOr parts, holds.stx], cost := fs.cost }
      for isPlural in [false, true] do
        for v in ← predicate fs.stop isPlural do
          found := found.push { v with stx := mkNode dpSays #[fs.stx, v.stx], cost := fs.cost + v.cost }
    for fs in ← listOf formulas ["and"] p do
      let asProps (k : SyntaxNodeKind) :=
        mkNode k (fs.stx.getArgs.mapIdx fun i s => if i % 2 == 0 then mkNode dpTerm #[s, noWords] else s)
      if let some not_ ← oneOf? fs.stop [["cannot", "both", "hold"], ["do", "not", "both", "hold"], ["are", "not", "both", "true"]] then
        found := found.push { not_ with stx := mkNode dpNot #[not_.stx, asProps dpAnd], cost := fs.cost }
      if let some fail ← oneOf? fs.stop [["do", "not", "hold"], ["are", "not", "true"], ["are", "false"], ["fail"],
          ["are", "both", "false"], ["both", "fail"], ["must", "both", "be", "false"]] then
        let failing : Array Syntax := fs.stx.getArgs.mapIdx fun i s =>
          if i % 2 == 0 then (mkNode dpNot #[noWords, mkNode dpTerm #[s, noWords]]).raw else s
        found := found.push { fail with stx := mkNode dpSame #[noWords, mkNode dpAnd failing, fail.stx], cost := fs.cost }
      if let some hold ← oneOf? fs.stop [["both", "hold"], ["both", "are", "true"], ["are", "both", "true"], ["hold"], ["are", "true"],
          ["were", "both", "true"], ["were", "true"], ["both", "held"]] then
        found := found.push { hold with
          stx := mkNode dpSame #[noWords, asProps dpAnd, hold.stx], cost := fs.cost }
      for v in ← predicate fs.stop (isPlural := true) do
        found := found.push { v with stx := mkNode dpSays #[fs.stx, v.stx], cost := fs.cost + v.cost }
  found := found ++ (← objectsOfKind p)
  let result := trim found
  modify fun m => { m with simple := m.simple.insert key result }
  return result
where
  /-- "Both are even" and "they are disjoint" are about the two objects of the sentence before. -/
  ofBoth (words : Reading) : ReadM (Array Reading) := do
    let object (x : Name) := mkIdentFrom words.stx[0] x
    let both := mkNullNode #[object theirFirst, mkNullNode #[mkAtomFrom words.stx[0] "and"], object theirSecond]
    return ((← predicate words.stop (isPlural := true)).filter (·.cost < unknownCost)).map fun v =>
      { v with stx := mkNode dpSays #[both, v.stx] }
  /-- "x, y ∈ ℤ", and "x, y ∈ ℤ are odd" -/
  objectsOfKind (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let mut found := #[]
    for xs in ← names p do
      let some last := xs.stx.getArgs.back?.bind (·.getPos?) | continue
      let isPlural := xs.stx.getNumArgs > 1
      for f in ← formulas last do
        unless isMembership f.stx do continue
        let node (condition : Syntax) := mkNode dpObjects #[mkNode dnpDescribed
          #[noWords, noWords, mkNullNode xs.stx.getArgs.pop, mkNullNode #[f.stx], noWords, condition]]
        let goesOn := (← sign? f.stop ",").isSome || ["and", "we"].contains (← wordAt f.stop)
        if isPlural && (goesOn || !(← read).areFacts) then
          found := found.push { f with stx := node noWords, cost := f.cost + 1 }
        for v in ← predicate f.stop isPlural do
          unless v.stx[0].getNumArgs == 0 do
            found := found.push { v with stx := node (mkNullNode #[noWords, v.stx]), cost := f.cost + v.cost + 1 }
    return found
  /-- "Both sides are 0", "the left side equals 2 * k", "the two sides are equal": what is said of the
  equation that is to be shown, or else of the last one. -/
  ofSides (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let equation (words left right : Syntax) : Syntax :=
      mkNode dpTerm #[mkNode ``«term_=_» #[left, mkAtomFrom words "=", right], noWords]
    -- The words are at the start of a sentence, so they say where it is.
    let word (words : Syntax) (x : Name) : Syntax := mkNode `Distill.English.goalWordTerm #[mkIdentFrom (canonical := true) words x]
    if let some both ← oneOf? p [["both", "sides"], ["the", "two", "sides"], ["the", "two", "sets"]] then
      let (left, right) := (word both.stx leftSide, word both.stx rightSide)
      let mut found := #[]
      if let some equal ← oneOf? both.stop [["are", "equal"], ["agree"], ["are", "the", "same"]] then
        found := found.push { equal with stx := equation both.stx left right }
      if let some are ← oneOf? both.stop [["are", "equal", "to"], ["equal"], ["are"]] then
        for f in ← formulas are.stop do
          let parts := #[equation both.stx left f.stx, are.stx, equation both.stx right f.stx]
          found := found.push { f with stx := mkNode dpAnd parts, cost := f.cost }
      return found
    let mut found := #[]
    for (words, which) in [(["the", "first"], theFirst), (["the", "former"], theFirst), (["the", "second"], theSecond),
        (["the", "latter"], theSecond)] do
      let some its ← words? p words | continue
      let its := (← words? its.stop ["case"]).getD its
      if let some false_ ← oneOf? its.stop [["is", "false"], ["is", "impossible"], ["cannot", "hold"], ["is", "not", "possible"],
          ["does", "not", "hold"], ["cannot", "be", "true"]] then
        found := found.push { false_ with stx := mkNode dpNot #[false_.stx, mkNode dpTerm #[word its.stx which, noWords]] }
    for (which, side) in [("left", leftSide), ("right", rightSide)] do
      let some its ← oneOf? p [["the", which, "side"], ["the", s!"{which}-hand", "side"]] | continue
      -- "The right-hand side is divisible by 8"
      for v in ← predicate its.stop (isPlural := false) do
        if v.cost < unknownCost then found := found.push { v with stx := mkNode dpSays #[mkNullNode #[word its.stx side], v.stx], cost := v.cost + 1 }
      let some is ← oneOf? its.stop [["is", "equal", "to"], ["equals"], ["is"]] | continue
      for f in ← formulas is.stop do found := found.push { f with stx := equation its.stx (word its.stx side) f.stx }
    return found
  /-- "(x, y, z) is a solution in positive integers with x + y + z < a + b + c", "n - 1 is a smaller counterexample". See `Solutions.lean`. If the author has a
  meaning for these words, that is the one. -/
  ofSolution (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let nodes := (← read).concepts.nodes
    let mut found := #[]
    let numbers : Array Reading ← do
      let some opening ← sign? p "(" | formulas p
      let mut items := #[]
      let mut start := opening.stop
      repeat
        -- A formula ends before a comma, and Lean would read all of them as one object.
        let some item := (← formulas start).foldl (init := none) fun (best? : Option Reading) r => if best?.any (·.stop ≤ r.stop) then best? else some r | break
        items := items.push item.stx
        start := item.stop
        let some comma ← sign? start "," | break
        start := comma.stop
      match ← sign? start ")" with
      | some closing => if items.size > 1 then pure #[{ closing with stx := mkNullNode items }] else formulas p
      | none => formulas p
    for xs in numbers do
      let values := if xs.stx.isOfKind nullKind then xs.stx else mkNullNode #[xs.stx]
      let some is ← oneOf? xs.stop [["is"], ["would", "be"], ["are"]] | continue
      let adverb? ← oneOf? is.stop [["also"], ["again"], ["then"], ["still"], ["itself"]]
      let some article ← oneOf? (adverb?.elim is.stop (·.stop)) [["a"], ["an"], ["another"]] | continue
      let smaller? ← oneOf? article.stop [["strictly", "smaller"], ["even", "smaller"], ["smaller"]]
      let such? ← words? (smaller?.elim article.stop (·.stop)) ["such"]
      let nouns := [["solution"], ["counterexample"]] ++ if such?.isSome then [["triple"], ["pair"], ["quadruple"]] else []
      let some noun ← oneOf? ((such? <|> smaller?).elim article.stop (·.stop)) nouns | continue
      if nodes.contains (nextWord WordClass.noun.key noun.stx[0].getAtomVal) then continue
      let (numbers, stop) ← inNumbers noun.stop
      let solution := mkNode dpTerm #[mkNode `Distill.English.solutionTerm #[values, noun.stx[0], numbers], noWords]
      let claim := match smaller? with
        | some smaller => mkNode dpAnd #[solution, noWords, mkNode dpTerm #[mkNode `Distill.English.smallerTerm #[smaller.stx, values], noWords]]
        | none => solution
      found := found.push { stx := claim, stop, cost := xs.cost }
      let some with_ ← words? stop ["with"] | continue
      if let some sum ← oneOf? with_.stop [["a", "smaller", "sum"], ["a", "strictly", "smaller", "sum"], ["smaller", "sum"]] then
        found := found.push { sum with cost := xs.cost, stx := mkList dpAnd #[claim, with_.stx, mkNode dpTerm #[mkNode `Distill.English.smallerTerm #[sum.stx, values], noWords]] }
      for q in ← simple with_.stop do
        found := found.push { q with cost := xs.cost + q.cost, stx := mkList dpAnd #[claim, with_.stx, q.stx] }
    return found
  /-- "f : A → B is injective", and "f : A → B and g : B → C are injective" -/
  typed (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let mut found := #[]
    let mut lists := (← typedNames p).map fun (d, isPlural) => (#[d], #[], isPlural)
    -- As many as there are, and not more than a sentence can have
    for _ in [0:6] do
      if lists.isEmpty then break
      let mut longer := #[]
      for (objects, separators, isPlural) in lists do
        let some last := objects.back? | continue
        for v in ← predicate last.stop isPlural do
          -- What is said is said of each, and something that is about two of them is refused.
          let parts := objects.mapIdx fun i d =>
            let object := (mkNode dpObjects #[d.stx.setArg 5 (mkNullNode #[noWords, v.stx])]).raw
            if i == 0 then #[object] else #[separators[i - 1]!, object]
          found := found.push { v with stx := mkList dpAnd parts.flatten, cost := (objects.map (·.cost)).sum + v.cost }
        let comma? ← sign? last.stop ","
        let and? ← words? (comma?.elim last.stop (·.stop)) ["and"]
        if comma?.isNone && and?.isNone then continue
        let separator := joined (comma?.toArray.map (·.stx) ++ and?.toArray.map (·.stx))
        for (d, _) in ← typedNames ((and? <|> comma?).elim last.stop (·.stop)) do
          longer := longer.push (objects.push d, separators.push separator, true)
      lists := longer
    return found
  /-- "f, g : A → B", as a noun phrase, and whether these are several -/
  typedNames (p : String.Pos.Raw) : ReadM (Array (Reading × Bool)) := do
    let mut found := #[]
    for xs in ← names p do
      unless (listItems xs.stx).all looksLikeVariable do continue
      let some colon ← sign? xs.stop ":" | continue
      for type in ← formulas colon.stop do
        -- "Note n: x is even" says nothing about the kind of `n`.
        unless type.stx.isOfKind ``Lean.Parser.Term.arrow do continue
        let relation := mkNullNode #[colon.stx, type.stx]
        found := found.push ({ type with stx := mkNode dnpDescribed #[noWords, noWords, xs.stx, relation, noWords, noWords] }, decide (xs.stx.getNumArgs > 1))
    return found
  isMembership (stx : Syntax) : Bool :=
    isRelation stx && (stx.find? fun s => s matches .atom _ "∈").isSome
  previous? (p : String.Pos.Raw) : ReadM (Option Reading) := do
    let counts := [["two"], ["three"], ["four"], ["five"]]
    let some start ← oneOf? p [["the", "previous"], ["the", "last"], ["the", "above"]] | return none
    let count? ← oneOf? start.stop counts
    let start := count?.elim start fun c => { c with stx := joined #[start.stx, c.stx] }
    let kinds := ["relation", "fact", "statement", "claim", "equation", "inequality", "condition"]
    let some noun ← oneOf? start.stop (kinds.map fun k => [if count?.isSome then pluralize k else k]) | return none
    let end? ← oneOf? noun.stop [["are", "true"], ["is", "true"], ["hold"], ["holds"]]
    return some { end?.getD noun with
      stx := mkNode dpPrevious #[start.stx, noun.stx, end?.elim noWords (·.stx)] }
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

/-- "a < b < c", which is `a < b` and `b < c`. Lean reads only `a < b`. -/
private partial def relationChain (first : Reading) : ReadM (Option Reading) := do
  let stop := (← read).limit
  let rec go (parts : Array Syntax) (last : Reading) : ReadM (Option Reading) := do
    let done := if parts.size == 1 then none else some { last with stx := mkNode dpAnd parts }
    -- In "2 | n ∧ n > 0", the `∧` does not relate `n` to anything.
    let relates (kind : SyntaxNodeKind) := ![`«term_∧_», `«term_∨_», `«term_↔_», `Lean.Parser.Term.arrow].contains kind
    let .node _ kind #[_, .atom .., right] := last.stx | return done
    unless relates kind do return done
    let some start := right.getPos? | return done
    if last.stop ≥ stop || !(← wordAt last.stop).isEmpty then return done
    let some (formulaEnd, _) := (← formulaEnds start).find? (·.2) | return done
    let some next ← parseLean (categoryParser `term 0).fn start formulaEnd (mustReach := false) | return done
    let .node _ kind #[left, .atom .., _] := next.stx | return done
    unless relates kind do return done
    unless next.stop > last.stop && left.structEq right do return done
    go (parts ++ #[noWords, mkNode dpTerm #[next.stx, noWords]]) next
  go #[mkNode dpTerm #[first.stx, noWords]] first

/-- "P and Q and R", or "P or Q or R". -/
private partial def chain (p : String.Pos.Raw) : ReadM (Array Reading) := do
  go none ((← simple p).map fun r => (#[r.stx], r)) #[]
where
  isBare (stx : Syntax) : Bool := stx.isOfKind dpTerm && stx[1].getNumArgs == 0
  /-- "Q is false", and not "not Q" -/
  saidAfter (stx : Syntax) : Bool := (stx[1].getPos?.map (·.byteIdx)).getD 0 < (stx[0].getPos?.map (·.byteIdx)).getD 0
  /-- Add one more item to each list. All readings of a long list are kept side by side, so that it does
  not take longer than its items. -/
  go (kind? : Option SyntaxNodeKind) (lists : Array (Array Syntax × Reading)) (done : Array Reading) :
      ReadM (Array Reading) := do
    if lists.isEmpty then return done
    let mut done := done
    let mut ands := #[]
    let mut ors := #[]
    for (parts, last) in lists do
      let here := { last with stx := mkList (kind?.getD dpAnd) parts }
      let word? ← oneOf? last.stop [["and", "that"], ["and"], ["but"], ["or"]]
      let next ← match word? with
        | some word => if stepWords.contains (← wordAt word.stop) then pure #[] else openEnded word.stop
        | none => pure #[]
      let some word := word? | done := done.push here; continue
      if next.isEmpty then done := done.push here; continue
      let kind := if word.stx[0].getAtomVal == "or" then dpOr else dpAnd
      if kind?.any (· != kind) then
        problem word.stop
          "'and' and 'or' together can be read in two ways. Add a comma or parentheses, as in 'P and Q, or R'"
        continue
      if parts.size == 1 && last.stx.isOfKind dpNot && hasWord last.stx[0] ["not"] && isBare last.stx[1] &&
          last.stx[0].getNumArgs == 1 then
        problem word.stop "'not P and Q' can be read in two ways. Say 'it is not the case that …', or put 'not' last"
        continue
      for n in next do
        if isBare last.stx && n.stx.isOfKind dpNot && isBare n.stx[1] && saidAfter n.stx then
          problem n.stop "it is not clear whether all of this is false, or only the last part"
          continue
        -- "x is in A and B" is about two sets, unless `B` is a statement.
        let doubt := if isBare n.stx && n.stx[0].isIdent && !last.stx.isOfKind dpTerm then 1 else 0
        let list := (parts ++ #[word.stx, n.stx],
          { n with cost := last.cost + n.cost + doubt, doubt := last.doubt + n.doubt + doubt })
        if kind == dpAnd then ands := ands.push list else ors := ors.push list
    done ← go (some dpAnd) (trimBy (·.2) ands) done
    go (some dpOr) (trimBy (·.2) ors) done

/-- The next part of a list, which can also be a proposition that goes on to the end. -/
private partial def openEnded (p : String.Pos.Raw) : ReadM (Array Reading) :=
  return (← simple p) ++ (← prefixed p)

/-- Chains with a comma before "and" or "or". -/
private partial def list (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let key := (p.byteIdx, (← read).limit.byteIdx)
  if let some known := (← get).lists[key]? then return known
  let chains ← chain p
  -- "P, Q and R", without a comma before "and", is a list if this is all that is said. "Since P, Q and R" says that `Q` and `R` follow from `P`.
  let isAll := (← read).start? == some p && !(← read).areFacts
  let longer ← go isAll none (chains.map fun r => (#[r.stx], r)) #[]
  let result := trim (longer ++ chains)
  let result := result ++ (← butNotBoth result)
  modify fun m => { m with lists := m.lists.insert key result }
  return result
where
  go (isAll : Bool) (kind? : Option SyntaxNodeKind) (lists : Array (Array Syntax × Reading)) (done : Array Reading) :
      ReadM (Array Reading) := do
    if lists.isEmpty then return done
    let mut done := done
    let mut commas := #[]
    let mut ands := #[]
    let mut ors := #[]
    for (parts, last) in lists do
      let some comma ← sign? last.stop "," | continue
      let word? ← oneOf? comma.stop [["and", "that"], ["and"], ["but"], ["or"]]
      if let some word := word? then
        if stepWords.contains (← wordAt word.stop) then continue
        let kind := if word.stx[0].getAtomVal == "or" then dpOr else dpAnd
        if kind?.any (· != kind) then
          problem word.stop
            "'and' and 'or' together can be read in two ways. Use parentheses to say which is meant"
          continue
        for n in (← chain word.stop) ++ (← prefixed word.stop) do
          let parts := parts ++ #[joined #[comma.stx, word.stx], n.stx]
          let r := { n with cost := last.cost + n.cost, doubt := last.doubt + n.doubt }
          done := done.push { r with stx := mkList kind parts }
          if kind == dpAnd then ands := ands.push (parts, r) else ors := ors.push (parts, r)
      else if kind?.isNone then
        for n in ← chain comma.stop do
          commas := commas.push (parts ++ #[mkNullNode #[comma.stx], n.stx], { n with cost := last.cost + n.cost })
          if isAll then for kind in [dpAnd, dpOr] do
            if n.stx.isOfKind kind && n.stx.getNumArgs > 2 then
              done := done.push { n with
                stx := mkList kind (parts ++ #[mkNullNode #[comma.stx]] ++ n.stx.getArgs), cost := last.cost + n.cost + 1 }
    done ← go isAll none (trimBy (·.2) commas) done
    done ← go isAll (some dpAnd) (trimBy (·.2) ands) done
    go isAll (some dpOr) (trimBy (·.2) ors) done

/-- Propositions that start with a word and go on for as long as possible. -/
private partial def prefixed (p : String.Pos.Raw) : ReadM (Array Reading) := do
  match (← wordAt p).decapitalize with
  | "if" | "whenever" | "when" => do
    let some if_ ← oneOf? p [["if"], ["whenever"], ["when"]] | return #[]
    let unmarked ← looseList if_.stop
    flat <$> (unmarked.map (·, true) ++ (← proposition if_.stop).map (·, false)).mapM fun (a, needsThen) => do
      let comma? ← sign? a.stop ","
      let start := comma?.elim a.stop (·.stop)
      let then? ← words? start ["then"]
      -- "If a were not divisible by 3 we would have c^2 = 2"
      let we? ← oneOf? start [["we", "would", "have"], ["we", "would", "get"], ["we", "have"], ["we", "get"]]
      if then?.isNone && (needsThen || (comma?.isNone && we?.isNone)) then return #[]
      -- "If P, then: Q"
      let then? ← then?.mapM fun t => do
        let some colon ← pause? t.stop | return t
        return if (← sign? t.stop ":").isSome then { colon with stx := joined #[t.stx, colon.stx] } else t
      let have? ← oneOf? (then?.elim start (·.stop))
        [["we", "have", "that"], ["we", "have"], ["we", "get", "that"], ["we", "get"], ["it", "follows", "that"], ["we", "would", "have", "that"],
          ["we", "would", "have"], ["we", "would", "get", "that"], ["we", "would", "get"]]
      let separator := joined (comma?.toArray.map (·.stx) ++ then?.toArray.map (·.stx) ++ have?.toArray.map (·.stx))
      -- "If n is even, so is n^2" and "if m and n are even, then so is m + n" say the same of something else.
      if let some so ← oneOf? (then?.elim start (·.stop)) [["so", "is"], ["so", "are"]] then
        let isSaidOnce := a.stx.isOfKind dpSays && [dvAdjectives, dvNoun].any a.stx[1].isOfKind && !hasWord a.stx[1][0] ["not"]
        if !isSaidOnce || (comma?.isNone && then?.isNone) then return #[]
        let one := (← formulas so.stop).map fun f => { f with stx := mkNullNode #[f.stx] }
        return (one ++ (← listOf formulas ["and"] so.stop)).map fun b => { b with
          stx := mkNode dpIf #[if_.stx[0], a.stx, joined #[separator, so.stx], a.stx.setArg 0 b.stx], cost := a.cost + b.cost }
      -- "If P, this contradicts Q": what contradicts it is `P`, and the rest is a remark on that.
      if let some _ ← oneOf? (then?.elim start (·.stop)) [["this", "contradicts"], ["this", "is", "a", "contradiction"],
          ["this", "is", "impossible"], ["this", "is", "absurd"], ["this", "is", "not", "possible"],
          ["we", "would", "have", "a", "contradiction"], ["we", "would", "get", "a", "contradiction"],
          ["we", "have", "a", "contradiction"], ["we", "get", "a", "contradiction"]] then
        if comma?.isNone then return #[]
        return #[{ a with stx := mkNode dpIf #[if_.stx[0], a.stx, mkNullNode, a.stx] }]
      return (← proposition ((have? <|> then?).elim start (·.stop))).map fun b => { b with
        stx := withScope #[] [dpIf] b.stx fun b => mkNode dpIf #[if_.stx[0], a.stx, separator, b]
        cost := a.cost + b.cost }
  | "for" | "given" => do
    let some for_ ← oneOf? p [["for"], ["given"]] | return #[]
    -- "For n = 0, P" is "If n = 0, then P".
    let forValue ← flat <$> (← formulas for_.stop).mapM fun f => do
      let .node _ ``«term_=_» #[.ident .., _, _] := f.stx | return #[]
      let some comma ← sign? f.stop "," | return #[]
      let have? ← oneOf? comma.stop [["we", "have", "that"], ["we", "have"], ["we", "get", "that"], ["we", "get"]]
      return (← proposition (have?.elim comma.stop (·.stop))).map fun b => { b with
        stx := mkNode dpIf #[for_.stx[0], mkNode dpTerm #[f.stx, noWords],
          joined (#[comma.stx] ++ have?.toArray.map (·.stx)), b.stx], cost := f.cost + b.cost }
    if !forValue.isEmpty then return forValue
    if let some some_ ← words? for_.stop ["some"] then
      return ← flat <$> (← described some_.stop (named := true)).mapM fun d => do
        let some comma ← sign? d.stop "," | return #[]
        return (← proposition comma.stop).map fun b => { b with
          stx := mkNode dpFor #[b.stx, joined #[for_.stx, some_.stx], mkNullNode #[d.stx]], cost := d.cost + b.cost }
    let isGiven := hasWord for_.stx ["Given", "given"]
    let article? ← oneOf? for_.stop (if isGiven then [["a"], ["an"], ["some"], ["any"]] else [["a"], ["an"]])
    let for_ := article?.elim for_ fun a => { a with stx := joined #[for_.stx, a.stx] }
    let some quantifier := (← quantifier? for_.stop) <|>
      some { stx := noWords, stop := for_.stop } | return #[]
    -- "For integers m and n, P" and "for x ∈ A, P" need no "all", if it is said what kind of objects these are.
    let needsKind := !isGiven && quantifier.stx.getNumArgs == 0
    let start := { quantifier with stx := joined #[for_.stx, quantifier.stx] }
    flat <$> (← objects quantifier.stop #[] isGiven).mapM fun ds => do
      -- In "for all h: P", nobody says what `h` is, and `P` could be its type.
      let comma? ← pause? ds.stop
      let isSaid := comma?.any (·.stx.getAtomVal.trimAscii.toString == ",") || ds.stx.getArgs.back?.any fun d =>
        d.isOfKind dnpDescribed && (d[1].getNumArgs > 0 || d[3].getNumArgs > 0)
      let start' := comma?.elim ds.stop (·.stop)
      let have? ← oneOf? start' [["we", "have", "that"], ["we", "have"], ["it", "holds", "that"]]
      if comma?.isNone && have?.isNone && (← wordAt ds.stop) != "there" then return #[]
      let saysKind (d : Syntax) := !d.isOfKind dnpDescribed || d[1].getNumArgs > 0 || (d[3].find? (· matches .atom _ "∈")).isSome
      if needsKind && !(comma?.isSome && ds.stx.getArgs.all saysKind) then return #[]
      let words := comma?.toArray.map (·.stx) ++ have?.toArray.map (·.stx)
      let claims := (← proposition (have?.elim start' (·.stop))).filter fun b => isSaid || comma?.isNone || !(b.stx.isOfKind dpTerm && b.stx[0].isIdent)
      return claims.map fun b => { b with
        stx := withScope (ds.stx.getArgs.filter (·.isOfKind dnpDescribed) |>.flatMap namesOf)
          [dpIf, dpForEvery, dpExists] b.stx (comma := true) fun b =>
            mkNode dpForEvery #[start.stx, joined (#[ds.stx] ++ words), b]
        cost := ds.cost + b.cost }
  | "a" | "an" => do
    -- "An integer n is even if and only if n + 2 is even" is about every integer.
    let some article ← oneOf? p [["a"], ["an"]] | return #[]
    flat <$> (← described article.stop (named := false)).mapM fun d => do
      let #[x] := listItems d.stx[2] | return #[]
      if d.cost ≥ unknownCost || d.stx[1].getNumArgs == 0 || d.stx[5].getNumArgs > 0 then return #[]
      flat <$> (← predicate d.stop (isPlural := false)).mapM fun v => do
        let first := mkNode dpSays #[mkNullNode #[x], v.stx]
        let make (body : Syntax) := mkNode dpForEvery #[article.stx, mkNullNode #[d.stx], body]
        let some word ← oneOf? v.stop (relations.map (·.1)) | return #[{ v with stx := make first, cost := d.cost + v.cost }]
        let kind := (relations.lookup (word.stx.getArgs.toList.map (·.getAtomVal))).getD dpImplies
        return ((← prefixed word.stop) ++ (← list word.stop)).map fun b => { b with
          stx := make (mkNode kind #[first, word.stx, b.stx]), cost := d.cost + v.cost + b.cost }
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
    -- "There is no solution in positive integers"
    if let some count ← oneOf? start.stop [["no"], ["a"]] then
      if let some noun ← oneOf? count.stop [["solution"], ["solutions"]] then
        unless (← read).concepts.nodes.contains (nextWord WordClass.noun.key noun.stx[0].getAtomVal) do
          let (numbers, stop) ← inNumbers noun.stop
          let some_ := mkNode dpTerm #[mkNode `Distill.English.someSolutionTerm #[noun.stx[0], numbers], noWords]
          let said := joined #[start.stx, count.stx]
          let claim : Syntax := if hasWord count.stx ["no"] then mkNode dpNot #[said, some_] else mkNode dpSame #[said, some_, noWords]
          found := found.push { stx := claim, stop }
          -- "There is no solution when n ≥ 2", "There is no solution for n ≥ 2"
          if let some word ← oneOf? stop [["when"], ["whenever"], ["if"], ["for"]] then
            for q in ← simple word.stop do
              if hasWord word.stx ["for"] && !(q.stx.isOfKind dpTerm && isRelation q.stx[0]) then continue
              found := found.push { q with stx := mkNode dpWhenever #[claim, word.stx, q.stx] }
    let counts := [["a", "unique"], ["exactly", "one"], ["one", "and", "only", "one"], ["unique"],
      ["at", "least", "one"], ["an"], ["a"], ["some"], ["no"]]
    let count? ← oneOf? start.stop counts
    if let some count := count? then
      for d in ← described count.stop (named := false) do
        let words := joined #[start.stx, count.stx]
        if [["an"], ["a"], ["some"]].contains (count.stx.getArgs.toList.map (·.getAtomVal)) then
          found := found ++ (← severalObjects words d)
        else found := found.push { d with stx := thereIs words #[d.stx] }
    -- `a` can also be the name of the object.
    if count?.isNone || found.all (·.cost ≥ unknownCost) || hasWord count?.get!.stx ["a"] then
      for d in ← described start.stop (named := true) do
        found := found ++ (← severalObjects start.stx d).map fun r => { r with cost := r.cost + 1 }
    return found
  | "it" => do
    if let some start ← oneOf? p [["it", "is", "the", "case", "that"], ["it", "must", "be", "the", "case", "that"],
        ["it", "is", "true", "that"], ["it", "must", "be", "that"]] then
      return (← proposition start.stop).map fun a => { a with stx := mkNode dpSame #[start.stx, a.stx, noWords] }
    let some start ← oneOf? p [["it", "is", "not", "the", "case", "that"], ["it", "is", "not", "true", "that"],
        ["it", "is", "false", "that"]] | return #[]
    return (← proposition start.stop).map fun a => { a with stx := mkNode dpNot #[start.stx, a.stx] }
  | _ => return #[]
where
  /-- "P, Q and R", without a comma before "and". Only "then" after it shows that this is one list:
  "since P, Q and R" says that `Q` and `R` follow from `P`. -/
  looseList (p : String.Pos.Raw) : ReadM (Array Reading) := do
    let mut found := #[]
    let mut lists := (← simple p).map fun r => (#[r.stx], r)
    while !lists.isEmpty do
      let mut longer := #[]
      for (parts, last) in lists do
        let some comma ← sign? last.stop "," | continue
        for n in ← chain comma.stop do
          let parts := parts.push (mkNullNode #[comma.stx])
          let r := { n with cost := last.cost + n.cost }
          for kind in [dpAnd, dpOr] do
            if n.stx.isOfKind kind && n.stx.getNumArgs == 3 then
              found := found.push { r with stx := mkList kind (parts.push n.stx) }
          longer := longer.push (parts.push n.stx, r)
      lists := trimBy (·.2) longer
    return found
  /-- `phrases` are noun phrases with the words between them. Only the last one has a condition. -/
  thereIs (words : Syntax) (phrases : Array Syntax) : Syntax :=
    let last := phrases.back!
    let make (last : Syntax) := mkNode dpExists (#[words] ++ phrases.pop.push last)
    if last[5].getNumArgs == 0 then make last else
    withCondition (phrases.filter (·.isOfKind dnpDescribed) |>.flatMap namesOf) last[5][1] fun condition =>
      make (last.setArg 5 (last[5].setArg 1 condition))
  /-- "x ∈ A and an element y of B" -/
  severalObjects (words : Syntax) (first : Reading) : ReadM (Array Reading) := do
    let one := { first with stx := thereIs words #[first.stx] }
    if first.cost ≥ unknownCost || first.stx[5].getNumArgs > 0 then return #[one]
    let comma? ← sign? first.stop ","
    let some and_ ← words? (comma?.elim first.stop (·.stop)) ["and"] | return #[one]
    let count? ← oneOf? and_.stop [["some"], ["an"], ["a"]]
    let separator := joined (comma?.toArray.map (·.stx) ++ #[and_.stx] ++ count?.toArray.map (·.stx))
    let more := (← described (count?.elim and_.stop (·.stop)) (named := count?.isNone)).filter (·.cost < unknownCost)
    return more.map (fun d => { d with
      stx := thereIs words #[first.stx, separator, d.stx], cost := first.cost + d.cost + 1 }) |>.push one
  quantifier? (p : String.Pos.Raw) : ReadM (Option Reading) := do
    let some q ← oneOf? p [["every"], ["all"], ["any"], ["each"]] | return none
    let some count ← oneOf? q.stop [["two"], ["three"], ["four"]] | return some q
    return some { count with stx := joined #[q.stx, count.stx] }
  /-- "integer n and every set A". After "given" each can have an article: "a function f and a set A". -/
  objects (p : String.Pos.Raw) (parts : Array Syntax) (isGiven : Bool) : ReadM (Array Reading) := do
    flat <$> (← described p (named := true)).mapM fun d => do
      let parts := parts.push d.stx
      let here := { d with stx := mkNullNode parts }
      let comma? ← sign? d.stop ","
      let some and_ ← words? (comma?.elim d.stop (·.stop)) ["and"] | do
        -- "for all x ∈ A, y ∈ B and z ∈ C, P": what comes after the comma introduces another object if there is a claim after that, too.
        let some comma := comma? | return #[here]
        -- In "since for all X ∈ F, y ∈ X, we have y ∈ B", the comma after the fact ends it.
        if (← read).areFacts then return #[here]
        let isMember (d : Syntax) := d[1].getNumArgs == 0 && d[5].getNumArgs == 0 && (d[3].find? (·.isToken "∈")).isSome
        unless isMember d.stx do return #[here]
        let known := parts.flatMap fun part => if part.isOfKind dnpDescribed then namesOf part else #[]
        let more := (← objects comma.stop (parts.push comma.stx) isGiven).filter fun m =>
          let next := m.stx[parts.size + 1]
          isMember next && !(namesOf next).any known.contains
        return (more.map fun m => { m with cost := m.cost + d.cost + 1 }).push here
      let article? ← if isGiven then oneOf? and_.stop [["a"], ["an"], ["some"]] else pure none
      let quantifier? := (← quantifier? and_.stop) <|> article?
      let separator := joined (comma?.toArray.map (·.stx) ++ #[and_.stx] ++ quantifier?.toArray.map (·.stx))
      let more ← objects (quantifier?.elim and_.stop (·.stop)) (parts.push separator) isGiven
      -- "m and n > 5" is about both, and "m and every n > 5" is not.
      let cost := d.cost + if quantifier?.isNone then 1 else 0
      return (more.map fun m => { m with cost := m.cost + cost }).push here

private partial def proposition (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let key := (p.byteIdx, (← read).limit.byteIdx)
  if let some known := (← get).propositions[key]? then return known
  let opened ← prefixed p
  let claims ← several (← related p)
  let facts ← severalFacts (opened ++ claims)
  -- There, what comes after a comma and "and" is a fact of its own, and no part of "if and only if".
  let claims := facts ++ claims.filter fun r => !(isRelated r.stx && isList r.stx[2] && facts.any (·.stop == r.stop))
  let trailing ← flat <$> claims.mapM (forObjects (claims.map (·.stop)))
  let result := trim (opened ++ trailing ++ (← butNotBoth trailing) ++ claims)
  modify fun m => { m with propositions := m.propositions.insert key result }
  return result
where
  /-- "P for all x". In "P if Q for all x", that is about `Q`, unless `P` is about `x` too. -/
  forObjects (others : Array String.Pos.Raw) (a : Reading) : ReadM (Array Reading) := do
    let some for_ ← words? (((← sign? a.stop ",").map (·.stop)).getD a.stop) ["for"] | return #[]
    let some quantifier ← oneOf? for_.stop [["every"], ["all"], ["any"], ["each"], ["some"]] | return #[]
    let isSome := hasWord quantifier.stx ["some"]
    flat <$> (← described quantifier.stop (named := true)).mapM fun d => do
      -- "P for some integer" names nothing that `P` could be about.
      if isSome && (namesOf d.stx).isEmpty then return #[]
      let isOne ← isOneObject d.stx
      -- "for some integer k and n > 0" is about one integer, and `n` is not another.
      if isOne && (namesOf d.stx).size > 1 && d.stx[3].getNumArgs > 0 then return #[]
      -- If the sentence can also be read with "for some x" inside of what it says of each, as in "every x satisfies x ≤ k for some k", then its author
      -- is asked which one is meant.
      let isHidden := isSome && hides (namesOf d.stx) a.stx
      if isHidden && !others.any (d.stop ≤ ·) then
        problem for_.stop "it is not clear whether this is the same object for all that the sentence is about. Say where it comes from, as in \
          'for every even integer n, there is an integer k such that n = 2 * k'"
        return #[]
      let one := about a for_ quantifier d
      -- "P for some x, and Q for some y" is two claims, and "P for some x and Q for some y" is, too. "P for all x and Q" can be about all x, so
      -- that needs the comma.
      let comma? ← sign? d.stop ","
      -- "n = 2 * k for some integer k if and only if n is even"
      if comma?.isNone && !isRelated a.stx then
        if let some word ← oneOf? d.stop (relations.map (·.1)) then
          let kind := (relations.lookup (word.stx.getArgs.toList.map (·.getAtomVal))).getD dpImplies
          let next := (← proposition word.stop).filter fun r => !isRelated r.stx && !mentions (namesOf d.stx) r.stx
          if isPair a.stx || next.any (isPair ·.stx) then problem word.stop unclear
          if isPair a.stx then return #[one]
          let next := next.filter (!isPair ·.stx)
          return (next.map fun r => { r with stx := mkNode kind #[one.stx, word.stx, r.stx], cost := one.cost + r.cost }) |>.push one
      if comma?.isNone && !isSome then return #[one]
      let some joiner ← oneOf? (comma?.elim d.stop (·.stop)) [["and"], ["or"]] | do
        -- "n = 3 * k for some k, n = 3 * k + 1 for some k, or n = 3 * k + 2 for some k", if this is all that is said
        let some comma := comma? | return #[one]
        unless (← read).start? == some p && !(← read).areFacts && isSome do return #[one]
        let more := (← proposition comma.stop).filter fun r => isList r.stx && !mentions (namesOf d.stx) r.stx
        return more.filterMap (fun r => do
          let stx ← joined? a.stx one.stx r.stx.getKind (mkNullNode #[comma.stx]) none r.stx
          return { r with stx, cost := one.cost + r.cost + 1 }) |>.push one
      if stepWords.contains (← wordAt joiner.stop) then return #[one]
      let kind := if hasWord joiner.stx ["or"] then dpOr else dpAnd
      let separator := joined (comma?.toArray.map (·.stx) ++ #[joiner.stx])
      -- "for some x, and y > x" and "for some x, and y > 3" can also be about two objects.
      let isObject (stx : Syntax) :=
        let first := if stx.isOfKind dpAnd then stx[0] else stx
        first.isOfKind dpTerm && isRelation first[0]
      -- "n = 2 * k for some k, and n * n = 4 * k * k" says both of the same `k`.
      let startsWithName (stx : Syntax) := (if stx.isOfKind dpAnd then stx[0] else stx)[0][0].isIdent
      let mut found := #[one]
      for r in ← proposition joiner.stop do
        let isSame := mentions (namesOf d.stx) r.stx
        if isSame && (!isSome || (isObject r.stx && startsWithName r.stx)) then continue
        if !isSame && !(isSome && isOne) && isObject r.stx then continue
        -- In "for some integer x and y > 0", nobody knows what `y` is, unless it has been said before.
        let next := if isSame || !isObject r.stx then r.stx else
          let first := (if r.stx.isOfKind dpAnd then r.stx[0] else r.stx)[0]
          match first.find? (·.isIdent) with
          | some x => mkNode dpSame #[mkNode dpKnown #[x], r.stx, noWords]
          | none => r.stx
        let whole := if isSame then a.stx else one.stx
        let some stx := joined? a.stx whole kind separator (comma?.map (·.stx)) next | do
          problem r.stop "this can be read in two ways. Say it in two sentences, or use parentheses to say which is meant"
          continue
        -- Another reading of this can have "for some x" inside, and costs as much, so that the author is asked.
        let both := { r with stx, cost := one.cost + r.cost + if isHidden then 0 else 1 }
        found := found.push (if isSame then about { a with stx, cost := a.cost + r.cost + 1 } for_ quantifier { d with stop := r.stop } else both)
      return found
  /-- "integer k", and not "integers k and m" or "k ∈ A" -/
  isOneObject (d : Syntax) : ReadM Bool := do
    let some noun := d[1].getArgs[0]? | return false
    let some start := noun.getPos? | return false
    let isSaid (isPlural : Bool) := return (← concept .noun start (isBase := some isPlural)).any fun (r, _) => r.stx.structEq noun
    return (← isSaid false) && !(← isSaid true)
  isList (stx : Syntax) : Bool := stx.isOfKind dpAnd || stx.isOfKind dpOr
  isRelated (stx : Syntax) : Bool := relations.any fun (_, kind) => stx.isOfKind kind
  /-- What "`before` for some x, and `next`" says as a whole, where `one` is what `before` says with its object. The words "for some x" change nothing
  about what belongs together: it is what it would be in "`before` and `next`", and nothing if that could be read in two ways. -/
  joined? (before one : Syntax) (kind : SyntaxNodeKind) (separator : Syntax) (comma? : Option Syntax) (next : Syntax) : Option Syntax := do
    let hasComma (stx : Syntax) := isList stx && (stx.getArgs.any fun part => part.isOfKind nullKind && hasWord part [","])
    if isRelated next then
      -- "P for some x, and Q implies R" is two claims, and "P for some x and Q implies R" supposes both.
      if comma?.isSome then guard (kind == dpAnd); return mkList kind #[one, separator, next]
      guard (!isRelated before && !isRelated next[0])
      return next.setArg 0 (← joined? before one kind separator none next[0])
    if isRelated before then
      -- "P if and only if Q for some x or R for some x": both come after "if and only if".
      guard (comma?.isNone && one.isOfKind before.getKind)
      return one.setArg 2 (← joined? before[2] one[2] kind separator none next)
    -- "P and Q, or R" has a comma for that, and "P, and Q or R".
    if isList before && !before.isOfKind kind then guard (comma?.isSome && !hasComma before)
    if isList next && !next.isOfKind kind then guard (comma?.isSome && !hasComma next)
    return mkList kind #[one, separator, next]
  /-- Whether `names` are only used where the sentence speaks of several objects, or says "not": "every n is 2 * k", "neither m nor n is 2 * k". For
  each of them there can be another `k`. -/
  hides (names : Array Name) (stx : Syntax) : Bool :=
    let isHiding : Syntax → Bool := fun s =>
      if s.isOfKind dpSaysOf then !hasWord s[0] ["some"] && mentions names s[2]
      else if s.isOfKind dpSays then
        let isValue := (s[1].find? fun a => (a.isOfKind dcAdjective || a.isOfKind dcVerb) && hasWord a ["equal"]).isSome
        let isAboutEach := s[0].getNumArgs > 1 && !hasWord s[0] ["or"]
        mentions names s[1] && (hasWord s[1][0] ["not", "neither", "cannot"] || (isValue && isAboutEach))
      else if s.isOfKind dpNeither then mentions names s
      else if s.isOfKind dpNot then s[0].getNumArgs == 0 && mentions names s
      else false
    (stx.find? isHiding).isSome
  about (a for_ quantifier d : Reading) : Reading :=
      let make (stx : Syntax) :=
        mkNode dpFor #[stx, joined #[for_.stx, quantifier.stx], mkNullNode #[d.stx]]
      let isAboutPart := [dpImplies, dpWhenever, dpIff, dpUnless].any a.stx.isOfKind &&
        !mentions (namesOf d.stx) a.stx[0]
      { d with stx := if isAboutPart then a.stx.setArg 2 (make a.stx[2]) else make a.stx, cost := a.cost + d.cost }
  /-- "P implies Q, and R implies S": each part says how two propositions are related. Without a comma, `Q`
  and `R` cannot be lists themselves. -/
  several (first : Array Reading) : ReadM (Array Reading) := do
    let mut found := first
    let mut lists := (first.filter (isRelated ·.stx)).map fun r => (#[r.stx], r)
    while !lists.isEmpty do
      let mut longer := #[]
      for (parts, last) in lists do
        let comma? ← sign? last.stop ","
        let some and_ ← oneOf? (comma?.elim last.stop (·.stop)) [["and"], ["but"]] | continue
        if comma?.isNone && isList parts.back![2] then continue
        for n in ← related and_.stop do
          if isRelated n.stx && (comma?.isSome || !isList n.stx[0]) then
            let separator := joined (comma?.toArray.map (·.stx) ++ #[and_.stx])
            longer := longer.push (parts ++ #[separator, n.stx], { n with cost := last.cost + n.cost })
      lists := trimBy (·.2) longer
      found := found ++ lists.map fun (parts, r) => { r with stx := mkList dpAnd parts }
    return found

  /-- "since Q, and P if and only if Q, P": in a list of facts, a comma and "and" end what belongs to "if and only if" and "implies", whatever the other facts say. What is
  said of a claim stays as it is: "Then Q, and P if and only if Q" can be read in two ways. -/
  severalFacts (first : Array Reading) : ReadM (Array Reading) := do
    unless (← read).areFacts && (← read).start? == some p do return #[]
    let mut found := #[]
    let mut lists := (first.filter fun r => r.cost < unknownCost).map fun r => (#[r.stx], r)
    while !lists.isEmpty do
      let mut longer := #[]
      for (parts, last) in lists do
        let some comma ← sign? last.stop "," | continue
        let and? ← words? comma.stop ["and"]
        let next := and?.elim comma.stop (·.stop)
        for n in (← prefixed next) ++ (← related next) do
          if isList n.stx || (isRelated n.stx && isList n.stx[2]) || n.cost ≥ unknownCost then continue
          let separator := joined (#[comma.stx] ++ and?.toArray.map (·.stx))
          let next := (parts ++ #[separator, n.stx], { n with cost := last.cost + n.cost })
          -- Only the last one has "and" before it.
          if and?.isNone then longer := longer.push next
          else if next.1.any isRelated then found := found.push { next.2 with stx := mkList dpAnd next.1 }
      lists := trimBy (·.2) longer
    return found

/-- "P implies Q", "P if Q", or only "P". -/
private partial def related (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let words := relations.map (·.1)
  flat <$> (← list p).mapM fun a => do
    let afterComma ← match ← sign? a.stop "," with
      | some comma => oneOf? comma.stop [["provided", "that"], ["whenever"], ["unless"]]
      | none => pure none
    let some word := (← oneOf? a.stop words) <|> afterComma | return #[a]
    let said := word.stx.getArgs.toList.map (·.getAtomVal)
    let kind := (relations.lookup said).getD dpImplies
    let next := (← prefixed word.stop) ++ (← list word.stop)
    if next.isEmpty then return #[a]
    if isPair a.stx || (kind == dpImplies && a.stx.isOfKind dpNeither) then
      problem word.stop unclear
      return #[]
    let mut found := #[]
    for b in next do
      -- "P implies Q if R", and "P implies Q, and R"
      if (← oneOf? b.stop words).isSome || isPair b.stx then problem b.stop unclear
      else found := found.push { b with stx := mkNode kind #[a.stx, word.stx, b.stx], cost := a.cost + b.cost }
    -- In "P implies Q and R implies S", `Q` ends before "and".
    for b in ← simple word.stop do
      if (← words? b.stop ["and"]).isSome then
        found := found.push { b with stx := mkNode kind #[a.stx, word.stx, b.stx], cost := a.cost + b.cost + 1 }
    return found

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


/-- `*` for each dot that stands between two things, as in "a · b" and "3·2^n". The one of `(· + 1)` stays. The text stays as long as it was. -/
private def timesForDots (sentence : String) : String := Id.run do
  let chars := sentence.toList.toArray
  -- `a'`, `α` and `a⁻¹` end in something that is no letter or digit of a keyboard.
  let isThing (c : Char) := c.isAlphanum || isIdRest c || "([{)]}|√¹²³".contains c || c.val > 0x2000 && c != '·'
  let mut out := ""
  for c in chars, i in [0:chars.size] do
    if c != '·' then out := out.push c; continue
    let before := (chars.extract 0 i).toList.reverse.find? (!·.isWhitespace)
    let after := (chars.extract (i + 1) chars.size).toList.find? (!·.isWhitespace)
    let isBetween := before.any (fun c => isThing c && !"([{".contains c) && after.any fun c => isThing c && !")]}".contains c
    -- The sign has two bytes.
    out := out ++ if isBetween then "* " else "·"
  return out

/-- Read a sentence as if it had `*` for the dot in "a · b". Only sentences are read so: in Lean, `(f · x)` is a function. The text stays
as long as it was, so every place in it is the one in the file. -/
private def withPaperDots (read : ParserFn) : ParserFn := fun c s =>
  let stop := sentenceEnd c.inputString s.pos c.endPos
  let sentence := s.pos.extract c.inputString stop
  -- What is in quotes is meant as it is.
  if !sentence.contains '·' || sentence.contains '"' then read c s else
    adaptUncacheableContextFn (fun core =>
      let input := (0 : String.Pos.Raw).extract core.inputString s.pos ++ timesForDots sentence ++
        stop.extract core.inputString core.inputString.rawEndPos
      if h : core.endPos ≤ input.rawEndPos then { core with inputString := input, endPos_valid := h } else core) read c s

private def readWith (what : String) (kind : SyntaxNodeKind) (reader : String.Pos.Raw → ReadM (Array Reading))
    (areFacts := false) : ParserFn := withPaperDots fun c s =>
  let limit := sentenceEnd c.inputString s.pos c.endPos
  let context : Context := { parser := c, state := s, concepts := getConcepts c.env, limit, areFacts, start? := some s.pos }
  let (readings, memo) := (reader s.pos).run context |>.run {}
  let readings := best readings
  match readings.toList, memo.problem? with
  | [], some (pos, message) => { s with pos }.mkUnexpectedError message [] false
  | [], none => s.mkError what
  | r :: rest, problem? =>
    match problem? with
    | some (pos, message) =>
      if pos > r.stop then { s with pos }.mkUnexpectedError message [] false
      else if pos == r.stop then
        let worst := rest.foldl (max · ·.cost) r.cost
        let problem := mkNode dpProblem #[.atom (r.stx.getHeadInfo) message]
        done s r (rest ++ [{ r with stx := problem, cost := worst + 1 }])
      else done s r rest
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

/-- What a set in braces says of its elements, up to the brace: "n is even and n > 0" in `{n ∈ ℤ | n is even and n > 0}` -/
def inBracesParser : Parser where
  fn := fun c s => if c.options.getBool `distill.inSentence then inSentence c s else s.mkError "a formula"
  info := { firstTokens := .unknown }
where inSentence := readWith "what the elements have in common" dpProp fun p => do
  let input := (← read).parser.inputString
  return (← proposition p).filter fun r => r.stop.get input == '}'

/-- `P` in "If P, write n = 2k", where the words after the comma do something and claim nothing: up to that comma. -/
def conditionParser : Parser where
  fn := readWith "a condition" dpProp fun p => do
    let input := (← read).parser.inputString
    let limit := (← read).limit
    return (← proposition p).filter fun r => goesOn (r.stop.extract input limit)
  info := { firstTokens := .unknown }
where
  goesOn (rest : String) : Bool := Id.run do
    -- "For n = 1 we may take …"
    let some rest := (rest.dropPrefix? ", ").map (·.toString) <|> (if rest.trimAsciiStart.startsWith "we may " || rest.trimAsciiStart.startsWith "we can " then some rest.trimAsciiStart.toString else none) | return false
    let rest := (rest.dropPrefix? "then ").elim rest (·.toString)
    let words := rest.splitOn " "
    let doing := ["write", "let", "take", "choose", "pick", "set", "put", "define", "fix", "consider", "suppose", "assume"]
    match words with
    | "we" :: next :: _ => return doing.contains next || next == "may" || next == "can"
    | first :: next :: _ => return doing.contains first || first.startsWith "(" || (next == "=" && first.all Char.isAlphanum)
    | _ => return false

/-- The letter that a set introduces. `nk` is a product, as in `{nk | k ∈ ℤ}`. -/
def letterParser : Parser where
  fn := fun c s =>
    let start := s.stackSize
    let s := identFn c s
    -- `_y` is a letter that nothing is said about.
    let isLetter (x : Syntax) := looksLikeVariable x || looksLikeVariable (mkIdent (.mkSimple (x.getId.toString.dropWhile (· == '_')).toString))
    if s.hasError || s.stackSize == start || isLetter s.stxStack.back then s else s.mkUnexpectedErrorAt "a letter is expected here" s.pos
  info := ident.info

/-- Nothing, inside of a sentence. In a file of Lean, this fails: what comes after it is notation for sentences. -/
def inSentenceParser : Parser where
  fn := fun c s => if c.options.getBool `distill.inSentence then s else s.mkError "a formula"
  info := epsilonInfo

/-- Nothing, where a bar says "divides": in a sentence, but not in `{x ∈ A` before the bar of the set. -/
def barDividesParser : Parser where
  fn := fun c s =>
    if c.options.getBool `distill.inSentence && !c.options.getBool `distill.noBar then s else s.mkError "a formula"
  info := epsilonInfo

/-- The first part of a set in braces. The bar after it is the one of the set. -/
def beforeBarParser : Parser where
  fn := adaptUncacheableContextFn (fun c => { c with options := c.options.setBool `distill.noBar true }) (categoryParser `term 0).fn
  info := (categoryParser `term 0).info

/-- The word before `p`: "Since" -/
private partial def wordBefore (input : String) (p : String.Pos.Raw) : String :=
  let last (p : String.Pos.Raw) := (p.prev input).get input
  let rec back (p : String.Pos.Raw) (isPart : Char → Bool) := if p.byteIdx > 0 && isPart (last p) then back (p.prev input) isPart else p
  let stop := back p (·.isWhitespace)
  String.Pos.Raw.extract input (back stop (·.isAlpha)) stop

/-- Facts that something follows from, after "since". In "Since P, Q, and R.", `Q` and `R` follow from `P`: a sentence that begins with its facts
says something after them. -/
def factsParser : Parser where
  fn := readWith "a proposition" dpProp (areFacts := true) fun p => do
    let readings ← proposition p
    let input := (← read).parser.inputString
    let isFirst := (wordBefore input p).front.isUpper
    let limit := (← read).limit
    let isAll (r : Reading) := ((String.Pos.Raw.extract input r.stop limit).trimAscii).isEmpty
    let more := readings.filter fun r => r.stop.get input == ','
    return if isFirst && !more.isEmpty && readings.any isAll then more else readings
  info := { firstTokens := .unknown }

/-- What is said of the last subject: "is therefore odd" in "n = 2 * k + 1, and is therefore odd". The
subject is `theSubject`, for `Distill.English.Subjects` to fill in. -/
def predicateParser : Parser where
  fn := readWith "something that is said of the last subject" dpProp fun p => do
    let found ← predicate p (isPlural := false)
    return (found.filter (·.cost < unknownCost)).map fun r => { r with
      stx := mkNode dpSays #[mkNullNode #[mkIdent theSubject], r.stx] }
  info := { firstTokens := .unknown }

/-- Words for a kind of object: "integer" in "the integer 3". -/
def nounParser : Parser where
  fn := readWith "a kind of object" dpProp fun p => return (← concept .noun p).map (·.1)
  info := { firstTokens := .unknown }

/-- A description of an object that has a name. In "a predicate on List α", `α` belongs to the type, and is not a name
for a list. -/
private def descriptions (p : String.Pos.Raw) : ReadM (Array Reading) := do
  let found ← described p (named := false)
  -- "Let X be the range of f" and "Let m be n^2" say what it is, and not of what kind. See `valueParser`.
  if !(← theOperation p).isEmpty then return #[]
  let found := found.filter fun r => r.stx[2].getNumArgs + r.stx[3].getNumArgs == 0 || (r.stx[0].getArgs ++ r.stx[1].getArgs ++ r.stx[4].getArgs ++ r.stx[5].getArgs).size > 0
  let gives (r : Reading) := r.stx[2].getNumArgs > 0 || (r.stx[1][0].getArgs.any (·.isOfKind dcNames))
  return found.filter fun r => !gives r || !found.any fun r' => !gives r' && r'.stop == r.stop

/-- What comes after "Let X be a": "compact set", "finite subset of B", "function from A to B". -/
def descriptionParser : Parser where
  fn := readWith "a description" `Distill.English.dnpDescription descriptions
  info := { firstTokens := .unknown }

/-- What an object is said to be, after "Let m be": "the range of f", "n^2". A word by itself, or several, is a kind of object. -/
def valueParser : Parser where
  fn := readWith "a value" dpProp fun p => do
    let isWords (s : Syntax) := s.isIdent || s.isOfKind ``Lean.Parser.Term.app
    return (← theOperation p) ++ (← formulas p).filter (!isWords ·.stx)
  info := { firstTokens := .unknown }

/-- Names of variables such as "b" or "x and y", and no words. -/
def variablesParser : Parser where
  fn := readWith "the name of an object" dpProp fun p => return (← names p).filter fun r => (listItems r.stx).all looksLikeVariable
  info := { firstTokens := .unknown }

/-- What comes after "Let" or "for every": "x ∈ A", "an even integer n". -/
def objectsParser : Parser where
  fn := readWith "an object" `Distill.English.dnpDescription (described · (named := true))
  info := { firstTokens := .unknown }

/-- Read a formula that ends before `limit`. -/
private def formulaWithin (limit : ParserContext → ParserState → String.Pos.Raw) : ParserFn := withPaperDots fun c s =>
  let context : Context := { parser := c, state := s, concepts := {}, limit := limit c s }
  let (found, _) := (formulas s.pos).run context |>.run {}
  match found.foldl (init := none) fun (best? : Option Reading) r =>
      if best?.any (·.stop ≥ r.stop) then best? else some r with
  | some r => { s with pos := r.stop, stxStack := s.stxStack.push r.stx }
  | none => s.mkError "a formula"

/-- A formula in a sentence, up to the first word that cannot belong to it: `x + 1` in "Take y = x + 1 and …". -/
def formulaParser : Parser where
  fn := formulaWithin fun c s => sentenceEnd c.inputString s.pos c.endPos
  info := { firstTokens := .unknown }

/-- What is defined in "We define p + q to be …", where "to" is no part of the formula. -/
def definedFormulaParser : Parser where
  fn := formulaWithin fun c s =>
    let stop := sentenceEnd c.inputString s.pos c.endPos
    match (s.pos.extract c.inputString stop).splitOn " to " with
    | before :: _ :: _ => s.pos + before + " "
    | _ => stop
  info := { firstTokens := .unknown }

/-- `[formula, link, link, …]`: "a = b (since P) = c" -/
def calculation : SyntaxNodeKind := `Distill.English.calculation
/-- `[a = b, [remark, …]]`, where `a` is what the link before it ended with. -/
def calculationLink : SyntaxNodeKind := `Distill.English.calculationLink

/-- A calculation of at least two links. Each can have remarks in parentheses, so Lean cannot read it as
one formula. -/
private partial def calculationAt (p : String.Pos.Raw) : ReadM (Option Reading) := do
  -- What is related by "↔" can have another relation in it.
  if let some r ← withPrecedence 51 (· != "↔") then return some r
  withPrecedence 21 (· == "↔")
where
  withPrecedence (prec : Nat) (isSign : String → Bool) : ReadM (Option Reading) := do
    let some start ← operand prec p | return none
    links prec isSign #[start.stx] start.stx start.stop
  operand (prec : Nat) (p : String.Pos.Raw) : ReadM (Option Reading) := do
    let some (stop, _) := (← formulaEnds p).find? fun (stop, isEnd) => isEnd && stop > p | return none
    parseLean (categoryParser `term prec).fn p stop (mustReach := false)
  links (prec : Nat) (isSign : String → Bool) (parts : Array Syntax) (left : Syntax) (p : String.Pos.Raw) :
      ReadM (Option Reading) := do
    let done := if parts.size < 3 then none else some { stx := mkNode calculation parts, stop := p : Reading }
    let { parser, limit, .. } ← read
    -- A sign ends with its last character in `n^2=(2k)^2`, and other notations end at a space.
    let isSignOfEquality (c : Char) : Bool := "=<>≤≥≠∣∈∉⊆⊂⊇⊃↔".contains c
    let isEnd : Char → Bool := if p < limit && isSignOfEquality (p.get parser.inputString) then (!isSignOfEquality ·) else (·.isWhitespace)
    let mut stop := p
    while stop < limit && !isEnd (stop.get parser.inputString) do stop := stop.next parser.inputString
    let sign := p.extract parser.inputString stop
    unless !sign.isEmpty && isSign sign do return done
    -- What `x R y` is in Lean, for any relation `R` with a notation.
    -- `∧` binds less than a relation does, so it is not read here.
    let template := s!"x {sign} y"
    let s := (categoryParser `term (prec - 1)).fn.run (mkInputContext template "<relation>")
      { env := parser.env, options := parser.options } parser.tokens (mkParserState template)
    let .node info kind #[_, .atom .., _] := s.stxStack.back | return done
    if s.hasError || s.pos < template.rawEndPos then return done
    let signAtom ← atomTo p stop
    let some right ← operand prec signAtom.stop | return done
    let mut remarks := #[]
    let mut next := right.stop
    while next < limit && next.get parser.inputString == '(' do
      let some remark ← parseLean (categoryParser `distill_paren 0).fn next limit (mustReach := false) | break
      remarks := remarks.push remark.stx
      next := remark.stop
    let claim := Syntax.node info kind #[left, signAtom.stx, right.stx]
    links prec isSign (parts.push (mkNode calculationLink #[claim, mkNullNode remarks])) right.stx next

/-- See `calculation`. -/
def calculationParser : Parser where
  fn := withPaperDots fun c s =>
    let context : Context := { parser := c, state := s, concepts := {}, limit := sentenceEnd c.inputString s.pos c.endPos }
    match ((calculationAt s.pos).run context |>.run {}).1 with
    | some r => { s with pos := r.stop, stxStack := s.stxStack.push r.stx }
    | none => s.mkError "a calculation"
  info := { firstTokens := .unknown }

open PrettyPrinter in
@[combinator_parenthesizer propositionParser, combinator_parenthesizer conditionParser, combinator_parenthesizer factsParser, combinator_parenthesizer inBracesParser, combinator_parenthesizer inSentenceParser, combinator_parenthesizer letterParser, combinator_parenthesizer barDividesParser, combinator_parenthesizer beforeBarParser, combinator_parenthesizer descriptionParser, combinator_parenthesizer valueParser,
  combinator_parenthesizer objectsParser, combinator_parenthesizer formulaParser, combinator_parenthesizer definedFormulaParser, combinator_parenthesizer predicateParser, combinator_parenthesizer variablesParser, combinator_parenthesizer nounParser,
  combinator_parenthesizer calculationParser]
def propositionParser.parenthesizer : Parenthesizer := Parenthesizer.visitToken
open PrettyPrinter in
@[combinator_formatter propositionParser, combinator_formatter conditionParser, combinator_formatter factsParser, combinator_formatter inBracesParser, combinator_formatter inSentenceParser, combinator_formatter letterParser, combinator_formatter barDividesParser, combinator_formatter beforeBarParser, combinator_formatter descriptionParser, combinator_formatter valueParser,
  combinator_formatter objectsParser, combinator_formatter formulaParser, combinator_formatter definedFormulaParser, combinator_formatter predicateParser, combinator_formatter variablesParser, combinator_formatter nounParser,
  combinator_formatter calculationParser]
def propositionParser.formatter : Formatter := Formatter.visitAtom Name.anonymous

end Distill.English
