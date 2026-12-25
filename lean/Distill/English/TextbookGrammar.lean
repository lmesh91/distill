import Distill.English.Syntax

/-!
# The words of a definition in a textbook

"A field is a set K with binary operations + and * and distinct elements 0 and 1 such that for all a, b, c ∈ K:" and then the laws,
one in each line. The sentences come from `tests/textbook/definitions.md`, and not from the declarations of Lean: which of those they
make is the business of `Textbook.lean`.
-/

namespace Distill.English

open Lean Parser

/-- A list of short items such as "+ and *", "0 and 1" or "a, b, c". It ends before the first word that is no such item, so that
"+ and * and distinct elements" are two lists. -/
private def itemsFn (isItem : String → Bool) (what : String) : ParserFn := fun c s => Id.run do
  let input := c.inputString
  let wordAt (p : String.Pos.Raw) : String := Id.run do
    let mut q := p
    while !(c.atEnd q) && !(" \t\n,:.()".contains (q.get input)) do q := q.next input
    return p.extract input q
  let first := wordAt s.pos
  if !isItem first then return s.mkErrorAt what s.pos
  let mut items : Array Syntax := #[]
  let mut p := s.pos
  let mut word := first
  repeat
    let stop := p + word
    items := items.push (.atom (.original (p.extract input p).toRawSubstring p (stop.extract input stop).toRawSubstring stop) word)
    let mut next? : Option (String.Pos.Raw × String) := none
    for separator in [", and ", ", ", " and "] do
      if next?.isNone && (stop.extract input (stop + separator)) == separator then
        let q := stop + separator
        let w := wordAt q
        -- In "an element 1 and a unary operation", "a" is an article.
        let after := q + w
        let following := if after.get input == ' ' then wordAt (after + " ") else ""
        let isArticle := (w == "a" || w == "an") && following.length > 1 && !["and", "is", "are", "such", "then"].contains following
        if isItem w && !isArticle then next? := some (q, w)
    let some (q, w) := next? | break
    p := q; word := w
  let s := { s with pos := p + word, stxStack := s.stxStack.push (mkNullNode items) }
  return whitespace c s

private def itemsParser (isItem : String → Bool) (what : String) : Parser where
  fn := itemsFn isItem what
  info := { firstTokens := .unknown }

private def isLetter (c : Char) : Bool := c.isAlpha || isGreek c || isSubScriptAlnum c

/-- `+`, `*`, `·`, `⁻¹`, `≤` -/
def symbolsParser : Parser :=
  itemsParser (fun w => !w.isEmpty && w.toList.all fun c => !c.isAlphanum && !isLetter c && !"(){}[]⟨⟩\"'".contains c || "¹".contains c) "the symbol of an operation"

/-- `0`, `1`, `e` -/
def elementsParser : Parser :=
  itemsParser (fun w => w.isNat || (!w.isEmpty && isLetter w.front && (w.toList.drop 1).all (fun c => c.isDigit || isSubScriptAlnum c || c == '\''))) "an element"

/-- `a`, `b₁` -/
def lettersParser : Parser :=
  itemsParser (fun w => !w.isEmpty && isLetter w.front && (w.toList.drop 1).all fun c => c.isDigit || isSubScriptAlnum c || c == '\'') "a variable"

/-- Where the item of a list ends whose `- ` is at `start`, if the last thing in it is no full stop. An item goes on in lines that are further
in than its `-`. -/
private def unfinishedItem? (input : String) (map : FileMap) (start : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
  let column := (map.toPosition start).column
  let mut p := start.next input
  let mut stop := p
  let mut last := '-'
  repeat
    if p.atEnd input then break
    let ch := p.get input
    if ch == '\n' then
      let mut q := p.next input
      while !q.atEnd input && q.get input == ' ' do q := q.next input
      if q.atEnd input || q.get input == '\n' || (map.toPosition q).column ≤ column then break
      p := q
    else if (p.extract input (p + "--")) == "--" then
      -- A comment
      while !p.atEnd input && p.get input != '\n' do p := p.next input
    else
      p := p.next input
      if !ch.isWhitespace then
        stop := p
        last := ch
  return if last == '.' then none else some stop

/-- `- ` before a law. Without the full stop of the law above, it would be a minus. So that is looked for before the law is read. -/
def bullet : Parser := { symbol "- " with
  fn := fun c s =>
    let start := s.pos
    let s' := symbolFn "-" c s
    if s'.hasError then s' else match unfinishedItem? c.inputString c.fileMap start with
      | some stop => s.mkErrorAt "a full stop at the end of this line" stop
      | none => s' }

@[combinator_parenthesizer bullet] def bullet.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter bullet] def bullet.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.symbolNoAntiquot.formatter "- "

@[combinator_parenthesizer symbolsParser] def symbolsParser.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_parenthesizer elementsParser] def elementsParser.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_parenthesizer lettersParser] def lettersParser.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter symbolsParser] def symbolsParser.formatter : PrettyPrinter.Formatter := pure ()
@[combinator_formatter elementsParser] def elementsParser.formatter : PrettyPrinter.Formatter := pure ()
@[combinator_formatter lettersParser] def lettersParser.formatter : PrettyPrinter.Formatter := pure ()

declare_syntax_cat distill_given (behavior := both)
declare_syntax_cat distill_law (behavior := both)
declare_syntax_cat distill_rule (behavior := both)
declare_syntax_cat distill_textbook (behavior := both)

/-! ## What a set comes with -/

scoped syntax (name := tgBinary) (&"a ")? &"binary " (&"operations " <|> &"operation ") symbolsParser : distill_given
scoped syntax (name := tgUnary) (&"a ")? &"unary " (&"operations " <|> &"operation ") symbolsParser : distill_given
scoped syntax (name := tgElements) (&"an " <|> &"distinct ")? (&"elements " <|> &"element ") elementsParser : distill_given
scoped syntax (name := tgRelation) (&"a ")? (&"relations " <|> &"relation ") symbolsParser : distill_given

/-! ## Laws -/

/-- "Addition." above some laws. -/
scoped syntax (name := tlHeading) ident distillPeriod : distill_law
scoped syntax (name := tlLaw) bullet distill_prop distillPeriod : distill_law

/-- "for all a, b, c ∈ K" -/
syntax tbForAll := &"for " &"all " lettersParser (" ∈ " ident)?

/-- "A field is a set K with binary operations + and * such that for all a, b ∈ K:" -/
scoped syntax (name := tbSet)
  atomic((&"A " <|> &"An ") (notFollowedBy(&"is ") distill_defined_word)+ &"is " &"a " &"set " ident &"with ")
  sepBy1(distill_given, ", ", (atomic(", " &"and ") <|> ", " <|> &"and "))
  &"such " &"that " (tbForAll)? ":" distill_law+ : distill_textbook

/-- "A commutative ring is a ring R such that for all a, b ∈ R:" and "A field is a commutative ring K that is also a division ring." -/
scoped syntax (name := tbIs)
  atomic((&"A " <|> &"An ") (notFollowedBy(&"is ") distill_defined_word)+ &"is " (&"an " <|> &"a ") notFollowedBy(&"set ") nounParser ident)
  (&"that " &"is " &"also " sepBy1((&"an " <|> &"a ") nounParser, ", ", (atomic(", " &"and ") <|> ", " <|> &"and ")))?
  (&"with " sepBy1(distill_given, ", ", (atomic(", " &"and ") <|> ", " <|> &"and ")))?
  (distillPeriod <|> (&"such " &"that " (tbForAll)? ":" distill_law+)) : distill_textbook

/-- "An interval consists of integers a and b such that a ≤ b." -/
scoped syntax (name := tbConsists)
  atomic((&"A " <|> &"An ") (notFollowedBy(&"consists ") distill_defined_word)+ &"consists " &"of ")
  sepBy1(((&"an " <|> &"a ")? objectsParser), ", ", (atomic(", " &"and ") <|> ", " <|> &"and "))
  (distillPeriod <|> (&"such " &"that " ":" distill_law+)) : distill_textbook

/-! ## Rules -/

/-- "n is a natural number", "l and r are binary trees" -/
syntax tbKind := lettersParser (&"is " <|> &"are ") (&"an " <|> &"a ")? (notFollowedBy(&"and " <|> &"then ") distill_defined_word)+
/-- "If n is a natural number, then its successor S(n) is a natural number." and "Zero is a natural number." -/
scoped syntax (name := trRule)
  bullet (&"If " sepBy1(tbKind, ", ", (atomic(", " &"and ") <|> atomic(", " notFollowedBy(&"then ")) <|> &"and ")) ", " &"then ")?
  (&"its " (notFollowedBy(ident noWs "(") distill_defined_word)+)? (notFollowedBy(&"is ") distill_defined_word)+ (noWs "(" lettersParser ")")?
  &"is " (&"an " <|> &"a ") distill_defined_word+ distillPeriod : distill_rule

/-- "The natural numbers are defined inductively by the following rules:" and "These are the only natural numbers." -/
scoped syntax (name := tbRules)
  atomic((&"The ")? (notFollowedBy(&"are ") distill_defined_word)+ &"are " &"defined " &"inductively ") &"by " &"the " &"following " &"rules" ":"
  distill_rule+ (&"These " &"are " &"the " &"only " distill_defined_word+ distillPeriod)? : distill_textbook

scoped syntax (name := distillTextbook) "distill " "def " withPosition((lineEq distill_title_word)+) distill_stmt_line* distill_textbook : command

end Distill.English
