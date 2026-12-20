import Lean

/-!
# Distill English Syntax (Scoped Compositional Grammar)

Defines Lean-native syntax categories for controlled mathematical English statements and
proof tactics using an orthogonal, class-based compositional design:

1. **Minimal scoped reserved connectives** (`and`, `or`, `by`) stop Lean's greedy `term` parser
   cleanly so `C ⊆ A and C ⊆ B` and `x ∈ A by the definition of subset` never parse as application.
2. **Orthogonal construction classes**:
   - `distill_adverb` / `distill_lead_adverb`: sentence adverbs and filler words (`clearly`,
     `certainly`, `immediately`, `again`, `directly`, `automatically`, `unconditionally`, …),
     all ignored uniformly in one shared slot.
   - `distill_link_word`: premise-to-conclusion linking words (`so`, `hence`, `thus`, `gives`,
     `yields`, `whence`, `implies`, `which means`, …), one shared slot across links and claims.
   - `distill_paren`: inline parenthetical clauses (`(giving x ∈ A ∪ B)`, `(by reflexivity)`,
     `(so x ∈ B ∪ A)`, `(which is assumed)`, `(which follows from A ⊆ B)`).
   - `distill_case_header`: case and direction headers (`(⇒)`, `(⇐)`, `Case 1:`,
     `Base case:`, `Inductive step:`, `For the reverse inclusion,`, `Conversely,`).
   - `dcEitherCase`: `Either P, in which case ..., or Q, in which case ...`.
   - Local lemmas (`for any [two] sets X and Y, ...`) and `Applying this ... to (A, B) gives ...`.
3. **Grammar-derived parse error suggestions**: when a sentence fails to parse, `untilSentenceDotFn`
   extracts supported forms directly from Lean's live `ParserDescr` grammar in `c.env`, names the
   failing fragment, and suggests the closest forms without any hand-written suggestion table.
-/

namespace Distill.English

open Lean Parser

/-- Strip a rightmost `Lean.Parser.Term.completion #[inner, dotAtom]` node (produced when Lean's
`term` parser consumes a sentence-final `.` right after an identifier or projection), returning
`(cleanSyntax, dotAtom)`. -/
partial def stripRightmostCompletion (stx : Syntax) : Option (Syntax × Syntax) :=
  match stx with
  | .node _ `Lean.Parser.Term.completion #[inner, dotAtom] =>
    some (inner, dotAtom)
  | .node info `choice args =>
    let results := args.map stripRightmostCompletion
    if results.any (·.isSome) then
      let dotAtom := (results.findSome? id).get!.2
      let cleaned := args.zipWith (fun a r => match r with | some (c, _) => c | none => a) results
      some (.node info `choice cleaned, dotAtom)
    else none
  | .node info kind args =>
    if args.isEmpty then none
    else
      let rec go (i : Nat) : Option (Syntax × Syntax) :=
        match i with
        | 0 => none
        | k + 1 =>
          let child := args[k]!
          match child with
          | .node _ `null #[] => go k
          | _ =>
            match stripRightmostCompletion child with
            | some (cleanChild, dotAtom) =>
              some (.node info kind (args.set! k cleanChild), dotAtom)
            | none => none
      go args.size
  | _ => none

/-- Custom parser for sentence-final `.` that handles both ordinary `.` tokens and periods
eagerly consumed into `Lean.Parser.Term.completion` at the end of a preceding `term`.
Uses only `SyntaxStack.pop`/`push` so Lean's internal substack frame invariant is preserved. -/
def distillPeriodFn : ParserFn := fun c s =>
  let sDot := symbolFn "." c s
  if !sDot.hasError then
    sDot
  else
    let rec popAndUnwrap (fuel : Nat) (st : SyntaxStack) (saved : List Syntax) :
        Option (SyntaxStack × Syntax) :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if st.isEmpty then none
        else
          let top := st.back
          let st' := st.pop
          match top with
          | .node _ `null #[] => popAndUnwrap fuel' st' (top :: saved)
          | _ =>
            match stripRightmostCompletion top with
            | some (clean, dotAtom) =>
              let st'' := (clean :: saved).foldl (init := st') (·.push ·)
              some (st'', dotAtom)
            | none => none
    match popAndUnwrap 4 s.stxStack [] with
    | some (st'', dotAtom) => { s with stxStack := st'' }.pushSyntax dotAtom
    | none => sDot

/-- Find the byte position of the first sentence-ending `.` (followed by whitespace or EOF)
at bracket-depth 0 starting from `startPos`, ignoring field projections like `h.1` or `MyNat.zero`. -/
private partial def findSentenceDotPos (input : String) (startPos endPos : String.Pos.Raw) : String.Pos.Raw :=
  let rec go (pos : String.Pos.Raw) (depth : Nat) (inStr : Bool) (esc : Bool) : String.Pos.Raw :=
    if pos < endPos then
      let ch := String.Pos.Raw.get input pos
      let nextPos := String.Pos.Raw.next input pos
      if inStr then
        if esc then go nextPos depth true false
        else if ch == '\\' then go nextPos depth true true
        else if ch == '"' then go nextPos depth false false
        else go nextPos depth true false
      else if ch == '"' then
        go nextPos depth true false
      else if ch == '(' || ch == '{' || ch == '[' then
        go nextPos (depth + 1) false false
      else if ch == ')' || ch == '}' || ch == ']' then
        go nextPos (depth - 1) false false
      else if depth == 0 && ch == '.' then
        let atEnd := nextPos ≥ endPos
        let nextIsWs := if atEnd then true else
          let nc := String.Pos.Raw.get input nextPos
          nc == ' ' || nc == '\n' || nc == '\r' || nc == '\t'
        if nextIsWs then pos else go nextPos depth false false
      else
        go nextPos depth false false
    else
      endPos
  go startPos 0 false false

/-! ### Grammar-Derived Parse Error Suggestions -/

/-- Render a live `Lean.ParserDescr` expression from `c.env` into a concise human-readable
syntax template (e.g. `Let <ident> ∈ <term>`, `Suppose [that] <prop>`). -/
private partial def renderParserDescr (e : Expr) (fuel : Nat := 40) : String :=
  if fuel == 0 then "" else
  let fn := e.getAppFn.constName
  let args := e.getAppArgs
  let strLit (a : Expr) : String :=
    match a with
    | .lit (.strVal s) => s.trimAscii.toString
    | _ => ""
  let nameStr (a : Expr) : String :=
    match a with
    | .app (.const ``Name.mkStr1 _) (.lit (.strVal s)) => s
    | _ => ""
  match fn with
  | ``ParserDescr.node => if args.size >= 3 then renderParserDescr args[2]! (fuel - 1) else ""
  | ``ParserDescr.trailingNode => if args.size >= 4 then renderParserDescr args[3]! (fuel - 1) else ""
  | ``ParserDescr.symbol => if args.size >= 1 then strLit args[0]! else ""
  | ``ParserDescr.nonReservedSymbol => if args.size >= 1 then strLit args[0]! else ""
  | ``ParserDescr.cat =>
    if args.size >= 1 then
      let s := nameStr args[0]!
      if s.isEmpty then "<expr>"
      else
        let short := s.replace "distill_" ""
        s!"<{short}>"
    else "<expr>"
  | ``ParserDescr.const =>
    if args.size >= 1 then
      let s := nameStr args[0]!
      if s.isEmpty then "" else s!"<{s}>"
    else ""
  | ``ParserDescr.binary =>
    if args.size >= 3 then
      let kind := nameStr args[0]!
      if kind == "andthen" then
        let l := renderParserDescr args[1]! (fuel - 1)
        let r := renderParserDescr args[2]! (fuel - 1)
        if l.isEmpty then r else if r.isEmpty then l else s!"{l} {r}"
      else if kind == "orelse" then
        let l := renderParserDescr args[1]! (fuel - 1)
        let r := renderParserDescr args[2]! (fuel - 1)
        if l.isEmpty then r
        else if r.isEmpty then l
        else if l.length <= 16 && r.length <= 16 && (l.splitOn "/").length < 2 then s!"{l}/{r}"
        else l
      else
        renderParserDescr args[1]! (fuel - 1)
    else ""
  | ``ParserDescr.unary =>
    if args.size >= 2 then
      let kind := nameStr args[0]!
      if kind == "lookahead" || kind == "notFollowedBy" then ""
      else
        let inner := renderParserDescr args[1]! (fuel - 1)
        if kind == "optional" then if inner.isEmpty then "" else s!"[{inner}]"
        else if kind == "many" || kind == "many1" then if inner.isEmpty then "" else s!"{inner}..."
        else inner
    else ""
  | _ => ""

/-- Extract all leading tokens and rendered forms for `Distill.English` proof rules directly
from `env` (zero hand-written suggestion lists). -/
private def collectGrammarForms (env : Environment) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let cats := (parserExtension.getState env).categories
  for catName in #[`distill_clause, `distill_discourse, `distill_case_header] do
    if let some cat := cats.find? catName then
      for (nm, _) in cat.kinds.toList do
        if let some info := env.find? nm then
          if info.type.isConstOf ``ParserDescr then
            if let some val := info.value? then
              let rendered := (renderParserDescr val 48).trimAscii.toString
              if !rendered.isEmpty && rendered.length <= 72 then
                let firstWord := (rendered.splitOn " ").headD "" |>.toLower
                out := out.push (firstWord, rendered)
  out

/-- Simple character-overlap + prefix similarity score (higher = closer) between a failing token
and a grammar-generated form. -/
private def formSimilarity (badTok : String) (firstWord : String) (form : String) : Nat :=
  let b := badTok.toLower.trimAscii.toString
  let f := form.toLower
  if b.isEmpty then 0
  else if firstWord == b then 100
  else if firstWord.startsWith b || b.startsWith firstWord then 60
  else if (f.splitOn b).length > 1 then 40
  else
    let bChars := b.toList
    let wChars := firstWord.toList
    let shared := bChars.filter (wChars.contains ·) |>.length
    shared * 4

/-- Extract the failing word/fragment starting at `pos` inside `[startPos, endPos)`. -/
private def extractFailingFragment (input : String) (pos endPos : String.Pos.Raw) : String := Id.run do
  let mut p := pos
  -- Skip leading whitespace
  while p < endPos do
    let ch := String.Pos.Raw.get input p
    if ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' then
      p := String.Pos.Raw.next input p
    else
      break
  let start := p
  let mut count := 0
  while p < endPos && count < 28 do
    let ch := String.Pos.Raw.get input p
    if ch == '\n' || ch == '\r' then break
    p := String.Pos.Raw.next input p
    count := count + 1
  let raw := (String.Pos.Raw.extract input start p).trimAscii.toString
  if raw.isEmpty then "<end of sentence>" else raw

/-- Suggest up to 3 closest grammar-generated forms from `env` for a failing fragment. -/
private def suggestClosestForms (env : Environment) (fragment : String) : Array String := Id.run do
  let badTok := (fragment.splitOn " ").headD ""
  let forms := collectGrammarForms env
  let scored := forms.map fun (fw, rendered) => (formSimilarity badTok fw rendered, rendered)
  let sorted := scored.qsort fun a b => if a.1 != b.1 then a.1 > b.1 else a.2 < b.2
  let mut uniq : Array String := #[]
  for (_, r) in sorted do
    if !uniq.contains r then
      uniq := uniq.push r
      if uniq.size >= 3 then break
  uniq

/-- Build a recovery `dsbError` syntax node spanning `[startPos, dotPos)` carrying a
grammar-derived parse error message so elaboration logs the error and continues to later sentences. -/
private def mkParseErrorNode (startPos dotPos : String.Pos.Raw) (msg : String) : Syntax :=
  let info := SourceInfo.original "".toRawSubstring startPos "".toRawSubstring dotPos
  Syntax.node info `Distill.English.dsbError #[Syntax.mkStrLit msg (info := info)]

/-- Run parser `p` bounded to the current sentence (stopping right before the sentence-ending `.`
at bracket-depth 0) so Lean's `term` parser cannot consume `. NextSentence` as a field projection.
When parsing fails inside a `.`-terminated sentence, recovers into a `dsbError` node carrying the
failing fragment and closest supported forms extracted live from `c.env`, advancing to `dotPos`
so subsequent sentences still parse and elaborate against the current proof state. -/
def untilSentenceDotFn (p : ParserFn) : ParserFn := fun c s =>
  let startPos := s.pos
  let dotPos := findSentenceDotPos c.inputString startPos c.endPos
  let sOut :=
    if h : dotPos ≤ c.endPos then
      let cBounded := c.setEndPos dotPos (Nat.le_trans h c.endPos_valid)
      p cBounded s
    else
      p c s
  -- Check if parsing failed OR left unconsumed non-whitespace tokens before the sentence dot
  let trailingUnconsumed : Bool := Id.run do
    if sOut.hasError || dotPos ≥ c.endPos then return false
    let mut q := sOut.pos
    while q < dotPos do
      let ch := String.Pos.Raw.get c.inputString q
      if ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' then
        q := String.Pos.Raw.next c.inputString q
      else
        return true
    return false
  if sOut.hasError || trailingUnconsumed then
    let errPos := if sOut.hasError then sOut.pos else sOut.pos
    let frag := extractFailingFragment c.inputString errPos dotPos
    let suggestions := suggestClosestForms c.env frag
    let sugPart :=
      if suggestions.isEmpty then ""
      else
        let sugStr := String.intercalate " | " (suggestions.toList.map (fun x => s!"`{x}`"))
        s!"; closest supported forms: {sugStr}"
    let baseMsg :=
      match sOut.errorMsg with
      | some err =>
        if !err.unexpected.isEmpty then s!"{err.unexpected}: parse error near '{frag}'{sugPart}"
        else s!"parse error near '{frag}'{sugPart}"
      | none => s!"parse error near '{frag}'{sugPart}"
    if dotPos < c.endPos && dotPos > startPos then
      -- Recover cleanly at the sentence boundary so later sentences continue parsing
      let sRec := s.restore s.stxStack.size dotPos
      sRec.pushSyntax (mkParseErrorNode startPos dotPos baseMsg)
    else
      match sOut.errorMsg with
      | some err =>
        { sOut with errorMsg := some { err with expected := err.expected ++ [baseMsg] } }
      | none => sOut
  else
    sOut

/-- Prose parenthetical starters that never begin a Lean function-application argument. -/
private def proseParenStarters : Array String := #[
  "by", "giving", "yielding", "showing", "proving", "which", "since", "because",
  "as", "from", "so", "hence", "thus", "therefore", "whence", "consequently",
  "using", "applying", "clearly", "certainly", "immediately", "note", "recall",
  "see", "cf", "i.e.", "e.g."
]

/-- Scan forward from `startPos` up to `endPos` at bracket depth 0 to find the start of
a prose parenthetical like `(by ...)`, `(giving ...)`, or `(which ...)` so Lean's `term`
parser does not misparse it as a function application `A (by ...)`. -/
private def findProseParenPos (input : String) (startPos endPos : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let mut pos := startPos
  let mut depth : Nat := 0
  let mut inStr : Bool := false
  let mut escaped : Bool := false
  while pos < endPos do
    let ch := String.Pos.Raw.get input pos
    if inStr then
      if escaped then escaped := false
      else if ch == '\\' then escaped := true
      else if ch == '"' then inStr := false
    else
      if ch == '"' then inStr := true
      else if ch == '(' && depth == 0 && pos > startPos then
        -- Peek at the first word after `(`
        let mut q := String.Pos.Raw.next input pos
        while q < endPos do
          let c := String.Pos.Raw.get input q
          if c == ' ' || c == '	' then q := String.Pos.Raw.next input q else break
        let wStart := q
        while q < endPos do
          let c := String.Pos.Raw.get input q
          if c.isAlphanum || c == '.' then q := String.Pos.Raw.next input q else break
        let word := (String.Pos.Raw.extract input wStart q).toLower
        if proseParenStarters.contains word then
          return pos
        depth := depth + 1
      else if ch == '(' || ch == '[' || ch == '{' then depth := depth + 1
      else if ch == ')' || ch == ']' || ch == '}' then
        if depth > 0 then depth := depth - 1
    pos := String.Pos.Raw.next input pos
  return endPos

/-- Parse a Lean `term` bounded before any trailing prose parenthetical `(by ...)`, `(giving ...)`, etc. -/
def distillTermFn : ParserFn := fun c s =>
  let stopPos := findProseParenPos c.inputString s.pos c.endPos
  if h : stopPos ≤ c.endPos then
    let cBounded := c.setEndPos stopPos (Nat.le_trans h c.endPos_valid)
    (categoryParser `term 0).fn cBounded s
  else
    (categoryParser `term 0).fn c s

def distillTerm : Parser where
  fn := distillTermFn
  info := { firstTokens := .unknown }

@[combinator_parenthesizer distillTerm]
def distillTerm.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

@[combinator_formatter distillTerm]
def distillTerm.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- Sentence-final period parser (`.`), compatible with trailing `term` expressions. -/
def distillPeriod : Parser where
  fn := distillPeriodFn
  info := { firstTokens := .unknown }

@[combinator_parenthesizer distillPeriod]
def distillPeriod.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

@[combinator_formatter distillPeriod]
def distillPeriod.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- Textbook function-application notation `P(x)` (no space before `(`) inside `Distill.English`. -/
scoped syntax:max ident noWs "(" term ")" : term
macro_rules
  | `($f:ident($x:term)) => `($f $x)

/-! ## Syntax Categories -/

declare_syntax_cat distill_title_word
declare_syntax_cat distill_phrase_word
declare_syntax_cat distill_var_list
declare_syntax_cat distill_adverb (behavior := both)
declare_syntax_cat distill_lead_adverb (behavior := both)
declare_syntax_cat distill_link_word (behavior := both)
declare_syntax_cat distill_case_header (behavior := both)
declare_syntax_cat distill_paren (behavior := both)
declare_syntax_cat distill_prop (behavior := both)
declare_syntax_cat distill_fact_list (behavior := both)
declare_syntax_cat distill_reason
declare_syntax_cat distill_stmt_line
declare_syntax_cat distill_notation_clause (behavior := both)
declare_syntax_cat distill_def_body
declare_syntax_cat distill_field_decl
declare_syntax_cat distill_ctor_decl
declare_syntax_cat distill_discourse (behavior := both)
declare_syntax_cat distill_let_tail (behavior := both)
declare_syntax_cat distill_assume_mod
declare_syntax_cat distill_clause (behavior := symbol)
declare_syntax_cat distill_subclause (behavior := both)
declare_syntax_cat distill_link (behavior := both)
declare_syntax_cat distill_sent_body (behavior := both)
declare_syntax_cat distill_sentence (behavior := both)

/-! ## 1. Registry Vocabulary Tokens & Shared Construction Classes -/

scoped syntax (name := dtwWord)
  (atomic(ident noWs "-" noWs ident) <|> ident <|> &"of" <|> &"the" <|> &"a" <|> &"an" <|> "and" <|> "or"
   <|> "for" <|> "by" <|> "in" <|> "with" <|> "from" <|> "to" <|> "if" <|> "then" <|> "implies") : distill_title_word

scoped syntax (name := dpwWord)
  (atomic(ident noWs "-" noWs ident) <|> ident <|> &"of" <|> &"the" <|> &"a" <|> &"an"
   <|> "and" <|> "or" <|> "for" <|> "by" <|> "in" <|> "with" <|> "from" <|> "to"
   <|> "if" <|> "then" <|> "notation" <|> "inductive" <|> "mutual") : distill_phrase_word

-- Class A: Sentence adverbs & filler words (one shared slot, all ignored uniformly)
scoped syntax (name := daWord)
  (&"certainly" <|> &"clearly" <|> &"immediately" <|> &"again" <|> &"directly"
   <|> &"automatically" <|> &"evidently" <|> &"obviously" <|> &"indeed"
   <|> &"likewise" <|> &"similarly" <|> &"symmetrically" <|> &"moreover"
   <|> &"also" <|> &"furthermore" <|> &"however" <|> &"here" <|> &"now"
   <|> &"next" <|> &"finally" <|> &"first" <|> &"second" <|> &"third"
   <|> &"unconditionally" <|> &"trivially" <|> &"plainly" <|> &"simply"
   <|> &"naturally" <|> &"precisely" <|> &"equivalently" <|> &"conversely"
   <|> &"must" <|> &"still" <|> &"already" <|> &"easily" <|> &"readily" <|> &"always"
   <|> atomic(&"in " &"particular") <|> atomic(&"as " &"well")) : distill_adverb

scoped syntax (name := dlaWord)
  (&"Certainly" <|> &"Clearly" <|> &"Immediately" <|> &"Again" <|> &"Directly"
   <|> &"Automatically" <|> &"Evidently" <|> &"Obviously" <|> &"Indeed"
   <|> &"Likewise" <|> &"Similarly" <|> &"Symmetrically" <|> &"Moreover"
   <|> &"Also" <|> &"Furthermore" <|> &"However" <|> &"Here" <|> &"Now"
   <|> &"Next" <|> &"Finally" <|> &"First" <|> &"Second" <|> &"Third"
   <|> &"Unconditionally" <|> &"Trivially" <|> &"Plainly" <|> &"Simply"
   <|> &"Naturally" <|> &"Precisely" <|> &"Equivalently"
   <|> atomic(&"In " &"particular")) : distill_lead_adverb

-- Class B: Premise-to-conclusion linking words (one shared slot across links and claims)
scoped syntax (name := dlwSimple)
  (&"so" <|> &"hence" <|> &"thus" <|> &"therefore" <|> &"whence" <|> &"consequently"
   <|> &"gives" <|> &"yields" <|> &"implies" <|> &"proves" <|> &"shows"
   <|> &"giving" <|> &"yielding" <|> &"proving" <|> &"showing") : distill_link_word

scoped syntax (name := dlwWhich)
  atomic(&"which " (&"means" <|> &"gives" <|> &"yields" <|> &"implies" <|> &"shows" <|> &"proves" <|> &"establishes") (&" that")?) : distill_link_word

scoped syntax (name := dlwFromWhich)
  atomic("from " &"which " ((&"we " distill_adverb* (&"have" <|> &"get" <|> &"obtain" <|> &"conclude" <|> &"deduce" <|> &"see"))
    <|> (&"it " &"follows")) (&" that")?) : distill_link_word

-- Class C: Case & direction headers (one shared slot in discourse)
scoped syntax (name := dchIffDir)
  atomic("(" ("⇒" <|> "⇐") ")") (":")? : distill_case_header

scoped syntax (name := dchCaseNum)
  atomic(&"Case " num (" (" distill_prop ")")? (":" <|> ", ")) : distill_case_header

scoped syntax (name := dchBase)
  atomic((&"In " &"the ")? (&"Base " <|> &"base ") &"case" (" (" distill_prop ")")? (":" <|> ", ")?) : distill_case_header

scoped syntax (name := dchIndStep)
  atomic((&"In " &"the ")? (&"Inductive " <|> &"inductive ") &"step" (" (" distill_prop ")")? (":" <|> ", ")?) : distill_case_header

scoped syntax (name := dchDir)
  atomic("For " &"the " (&"forward " <|> &"reverse " <|> &"opposite " <|> &"first " <|> &"second " <|> &"other ")
    (&"inclusion" <|> &"direction" <|> &"implication" <|> &"case") (":" <|> ", ")) : distill_case_header

scoped syntax (name := dchConverse)
  atomic((&"For " &"the " (&"converse" <|> &"second" <|> &"first")) <|> &"Conversely") (":" <|> ", ") : distill_case_header

scoped syntax (name := dchInCase)
  atomic("In " ((&"either " <|> &"both ") (&"case" <|> &"cases")
    <|> (&"the " (&"first " <|> &"second " <|> &"other ") &"case")) (":" <|> ", ")?) : distill_case_header

-- Class D: Parenthetical clauses inside a sentence
scoped syntax (name := dparenRefl)
  atomic("(" "by " &"reflexivity" ")") : distill_paren

scoped syntax (name := dparenReason)
  atomic("(" distill_reason ")") : distill_paren

scoped syntax (name := dparenLink)
  atomic("(" distill_link_word distill_adverb* distill_subclause ")") : distill_paren

scoped syntax (name := dparenWhich)
  atomic("(" &"which " ((&"is " (&"assumed" <|> &"given" <|> &"immediate"))
    <|> (&"holds" (distill_reason)?)
    <|> (&"follows " "from " distill_fact_list)) ")") : distill_paren

scoped syntax (name := dparenClause)
  atomic("(" distill_clause ")") : distill_paren

/-! ## 2. Variable Lists & Fact Lists -/

scoped syntax (name := dvlMore)
  ident (atomic(", " "and ") <|> " and "
    <|> atomic(", " lookahead(ident (", " <|> " and " <|> " : " <|> " ∈ " <|> &" be "))))
  distill_var_list : distill_var_list
scoped syntax (name := dvlSingle) ident : distill_var_list

scoped syntax (name := dflCons)
  atomic(term (" holds")?
    (atomic(", " "and " notFollowedBy(&"therefore" <|> &"thus" <|> &"hence" <|> &"so" <|> &"let" <|> &"pick" <|> &"take" <|> &"choose" <|> &"fix" <|> &"suppose" <|> &"assume"))
     <|> " and "
     <|> " with "
     <|> atomic(", " lookahead(term ", "))))
  distill_fact_list : distill_fact_list
scoped syntax (name := dflExists)
  atomic(&"there " "exists ") (&"an " <|> &"some " <|> &"a ")? (&"element ")? ident
  &"such " &"that " distill_prop : distill_fact_list
scoped syntax (name := dflSingle) (priority := low) term (" holds")? : distill_fact_list

/-! ## 3. Propositions -/

scoped syntax (name := dpIf) "if " distill_prop ", " ("then ")? distill_prop : distill_prop
scoped syntax (name := dpForEveryTyped) (priority := high)
  "for " atomic((&"every " <|> &"all " <|> &"any ") (&"two " <|> &"three ")? ident distill_var_list ", ")
  distill_prop : distill_prop
scoped syntax (name := dpForEvery) (priority := high)
  "for " atomic((&"every " <|> &"all " <|> &"any ") distill_var_list ", ")
  distill_prop : distill_prop
scoped syntax (name := dpExists)
  atomic(&"there " "exists ") (&"an " <|> &"some " <|> &"a ")? (&"element ")? ident
  &"such " &"that " distill_prop : distill_prop
scoped syntax (name := dpImplies)
  atomic(distillTerm " implies ") distill_prop : distill_prop
scoped syntax (name := dpWhenever)
  atomic(distillTerm " whenever ") distill_prop : distill_prop
scoped syntax (name := dpAnd)
  atomic(distillTerm (distill_paren)? (" holds")? (atomic(" and " &"that ") <|> " and ") notFollowedBy(&"therefore" <|> &"thus" <|> &"hence" <|> &"so"))
  distill_prop : distill_prop
scoped syntax (name := dpOr)
  (&"either ")? atomic(distillTerm (distill_paren)? " or ") distill_prop : distill_prop
scoped syntax (name := dpBothAnd)
  &"both " distillTerm (distill_paren)? (atomic(" and " &"that ") <|> " and ") distill_prop : distill_prop
scoped syntax (name := dpBelongs)
  atomic(term:max (&" belongs " "to " <|> " in ")) term : distill_prop
scoped syntax (name := dpNotBelongs)
  atomic(term:max &" does " &"not " &"belong " "to ") term : distill_prop
scoped syntax (name := dpExistsIn)
  atomic(&"there " "exists ") (&"an " <|> &"some " <|> &"a ")? (&"element ")? ident (" ∈ " <|> " in ") term
  (&" such " &"that " distill_prop)? : distill_prop
scoped syntax (name := dpExistsBelongs)
  atomic(&"there " "exists ") (&"an " <|> &"some " <|> &"a ")? &"element " &"belonging " "to " term : distill_prop
scoped syntax (name := dpAndChain)
  atomic(distillTerm ", " distillTerm ", " "and ") distill_prop : distill_prop
scoped syntax (name := dpTerm) (priority := low) distillTerm (" holds")? : distill_prop

/-! ## 4. Justifications -/

scoped syntax (name := drBy)
  "by " ((&"the ")? &"definition " &"of ")? distill_phrase_word+ : distill_reason

/-! ## 5. Statement Lines & `distill theorem` Command -/

scoped syntax (name := dsLetType)
  "Let " distill_var_list &" be " (&"a " <|> &"an ")? distill_title_word+ distillPeriod : distill_stmt_line
scoped syntax (name := dsLetTyped)
  "Let " distill_var_list " : " term distillPeriod : distill_stmt_line
scoped syntax (name := dsSuppose)
  ("Suppose " <|> "Assume ") (&"that ")? distill_fact_list distillPeriod : distill_stmt_line
scoped syntax (name := dsThen)
  "Then " distill_prop distillPeriod : distill_stmt_line

scoped syntax (name := dncInfix)
  "notation " str (" with " &"precedence " num)? (" in " &"LaTeX " str)? : distill_notation_clause
scoped syntax (name := dncPrefix)
  &"prefix " "notation " str (" with " &"precedence " num)? (" in " &"LaTeX " str)? : distill_notation_clause
scoped syntax (name := dncPostfix)
  &"postfix " "notation " str (" with " &"precedence " num)? (" in " &"LaTeX " str)? : distill_notation_clause
scoped syntax (name := dncConst)
  &"symbol " str (" in " &"LaTeX " str)? : distill_notation_clause
scoped syntax (name := dncLatexOnly)
  &"LaTeX " str : distill_notation_clause

scoped syntax (name := ddbTerm) " := " term : distill_def_body
scoped syntax (name := ddbDefinedAs) &"Defined " &"as " term distillPeriod : distill_def_body
scoped syntax (name := ddbWhere) " where " (ident ident* " := " term)+ : distill_def_body
scoped syntax (name := ddbMatch) ("| " sepBy1(term, ", ") " => " term)+ : distill_def_body

scoped syntax (name := dfdField) withPosition(ident " : " (colGt term)) : distill_field_decl
scoped syntax (name := dcdCtor) "| " ident bracketedBinder* (" : " term)? distill_notation_clause* : distill_ctor_decl

scoped syntax (name := distillTheoremCmd)
  "distill " "theorem " distill_title_word+
  distill_stmt_line+
  "proof"
  Lean.Parser.Tactic.tacticSeq : command

scoped syntax (name := distillLemmaCmd)
  "distill " "lemma " distill_title_word+
  distill_stmt_line+
  "proof"
  Lean.Parser.Tactic.tacticSeq : command

scoped syntax (name := distillExampleCmd)
  "distill " "example"
  distill_stmt_line+
  "proof"
  Lean.Parser.Tactic.tacticSeq : command

scoped syntax (name := distillDefCmd)
  "distill " "def " distill_title_word+
  bracketedBinder*
  distill_stmt_line*
  distill_notation_clause*
  (" : " term)?
  distill_notation_clause*
  distill_def_body
  distill_notation_clause* : command

scoped syntax (name := distillStructureCmd)
  "distill " "structure " distill_title_word+
  bracketedBinder*
  distill_stmt_line*
  distill_notation_clause*
  " where " distill_field_decl+ : command

scoped syntax (name := distillInductiveCmd)
  "distill " "inductive " distill_title_word+
  bracketedBinder*
  distill_stmt_line*
  (" : " term)?
  (" where ")?
  distill_ctor_decl+ : command

/-! ## 6. Discourse & Justification Prefixes -/

scoped syntax (name := ddCaseHeader)
  distill_case_header : distill_discourse

scoped syntax (name := ddAdverb)
  distill_lead_adverb (", ")? : distill_discourse

scoped syntax (name := ddToShow)
  &"To " (&"show " <|> &"prove ") (distill_prop <|> distill_phrase_word+) (", ")? : distill_discourse

scoped syntax (name := ddByReason)
  atomic((&"By " <|> "by " <|> &"Using " <|> &"using " <|> &"Applying " <|> &"applying " <|> &"Unfolding " <|> &"unfolding ")
  notFollowedBy(&"reflexivity" <|> &"induction" <|> &"this "))
  ((&"the ")? &"definition " &"of ")? distill_phrase_word+ (", ")? : distill_discourse

/-! ## 7. Compositional Core Clauses -/

-- Typed / witness / element tails for `dcLetVar`
scoped syntax (name := dltTyped) " : " term : distill_let_tail
scoped syntax (name := dltAssign) (" = " <|> " := " <|> atomic(&" to " &"be ")) term : distill_let_tail
scoped syntax (name := dltWitness)
  atomic((&" be " (&"an " <|> &"any ")? (&"arbitrary " <|> &"any ")? (&"element ")?)?
    (&"such " &"that " <|> " with " <|> " where ")) distill_prop : distill_let_tail
scoped syntax (name := dltElement)
  &" be " (&"an " <|> &"any ")? (&"arbitrary " <|> &"any ")? &"element" (&" of " term)? : distill_let_tail

-- Assumption modifiers for `dcAssume`
scoped syntax (name := damFirst) &"first " : distill_assume_mod
scoped syntax (name := damForContra) atomic("for " &"contradiction ") : distill_assume_mod

-- (a) Introduce: `Let x ∈ C`, `Let x`, `Let x : T`, `Let x be an arbitrary element [of A]`
scoped syntax (name := dcLetMem)
  (&"Let " <|> &"let " <|> &"Take " <|> &"take " <|> &"Pick " <|> &"pick "
   <|> &"Fix " <|> &"fix " <|> &"Choose " <|> &"choose " <|> &"Consider " <|> &"consider ")
  (atomic(&"such " &"a " &"witness ") <|> ((&"an " <|> &"any ")? (&"arbitrary " <|> &"any ")? (&"element ")?))
  ident (" ∈ " <|> " in ") term : distill_clause

scoped syntax (name := dcLetVar)
  (&"Let " <|> &"let " <|> &"Take " <|> &"take " <|> &"Pick " <|> &"pick "
   <|> &"Fix " <|> &"fix " <|> &"Choose " <|> &"choose " <|> &"Consider " <|> &"consider ")
  ((&"an " <|> &"any ")? (&"arbitrary " <|> &"any ")? (&"element ")?)?
  ident (distill_let_tail)? : distill_clause

-- (b) Assume: `Suppose [first | for contradiction] [that] P` / `Assume [that] P`
scoped syntax (name := dcAssume)
  (&"Suppose " <|> &"suppose " <|> &"Assume " <|> &"assume ") (distill_assume_mod)? distill_adverb* (&"that ")?
  distill_prop : distill_clause

-- (c) Reduce goal / split: `It suffices to show [that] P`, `We show/prove/apply <target>`
scoped syntax (name := dcSuffices)
  (&"It " <|> &"it ") &"suffices " "to " (&"show " <|> &"prove " <|> &"establish ") (&"that ")?
  distill_prop (distill_paren)* : distill_clause

scoped syntax (name := dcSectionHeader)
  (atomic((&"We " <|> &"we ") distill_adverb* (&"show " <|> &"prove " <|> &"establish ") &"that ")
   <|> atomic((&"It " <|> &"it ") &"remains " "to " (&"show " <|> &"prove " <|> &"establish ") (&"that ")?))
  distill_prop (distill_paren)* : distill_clause

scoped syntax (name := dcSplitGoal)
  (&"We " <|> &"we ") distill_adverb* (&"show " <|> &"prove " <|> &"establish " <|> &"check " <|> &"apply " <|> &"consider ")
  (atomic(term " and " term) <|> distill_phrase_word+) : distill_clause

-- (d) Cases & conditional branches
scoped syntax (name := dcIfThen)
  (&"If " <|> "if ") (&"instead ")? distill_prop ", " ("then ")? distill_discourse* distill_subclause : distill_clause

scoped syntax (name := dcOtherwise)
  (&"Otherwise" <|> &"otherwise") (", ")? distill_subclause : distill_clause

-- Class E: `Either P, in which case ..., or Q, in which case ...`
scoped syntax (name := dcEitherCase)
  (&"Either " <|> &"either ") distill_prop ", " "in " &"which " &"case "
  distill_discourse* distill_subclause (distill_link distill_subclause)* ", "
  "or " distill_prop ", " "in " &"which " &"case "
  distill_discourse* distill_subclause (distill_link distill_subclause)* : distill_clause

-- (e) Local lemma application: `Applying this [inclusion/lemma/result] to (A, B) gives P`
scoped syntax (name := dcApplyLocal)
  (&"Applying " <|> &"applying ") (&"this " <|> &"the ")
  (&"inclusion " <|> &"lemma " <|> &"result " <|> &"fact " <|> &"claim ")?
  "to " (atomic("(" sepBy1(term, ", ") ")") <|> sepBy1(term, " and "))
  distill_link_word distill_adverb* distill_prop (distill_paren)* : distill_clause

-- (f) Justified forward claim: `Because/Since/From/Combining <facts>, [verb/link] <prop> [<reason>]`
scoped syntax (name := dcClaim)
  (&"Because " <|> &"because " <|> &"Since " <|> &"since " <|> &"As " <|> &"as "
   <|> atomic(&"Given " (&"that ")?) <|> atomic(&"given " (&"that ")?)
   <|> &"From " <|> &"from " <|> &"Combining " <|> &"combining "
   <|> atomic(&"Together " "with ") <|> atomic(&"together " "with "))
  notFollowedBy(ident &"was ")
  distill_fact_list (", ")?
  ((&"we " distill_adverb*
      (&"have " <|> &"get " <|> &"obtain " <|> &"conclude " <|> &"deduce " <|> &"know " <|> &"see " <|> &"find ") (&"that ")?)
   <|> (&"it " &"follows " distill_adverb* (&"that ")?)
   <|> ((&"this " <|> &"it ")? distill_link_word))?
  distill_adverb* distill_prop distill_adverb* (distill_reason)? (distill_paren)* : distill_clause

-- (g) Concluding / forward claim / local lemma statement
scoped syntax (name := dcSinceArb)
  (&"Since " <|> &"Because " <|> &"As " <|> atomic(&"Given " (&"that ")?)) ident &"was " &"arbitrary" ", "
  ("we " distill_adverb* (&"conclude " <|> &"have ") (&"that ")?)? distill_prop (distill_paren)* : distill_clause

scoped syntax (name := dcConclude)
  ((&"Then" <|> &"then" <|> &"Thus" <|> &"thus" <|> &"So" <|> &"so"
    <|> &"Hence" <|> &"hence" <|> &"Therefore" <|> &"therefore"
    <|> &"Consequently" <|> &"consequently"
    <|> ((&"Note " <|> &"note " <|> &"Notice " <|> &"notice " <|> &"Observe " <|> &"observe " <|> &"Recall " <|> &"recall " <|> &"Claim " <|> &"claim ") (&"that ")?)
    <|> (&"We " distill_adverb*
          (&"have " <|> &"conclude " <|> &"obtain " <|> &"get " <|> &"know " <|> &"see " <|> &"note " <|> &"observe ") (&"that ")?)
    <|> ("we " distill_adverb*
          (&"have " <|> &"conclude " <|> &"obtain " <|> &"get ") (&"that ")?)) (", ")?)
  distill_adverb* distill_prop distill_adverb* (distill_reason)? (distill_paren)* : distill_clause

-- (h) Induction, reflexivity, equational rewriting, and explicit case-split clauses
scoped syntax (name := dcInduction)
  (atomic(&"We " (&"proceed " <|> &"prove " &"this ")? "by ") <|> atomic(&"Proceed " "by ") <|> "By " <|> "by ")
  &"induction " &"on " ident : distill_clause

scoped syntax (name := dcReflexivity)
  (atomic((&"This " <|> &"this ") (&"holds " <|> &"follows ")? "by ") <|> "By " <|> "by ")
  &"reflexivity" : distill_clause

scoped syntax (name := dcRewrite)
  (&"Rewriting " <|> &"rewriting " <|> atomic(&"By " &"rewriting "))
  ("by " <|> "with " <|> &"using ") distill_phrase_word+ (", " distill_subclause)? : distill_clause

scoped syntax (name := dcCaseHeader)
  (atomic(&"Base " &"case") <|> atomic(&"Inductive " &"step")) (":")? : distill_clause

scoped syntax (name := dcDone)
  (&"We " <|> &"we ") &"are " &"done" : distill_clause

scoped syntax (name := dcCasesExist)
  (atomic(&"There " &"are " &"two " &"cases") <|> atomic(&"We " &"split " "into " &"cases")) : distill_clause

scoped syntax (name := dcContradiction)
  (&"Contradiction"
   <|> atomic((&"This " <|> &"this ") (&"is " <|> &"gives " <|> &"yields ") &"a " &"contradiction")
   <|> atomic((&"We " <|> &"we ") (&"have " <|> &"get " <|> &"obtain " <|> &"reach ") &"a " &"contradiction")
   <|> atomic((&"Therefore" <|> &"Thus" <|> &"Hence" <|> &"So") (", ")?
        ((&"we " (&"have " <|> &"get " <|> &"reach ") &"a ") <|> (&"this " &"is " &"a "))?
        &"contradiction"))
  (distill_reason)? : distill_clause

/-! ## 8. Subclauses & Shared Link Connectives -/

scoped syntax (name := dscClause) distill_clause : distill_subclause
-- Justified `(priority := low)`: structured clauses take precedence over a bare `term`.
scoped syntax (name := dscBareClaim) (priority := low)
  distill_adverb* distill_prop distill_adverb* (distill_reason)? (distill_paren)* : distill_subclause

scoped syntax (name := dlSemi) "; " distill_adverb* : distill_link
scoped syntax (name := dlColon) ": " distill_adverb* : distill_link
scoped syntax (name := dlConseq) atomic((", ")? distill_link_word distill_adverb*) : distill_link
scoped syntax (name := dlAnd)
  atomic((", ")? "and " (distill_link_word)? distill_adverb*) : distill_link

/-! ## 9. Compositional Sentence & Paragraph Entrypoint -/

/-- Single source of truth for leading tokens that begin an English proof sentence. -/
private def distillLeadWords : Array String := #[
  "Certainly", "Clearly", "Immediately", "Again", "Directly", "Automatically", "Evidently",
  "Obviously", "Indeed", "Likewise", "Similarly", "Symmetrically", "Moreover", "Also",
  "Furthermore", "However", "Here", "Now", "Next", "Finally", "First", "Second", "Third",
  "Unconditionally", "Trivially", "Plainly", "Simply", "Naturally", "Precisely", "Equivalently",
  "Conversely", "In", "For", "Case", "Base", "Inductive", "To", "By", "by", "Using", "using",
  "Applying", "applying", "Unfolding", "unfolding",
  "Let", "let", "Take", "take", "Pick", "pick", "Fix", "fix", "Choose", "choose", "Consider", "consider",
  "Suppose", "suppose", "Assume", "assume", "We", "we", "It", "it",
  "If", "Otherwise", "otherwise", "Either", "either",
  "Since", "since", "Because", "because", "As", "as", "Given", "given", "From", "from",
  "Combining", "combining", "Together", "together",
  "Then", "then", "Thus", "thus", "So", "so", "Hence", "hence", "Therefore", "therefore",
  "Consequently", "consequently", "Note", "note", "Notice", "notice", "Observe", "observe",
  "Recall", "recall", "Claim", "claim", "This", "this", "Contradiction", "Proceed",
  "Rewriting", "rewriting", "There"
]

/-- Zero-width guard succeeding when the next non-whitespace token is a Distill English lead word
or a direction marker `(⇒)` / `(⇐)`. Replaces 4 duplicated 15-line `lookahead(...)` lists. -/
def distillLeadGuardFn : ParserFn := fun c s => Id.run do
  let input := c.inputString
  let mut p := s.pos
  while p < c.endPos do
    let ch := String.Pos.Raw.get input p
    if ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' then p := String.Pos.Raw.next input p
    else break
  if p ≥ c.endPos then return s.mkUnexpectedError "end of input"
  let ch := String.Pos.Raw.get input p
  if ch == '(' then
    let p1 := String.Pos.Raw.next input p
    if p1 < c.endPos then
      let c1 := String.Pos.Raw.get input p1
      if c1 == '⇒' || c1 == '⇐' then return s
    return s.mkUnexpectedError "not a Distill direction marker"
  let mut wEnd := p
  while wEnd < c.endPos do
    let c' := String.Pos.Raw.get input wEnd
    if c'.isAlphanum || c' == '_' then wEnd := String.Pos.Raw.next input wEnd else break
  let w := String.Pos.Raw.extract input p wEnd
  if distillLeadWords.contains w then s
  else s.mkUnexpectedError s!"unexpected token '{w}'"

def distillLeadGuard : Parser where
  fn := distillLeadGuardFn
  info := { firstTokens := .unknown }

@[combinator_parenthesizer distillLeadGuard]
def distillLeadGuard.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter distillLeadGuard]
def distillLeadGuard.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

scoped syntax (name := dsbPrefixed)
  distill_discourse+ distill_subclause (distill_link distill_subclause)* : distill_sent_body

scoped syntax (name := dsbPlain)
  distill_clause (distill_link distill_subclause)* : distill_sent_body

/-- Sentence-level parse recovery node carrying the formatted parse error message. -/
scoped syntax (name := dsbError) str : distill_sent_body

/-- Succeed (consuming nothing) when the current line contains a sentence-ending `.` after at
least one non-whitespace token and does not begin a top-level Lean command. -/
def sameLineSentenceGuardFn : ParserFn := fun c s => Id.run do
  let input := c.inputString
  let mut p := s.pos
  while p < c.endPos do
    let ch := String.Pos.Raw.get input p
    if ch == ' ' || ch == '\t' then p := String.Pos.Raw.next input p else break
  if p ≥ c.endPos then s.mkUnexpectedError "end of input"
  else
    let firstCh := String.Pos.Raw.get input p
    if !(firstCh.isAlpha || firstCh == '(') then s.mkUnexpectedError "not a same-line sentence"
    else
      let mut wEnd := p
      while wEnd < c.endPos do
        let ch := String.Pos.Raw.get input wEnd
        if ch.isAlphanum || ch == '_' then wEnd := String.Pos.Raw.next input wEnd else break
      let fw := String.Pos.Raw.extract input p wEnd
      let leanKeywords : Array String := #[
        "theorem", "lemma", "example", "def", "private", "protected", "partial",
        "noncomputable", "inductive", "structure", "class", "instance", "namespace",
        "section", "end", "open", "import", "scoped", "syntax", "macro", "elab",
        "attribute", "set_option", "distill", "where", "with", "exact", "apply",
        "intro", "intros", "cases", "induction", "simp", "rw", "rfl", "have", "show",
        "constructor", "rcases", "obtain", "refine", "sorry", "grind", "omega", "decide"
      ]
      if leanKeywords.contains fw || ((fw == "Remark" || fw == "Note") && wEnd < c.endPos && String.Pos.Raw.get input wEnd == ':') then s.mkUnexpectedError "lean keyword or remark"
      else
        let mut lineEnd := p
        while lineEnd < c.endPos do
          let ch := String.Pos.Raw.get input lineEnd
          if ch == '\n' || ch == '\r' then break
          lineEnd := String.Pos.Raw.next input lineEnd
        let dotPos := findSentenceDotPos input p lineEnd
        if dotPos < lineEnd && dotPos > p then s
        else s.mkUnexpectedError "no sentence period on line"

def sameLineSentenceGuard : Parser where
  fn := sameLineSentenceGuardFn
  info := { firstTokens := .unknown }

@[combinator_parenthesizer sameLineSentenceGuard]
def sameLineSentenceGuard.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter sameLineSentenceGuard]
def sameLineSentenceGuard.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

def distillSentBody : Parser where
  fn := untilSentenceDotFn (categoryParser `distill_sent_body 0).fn
  info := { firstTokens := .unknown }

@[combinator_parenthesizer distillSentBody]
def distillSentBody.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter distillSentBody]
def distillSentBody.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

scoped syntax (name := dsSentence)
  (sameLineSentenceGuard <|> distillLeadGuard) distillSentBody distillPeriod : distill_sentence

-- Justified `(priority := low)` so standard Lean tactics (`let`, `have`, `if`, `by`, etc.)
-- always take precedence over English proof sentences/paragraphs.
/-- Match an explicit `Remark: ...` or `Note: ...` commentary line inside a proof. -/
def distillRemarkLineFn : ParserFn := fun c s => Id.run do
  let input := c.inputString
  let pos := s.pos
  let p7 : String.Pos.Raw := ⟨min (pos.byteIdx + 7) c.endPos.byteIdx⟩
  let p5 : String.Pos.Raw := ⟨min (pos.byteIdx + 5) c.endPos.byteIdx⟩
  let pref := if String.Pos.Raw.extract input pos p7 == "Remark:" then 7 else if String.Pos.Raw.extract input pos p5 == "Note:" then 5 else 0
  if pref == 0 then return s.mkUnexpectedError "expected 'Remark:' or 'Note:'"
  let mut endPos : String.Pos.Raw := ⟨pos.byteIdx + pref⟩
  while endPos < c.endPos do
    let ch := String.Pos.Raw.get input endPos
    if ch == '\n' || ch == '\r' then break
    endPos := String.Pos.Raw.next input endPos
  let raw := String.Pos.Raw.extract input pos endPos
  let s := s.setPos endPos
  let s := whitespace c s
  let trailing := Substring.Raw.mk input endPos s.pos
  let lead := Substring.Raw.mk input pos pos
  return s.pushSyntax (Syntax.atom (.original lead pos trailing endPos) raw)

def distillRemarkLine : Parser where
  fn := distillRemarkLineFn
  info := { firstTokens := .unknown }

@[combinator_parenthesizer distillRemarkLine]
def distillRemarkLine.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter distillRemarkLine]
def distillRemarkLine.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

scoped syntax (name := dtRemark) distillRemarkLine : tactic

scoped syntax (name := dtSentence) (priority := low)
  distillLeadGuard distillSentBody distillPeriod distill_sentence* : tactic

end Distill.English
