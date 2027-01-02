import Lean
import Distill.Core.Registry
import Distill.English.Grammar
import Distill.English.Unread

/-!
# Distill English Syntax & Line/Block Framing Parser Boundary

Defines Lean-native syntax categories for controlled mathematical English statements and
proof steps, separated from Lean's tactic parser by an explicit **line/block framing boundary**:

1. `distillProofBlock` frames each proof line or multi-line block first (respecting indentation,
   delimiter depth, comments, `·` bullets, `with`/`|` branches, and indented sections).
2. Each framed unit is dispatched cleanly:
   - `Remark:` / `Note:` → `dtRemark`
   - Lean's `tacticSeq1Indented` on the bounded slice (with **zero** Distill parsers competing
     inside Lean's `tactic` category and **zero** tactic priority tricks)
   - Distill's English sentence parser (`distill_sent_body` + `.`) on the bounded slice
   - Otherwise → `dtUnparseableLine` carrying `dsbError` with what `explainUnread` says about it
     (uniformly handling every unparseable line, including leading `;` and `|`).
-/

namespace Distill.English

open Lean Parser
open Distill.Core (englishWord englishTitleWord englishDefTitleWord englishDefinedWord writtenForm)

/-! ## 1. Syntax Categories -/

/-- Formulas that mean on paper something else than in Lean. The reader of sentences makes them from Lean's, in a formula. Nobody can write them, so
they have a category of their own, and they are printed as the author wrote them. -/
declare_syntax_cat distill_on_paper
declare_syntax_cat distill_title_word (behavior := both)
declare_syntax_cat distill_phrase_word (behavior := both)
declare_syntax_cat distill_var_list
declare_syntax_cat distill_fact_list (behavior := both)
declare_syntax_cat distill_assumptions (behavior := both)
declare_syntax_cat distill_prop (behavior := both)
declare_syntax_cat distill_reason
declare_syntax_cat distill_stmt_line (behavior := both)
declare_syntax_cat distill_claim_line
/-- "f : ℤ → ℤ by f(n) = n + 1", with the words before it -/
declare_syntax_cat distill_function (behavior := both)
declare_syntax_cat distill_notation_clause (behavior := both)
declare_syntax_cat distill_def_body (behavior := both)
declare_syntax_cat distill_defined_word (behavior := both)
declare_syntax_cat distill_field_decl
declare_syntax_cat distill_ctor_decl

declare_syntax_cat distill_adverb (behavior := both)
declare_syntax_cat distill_lead_adverb (behavior := both)
declare_syntax_cat distill_link_word (behavior := both)
declare_syntax_cat distill_case_header (behavior := both)
declare_syntax_cat distill_paren (behavior := both)
declare_syntax_cat distill_discourse (behavior := both)
declare_syntax_cat distill_clause (behavior := symbol)
declare_syntax_cat distill_subclause (behavior := both)
declare_syntax_cat distill_link (behavior := both)
declare_syntax_cat distill_sent_body (behavior := both)
declare_syntax_cat distill_sentence (behavior := both)
declare_syntax_cat distill_proof_step

/-! ## 2. Sentence Period & English Term Boundary Helpers -/

/-- Whether `stx` stands for something that was left out. -/
private partial def isBlank : Syntax → Bool
  | .node _ _ args => args.all isBlank
  | _ => false

/-- Strip a rightmost `Lean.Parser.Term.completion #[inner, dotAtom]` node (produced when Lean's
`term` parser consumes a sentence-final `.` right after an identifier or projection), or the `.`
of a number that ends a sentence, which Lean reads as the decimal `5.`. -/
partial def stripRightmostCompletion (stx : Syntax) : Option (Syntax × Syntax) :=
  match stx with
  | .node _ `Lean.Parser.Term.completion #[inner, dotAtom] => some (inner, dotAtom)
  | .node info `scientific #[.atom atomInfo val] =>
    if !val.endsWith "." then none else
      let digits := (val.dropEnd 1).toString
      let (digitsInfo, dotInfo) := match atomInfo with
        | .original lead pos trail stop =>
          let dot := pos + digits
          let gap := { trail with startPos := dot, stopPos := dot }
          (SourceInfo.original lead pos gap dot, SourceInfo.original gap dot trail stop)
        | _ => (atomInfo, atomInfo)
      some (.node info `num #[.atom digitsInfo digits], .atom dotInfo ".")
  | .node info `choice args =>
    let results := args.map stripRightmostCompletion
    if results.any (·.isSome) then
      let dotAtom := (results.findSome? id).get!.2
      let cleaned := args.zipWith (fun a r => match r with | some (c, _) => c | none => a) results
      some (.node info `choice cleaned, dotAtom)
    else none
  | .node info kind args =>
    let rec go : Nat → Option (Syntax × Syntax)
      | 0 => none
      | k + 1 =>
        if isBlank args[k]! then go k else
          (stripRightmostCompletion args[k]!).map fun (cleanChild, dotAtom) =>
            (.node info kind (args.set! k cleanChild), dotAtom)
    go args.size
  | _ => none

/-- Custom parser for sentence-final `.` that handles periods eagerly consumed into
`Lean.Parser.Term.completion` at the end of a preceding `term`. -/
def distillPeriodFn : ParserFn := fun c s =>
  let sDot := symbolFn "." c s
  if !sDot.hasError then sDot
  else
    let rec popAndUnwrap : Nat → SyntaxStack → List Syntax → Option (SyntaxStack × Syntax)
      | 0, _, _ => none
      | fuel + 1, st, saved =>
        if st.isEmpty then none
        else
          let top := st.back
          let st' := st.pop
          if isBlank top then popAndUnwrap fuel st' (top :: saved) else
            match stripRightmostCompletion top with
            | some (clean, dotAtom) =>
              some ((clean :: saved).foldl (init := st') (·.push ·), dotAtom)
            | none => none
    match popAndUnwrap 4 s.stxStack [] with
    | some (st'', dotAtom) => { s with stxStack := st'' }.pushSyntax dotAtom
    | none => sDot

def distillPeriod : Parser where
  fn := distillPeriodFn
  info := { firstTokens := .tokens ["."] }

@[combinator_parenthesizer distillPeriod]
def distillPeriod.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter distillPeriod]
def distillPeriod.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- Textbook function-application notation `P(x)` (no space before `(`) inside `Distill.English`. -/
scoped syntax:max (name := fnAppNoSpace) ident noWs "(" term,* ")" : term
/-- `(g ∘ f)(a)` is `g ∘ f` applied to `a`, and `(k + 1)(k + 2)` is a product. The type of the first part
says which. -/
scoped syntax:max (name := juxtaposed) "(" term ")" noWs "(" term,+ ")" : term
/-- `f⁻¹(B)` is the set of what `f` takes into `B`, and for numbers it is a product. The type says which. -/
scoped syntax:max (name := inverseAt) atomic(ident noWs "⁻¹" noWs "(") term ")" : term
@[inherit_doc inverseAt] scoped syntax:max (name := parenInverseAt) atomic("(" term ")" noWs "⁻¹" noWs "(") term ")" : term
/-- `2k` and `2(k + 1)` are products, and `2k^2` is `2 * k^2`. -/
scoped syntax:70 (name := numeralTimes) num noWs notFollowedBy(num) term:71 : term
/-- The letter with `_` in `a_{n + 1}`, in a sentence. In Lean, that is a name, and the brace after it is a set. -/
def beforeIndexParser : Lean.Parser.Parser where
  fn := fun c s =>
    let start := s.stackSize
    let s := identFn c s
    if s.hasError || s.stackSize == start then s else
      if c.options.getBool `distill.inSentence && s.pos.get c.inputString == '{' && ((s.pos.prev c.inputString).get c.inputString == '_') then s else s.mkUnexpectedErrorAt "a letter with an index is expected here" s.pos
  info := ident.info
@[combinator_formatter beforeIndexParser] def beforeIndexParser.formatter := ident.formatter
@[combinator_parenthesizer beforeIndexParser] def beforeIndexParser.parenthesizer := ident.parenthesizer
scoped syntax:max (name := valueAt) beforeIndexParser "{" term "}" : term

/-- `n^2k` and `a_n^2b_n`, to ask what is meant. -/
scoped syntax:70 (name := powerTimes) term:76 "^" num noWs notFollowedBy(num) term:71 : term
/-- "a | b" with the sign that is on a keyboard, with the precedence of `a ∣ b`. The reader of sentences makes that from it, and in Lean the bar
is for other things. -/
scoped syntax:50 (name := dividesBar) term:51 atomic(barDividesParser " | " notFollowedBy("|") term:51) : term
/-- `A × B` in a sentence, which holds its sides more tightly than `∩` and `⊆` do. See `tokensOnPaper` in the grammar. -/
scoped syntax:72 (name := timesOnPaper) term:73 atomic(inSentenceParser " \u0091 ") term:72 : term
/-- `A ∖ B` in a sentence, with the sign of a textbook for `\`. See `tokensOnPaper`. -/
scoped syntax:70 (name := minusOnPaper) term:71 atomic(inSentenceParser " \ue05c ") term:71 : term
macro_rules
  | `(numeralTimes| $n:num$x:term) => `($n * $x)
/-- `(ak)j` is a product, and `(k + 1)j^2` is `(k + 1) * j^2`. -/
scoped syntax:70 (name := parenTimes) "(" term ")" noWs ident ("^" term:75)? : term
/-- The exponent `n` of `x ^ n`. For an integer `n`, Lean has the power for the natural number that `n` is, if no other power is known for such an `x`. Whether `n`
can be negative is asked like whether `n - 1` can: see `Informalize/Differences.lean`. -/
syntax:max (name := exponentOf) "distill_exponent% " term:max term:max : term
scoped macro_rules
  | `($x ^ $n) => if n.raw.isNatLit?.isSome || n.raw.isOfKind ``exponentOf || n.raw[1].isOfKind ``exponentOf then Macro.throwUnsupported else `($x ^ (distill_exponent% ($x) ($n)))
/-- `n ∣ a`, for numbers of any two kinds -/
syntax:max (name := dividesAny) "distill_divides% " term:max term:max : term
scoped macro_rules
  | `($a ∣ $b) => `(distill_divides% ($a) ($b))
/-- `ak^2` and `a(k + 1)^2`, where the exponent belongs to the last factor. The reader of sentences makes these from
`x ^ n`. -/
syntax:75 (name := paperPower) term:75 "^" term:75 : distill_on_paper
/-- `A × B`, for sets or for types -/
syntax:35 (name := paperProduct) term:36 " × " term:35 : distill_on_paper

/-- A formula up to one of these words: `7` in "7 to both sides". -/
private partial def formulaUpToFn (words : List String) : ParserFn := fun c s =>
  let input := c.inputString
  let rec find (p : String.Pos.Raw) (depth : Nat) : String.Pos.Raw :=
    if !(p < c.endPos) then c.endPos else
    let ch := p.get input
    let next := p.next input
    if "([{⟨".contains ch then find next (depth + 1)
    else if ")]}⟩".contains ch then if depth == 0 then p else find next (depth - 1)
    else if depth == 0 && (ch == ',' || (ch == ' ' && words.any fun w => next.extract input (next + w) == w)) then p
    else find next depth
  let stop := find s.pos 0
  if h : stop ≤ c.endPos then
    let read := runWithin c s (categoryParser `term 0).fn s.pos stop h
    if read.hasError || read.pos < stop || read.stxStack.size != 1 then s.mkError "a formula"
    else whitespace c { s with pos := read.pos, stxStack := s.stxStack.push read.stxStack.back }
  else s.mkError "a formula"

/-- See `formulaUpToFn`. -/
def operandParser : Parser where
  fn := formulaUpToFn ["to ", "from ", "on ", "gives ", "yields ", "we ", "and "]
  info := { firstTokens := .unknown }

/-- What is as small as possible: `a + b + c` in "with a + b + c minimal" and "such that a + b + c is as small as possible". -/
def measureParser : Parser where
  fn := formulaUpToFn ["minimal", "smallest", "least", "as small ", "is "]
  info := { firstTokens := .unknown }

@[combinator_parenthesizer measureParser]
def measureParser.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter measureParser]
def measureParser.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

@[combinator_parenthesizer operandParser]
def operandParser.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter operandParser]
def operandParser.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

/-! ## 3. Sentences That Cannot Be Read -/

private def mkParseErrorNode (startPos stopPos : String.Pos.Raw) (msg : String)
    (leading : Substring.Raw := "".toRawSubstring)
    (trailing : Substring.Raw := "".toRawSubstring) : Syntax :=
  let info := SourceInfo.original leading startPos trailing stopPos
  Syntax.node info `Distill.English.dsbError #[Syntax.mkStrLit msg (info := info)]

/-! ## 4. Controlled English Surface Grammar (Supported Set Only) -/

scoped syntax (name := dtwWord)
  (atomic(ident notFollowedBy(noWs "-")) <|> englishDefTitleWord) : distill_title_word

scoped syntax (name := dpwWord)
  (atomic(ident notFollowedBy(noWs "-")) <|> englishWord) : distill_phrase_word

scoped syntax (name := daWord)
  (&"certainly" <|> &"clearly" <|> &"immediately" <|> &"again" <|> &"directly"
   <|> &"automatically" <|> &"evidently" <|> &"obviously" <|> &"indeed"
   <|> &"likewise" <|> &"similarly" <|> &"symmetrically" <|> &"moreover"
   <|> &"also" <|> &"furthermore" <|> &"however" <|> &"here" <|> &"now"
   <|> &"next" <|> &"finally" <|> &"first" <|> &"second" <|> &"third"
   <|> &"unconditionally" <|> &"trivially" <|> &"plainly" <|> &"simply"
   <|> &"naturally" <|> &"precisely" <|> &"equivalently" <|> &"conversely"
   <|> &"must" <|> &"still" <|> &"already" <|> &"again" <|> &"easily" <|> &"readily" <|> &"always"
   <|> atomic(&"in " &"particular") <|> atomic(&"as " &"well")
   <|> atomic(&"in " (&"both " <|> &"either " <|> &"each " <|> &"all " <|> &"any " <|> &"every ") (&"cases" <|> &"case") (", ")?)
   <|> atomic(&"either " &"way") <|> atomic(&"in " &"the " &"same " &"way") <|> atomic(&"in " &"fact")
   <|> atomic(&"by " &"the " &"same " (&"argument" <|> &"reasoning"))) : distill_adverb

scoped syntax (name := dlaWord)
  (&"Certainly" <|> &"Clearly" <|> &"Immediately" <|> &"Again" <|> &"Directly"
   <|> &"Automatically" <|> &"Evidently" <|> &"Obviously" <|> &"Indeed"
   <|> &"Likewise" <|> &"Similarly" <|> &"Symmetrically" <|> &"Moreover"
   <|> &"Also" <|> &"But" <|> &"Furthermore" <|> &"However" <|> &"Here" <|> &"Now"
   <|> &"Next" <|> &"Finally" <|> &"First" <|> &"Second" <|> &"Third"
   <|> &"Unconditionally" <|> &"Trivially" <|> &"Plainly" <|> &"Simply"
   <|> &"Naturally" <|> &"Precisely" <|> &"Equivalently"
   <|> atomic(&"In " &"particular")
   <|> atomic(&"In " (&"both " <|> &"either " <|> &"each " <|> &"all " <|> &"any " <|> &"every ") (&"cases" <|> &"case"))
   <|> atomic(&"Either " &"way") <|> atomic(&"In " &"the " &"same " &"way") <|> atomic(&"In " &"fact")
   <|> atomic(&"By " &"the " &"same " (&"argument" <|> &"reasoning"))) : distill_lead_adverb

scoped syntax (name := dlwSimple)
  (&"so" <|> &"hence" <|> &"thus" <|> &"therefore" <|> &"whence" <|> &"consequently"
   <|> &"gives" <|> &"yields" <|> &"implies" <|> &"proves" <|> &"shows"
   <|> &"giving" <|> &"yielding" <|> &"proving" <|> &"showing") : distill_link_word

scoped syntax (name := dlwWhich)
  atomic(&"which "
    (&"means" <|> &"gives" <|> &"yields" <|> &"implies" <|> &"shows"
     <|> &"proves" <|> &"establishes")
    (&" that")?) : distill_link_word

scoped syntax (name := dlwFromWhich)
  atomic("from " &"which "
    ((&"we " distill_adverb*
      (&"have" <|> &"get" <|> &"obtain" <|> &"conclude" <|> &"deduce" <|> &"see"))
    <|> (&"it " &"follows")) (&" that")?) : distill_link_word

scoped syntax (name := dchIffDir)
  atomic("(" ("⇒" <|> "⇐" <|> " ⊆ " <|> " ⊇ " <|> " → " <|> " ← ") ")") (":")? : distill_case_header

scoped syntax (name := dchDir)
  atomic("For " &"the "
    (&"forward " <|> &"reverse " <|> &"opposite " <|> &"first " <|> &"second " <|> &"other ")
    (&"inclusion" <|> &"direction" <|> &"implication" <|> &"case")
    (":" <|> ", ")) : distill_case_header

scoped syntax (name := dchConverse)
  atomic((&"For " &"the " (&"converse" <|> &"second" <|> &"first")) <|> &"Conversely")
    (":" <|> ", ") : distill_case_header

/-- "For uniqueness, …", "Existence: …": which part of "there is exactly one" this is. -/
scoped syntax (name := dchUnique)
  (atomic((&"For " <|> (&"To " (&"show " <|> &"prove "))) (&"the ")? (&"existence" <|> &"uniqueness") (":" <|> ", "))
    <|> atomic((&"Existence" <|> &"Uniqueness") ":")) : distill_case_header

scoped syntax (name := dparenReason) atomic("(" distill_reason ")") : distill_paren
/-- "(by monotonicity, since a ≤ b)" -/
scoped syntax (name := dparenReasonSince)
  atomic("(" distill_reason ", " (&"since " <|> &"because " <|> &"as ") distill_fact_list ")") : distill_paren
scoped syntax (name := dparenSince)
  atomic("(" (&"since " <|> &"because " <|> &"as ") distill_fact_list ")") : distill_paren
scoped syntax (name := dparenLink)
  atomic("(" distill_link_word distill_adverb* distill_subclause ")") : distill_paren
scoped syntax (name := dparenWhich)
  atomic("(" &"which " ((&"is " (&"assumed" <|> &"given" <|> &"immediate"))
    <|> (&"holds" (distill_reason)?)
    <|> (&"follows " "from " distill_fact_list)) ")") : distill_paren
scoped syntax (name := dparenClause) atomic("(" distill_clause ")") : distill_paren

-- Variable & fact lists
scoped syntax (name := dvlMore)
  ident (atomic(", " "and ") <|> " and "
    <|> atomic(", " lookahead(ident (", " <|> " and " <|> " : " <|> " ∈ " <|> &" be "))))
  distill_var_list : distill_var_list
scoped syntax (name := dvlSingle) ident : distill_var_list

/-- "P, Q, and R", "P with Q" -/
scoped syntax (name := dflFacts) factsParser (" with " factsParser)* : distill_fact_list
/-- The same after "Suppose that", where nothing follows them: "x, y ∈ ℤ" is one of them. -/
scoped syntax (name := dflAssumptions) propositionParser (" with " propositionParser)* : distill_assumptions

/-- A proposition: see `Distill.English.Grammar`. -/
scoped syntax (name := dpProposition) propositionParser : distill_prop

-- Justifications
scoped syntax (name := drBy)
  atomic((", ")? "by ") atomic((&"the ")? &"definition " &"of ")? distill_phrase_word+ : distill_reason

-- Discourse prefixes
/-- "Letting b = a + 1, …" gives a name to something for what comes after it. -/
scoped syntax (name := ddLetting)
  (&"Letting " <|> &"letting " <|> &"Setting " <|> &"setting ")
  sepBy1(atomic(ident " = " formulaParser), ", ", (atomic(", " &"and ") <|> ", " <|> " and ")) (", ")? : distill_discourse
/-- "Modulo 3, 2a^2 = c^2" and "Modulo 3 we get …": equations after it are congruences. -/
scoped syntax (name := ddModulo)
  atomic((atomic((&"Working " <|> (&"Reducing " (&"the " &"equation ")?) <|> &"working " <|> &"reducing " <|> &"Taken " <|> (&"Looking " &"at " &"this ")) (&"modulo " <|> &"mod ")) <|> &"Modulo " <|> &"modulo " <|> &"Mod ")
    formulaParser) (", ")? (atomic((&"gives " <|> &"yields " <|> &"implies " <|> &"shows ") (&"that ")?))? : distill_discourse
scoped syntax (name := ddCaseHeader) distill_case_header : distill_discourse
/-- "Otherwise, …" and "If not, …" after "If P, then …" -/
scoped syntax (name := ddOtherwise)
  atomic((&"Otherwise" <|> atomic(&"If " &"not") <|> atomic(&"In " &"the " &"other " &"case")) (", ")?) (&"then ")? : distill_discourse
scoped syntax (name := ddAdverb) distill_lead_adverb (", ")? : distill_discourse
/-- "Multiplying out, a * b = …": what the writer did to get what comes next. -/
scoped syntax (name := ddAlgebra)
  atomic((&"Simplifying" <|> &"Rearranging" <|> (&"Expanding" (&" the " &"product")?) <|> &"Factoring" <|> (&"Multiplying" (&" out")?)
    <|> &"Substituting" <|> &"Combining" <|> &"Adding" <|> &"Subtracting") ", ") : distill_discourse
scoped syntax (name := ddToShow)
  &"To " (&"show " <|> &"prove " <|> &"see " <|> &"verify " <|> &"check ")
    (atomic((&"that ")? distill_prop) <|> distill_phrase_word+) (", ")?
  : distill_discourse
/-- "By definition a ∣ b": the reason has no name after it. -/
scoped syntax (name := ddByDefinition)
  atomic((&"By " <|> "by ") &"definition" notFollowedBy(&"of " <|> &"and ")) (", ")? : distill_discourse
/-- "Symmetric: …" begins the proof of one part of what is to be shown. -/
scoped syntax (name := ddPart)
  notFollowedBy(&"Existence" <|> &"Uniqueness" <|> &"Conversely" <|> &"Hence" <|> &"Thus" <|> &"So" <|> &"Therefore" <|> &"Consequently")
  atomic(ident ": ") : distill_discourse
/-- "Then by the definition of odd, …": the reason has a sentence of its own after this. -/
scoped syntax (name := ddLinked)
  atomic((&"Then" <|> &"So" <|> &"Hence" <|> &"Thus" <|> &"Therefore" <|> &"Consequently" <|> &"then" <|> &"so" <|> &"hence" <|> &"thus") (", ")?
    lookahead((&"by " notFollowedBy(&"way ")) <|> &"using ")) : distill_discourse
scoped syntax (name := ddByReason)
  atomic(
    (atomic(&"By " notFollowedBy(&"way ")) <|> "by " <|> &"Using " <|> &"using " <|> &"Applying " <|> &"applying "
     <|> &"Unfolding " <|> &"unfolding ")
    notFollowedBy(
      atomic(&"definition" notFollowedBy(&"of " <|> &"and ")) <|> atomic(&"reflexivity" notFollowedBy(&"of ")) <|> &"induction" <|> &"this " <|> &"contradiction"
      <|> &"cases" <|> &"case " <|> &"rewriting" <|> atomic(&"symmetry" (", ")? &"we " (&"may " <|> &"can ") (&"assume " <|> &"suppose "))
      -- "Applying f to both sides" is `Distill.English.dcBothSides`.
      <|> atomic(operandParser &"to " (&"both " <|> &"each "))))
  atomic((&"the ")? &"definition " &"of ")? distill_phrase_word+ (", ")? : distill_discourse

/-- The part of an induction that a sentence is about: "For the base case, f 0 = 0." -/
scoped syntax (name := ddInductionCase)
  atomic(&"For " &"the " lookahead(&"base " <|> &"inductive " <|> &"induction ") distill_clause ", ")
  : distill_discourse

/-- What `Case 1: Suppose P.` and `Case 1. Suppose P.` do without steps that are indented under them. Nobody
writes this: it stands for either of them. -/
scoped syntax (name := dcOpenCase) "__distill_case__ " distill_prop : distill_clause
/-- What "If P, …" does before the rest of the sentence. -/
scoped syntax (name := dcSuppose) "__distill_suppose__ " distill_prop : distill_clause
/-- "Case 1." before the sentence that says what is supposed. -/
scoped syntax (name := dcCaseNumber) &"Case " num : distill_clause

-- The clauses themselves are in `Distill.English.Wordings`.

-- Subclauses, linkers, and sentences
scoped syntax (name := dscClause) distill_clause : distill_subclause
scoped syntax (name := dscBareClaim) (priority := low)
  notFollowedBy(&"Contradiction")
  distill_adverb* distill_prop distill_adverb*
  (distill_reason)? (distill_paren)* (atomic((", ")? (&"since " <|> &"because ")) distill_fact_list)? : distill_subclause
/-- "Let a be an even integer and b an odd integer": the second part is introduced too. -/
scoped syntax (name := dscObjects)
  atomic(variablesParser (&"be ")? (&"an " <|> &"a ")) descriptionParser : distill_subclause
/-- Something said of the last subject: "…, which is even" and "… and is therefore odd". -/
scoped syntax (name := dscPredicate)
  atomic((&"which ")? predicateParser) distill_adverb* (distill_reason)? (distill_paren)* : distill_subclause

/-- A name for something in the claim before it: "… = 2 * c + 1 where c = a + b". -/
scoped syntax (name := dlWhere) atomic((", ")? lookahead(&"where ")) : distill_link
scoped syntax (name := dlSemi) "; " distill_adverb* : distill_link
scoped syntax (name := dlColon) ": " distill_adverb* : distill_link
scoped syntax (name := dlConseq) atomic((", ")? distill_link_word distill_adverb*) : distill_link
/-- A remark on the claim before it: "x ∈ A, a contradiction" or "x ∈ A, as required". -/
scoped syntax (name := dlRemark)
  atomic(", " lookahead((&"a " &"contradiction") <|> &"contradiction" <|> &"contradicting" <|> &"as "
    <|> &"which " <|> &"say " <|> atomic(&"this " (&"contradicts" <|> &"is "))
    <|> atomic(&"then " &"this " (&"contradicts" <|> &"is "))
    <|> atomic((&"then ")? &"we " (&"would ")? (&"have " <|> &"get ") &"a " &"contradiction")) (&"then ")?)
  : distill_link
/-- "a = b = c is even": a calculation that goes on with what is said of its value. -/
scoped syntax (name := dlIs) lookahead(&"is ") : distill_link
/-- "n ∣ b - a, that is, b ≡ a (mod n)": the same in other words. -/
scoped syntax (name := dlThatIs) atomic(", " ((&"that " &"is") <|> (&"in " &"other " &"words")) ", ") : distill_link
/-- "3 is a counterexample, because 3 is not even": the reason is a claim of its own. -/
scoped syntax (name := dlBecause) atomic((", ")? (&"since " <|> &"because ")) distill_adverb* : distill_link
scoped syntax (name := dlAnd)
  atomic((", ")? "and " (distill_link_word)? distill_adverb*) : distill_link

scoped syntax (name := dsbPrefixed)
  distill_discourse+ distill_subclause (distill_link distill_subclause)* : distill_sent_body
scoped syntax (name := dsbPlain)
  distill_clause (distill_link distill_subclause)* : distill_sent_body
/-- "If n is even, write n = 2k" and "For n = 1 we may take …": suppose `P`, and then do something. "If P, then Q" is a claim. -/
scoped syntax (name := dsbIfThen)
  distill_discourse* (&"If " <|> &"if " <|> atomic(&"For " lookahead(ident " = "))) conditionParser (", ")? (&"then ")? distill_clause (distill_link distill_subclause)* : distill_sent_body
scoped syntax (name := dsbError) str : distill_sent_body
/-- "5^0 - 1 = 0, so 4 divides 5^0 - 1", right below "Base case:". Everywhere else a sentence does not begin with a formula. -/
declare_syntax_cat distill_under_heading
scoped syntax (name := underHeading) distill_subclause (distill_link distill_subclause)* : distill_under_heading
scoped syntax (name := dsSentence) distill_sent_body distillPeriod : distill_sentence

-- Internal proof-step node kinds (NEVER registered in Lean's `tactic` category)
syntax (name := dtRemark) str : distill_proof_step
syntax (name := dtSentence) distill_sentence : distill_proof_step
syntax (name := dtUnparseableLine) distill_sent_body : distill_proof_step
syntax (name := dtEndOfProofCheck) "__distill_eop__" : distill_proof_step

/-! ## 5. Line/Block Framing Proof Parser (`distillProofBlock`) -/

private def topLevelCommandKeywords : Array String := #[
  "theorem", "lemma", "example", "def", "private", "protected", "partial",
  "noncomputable", "inductive", "structure", "class", "instance", "namespace",
  "section", "end", "open", "import", "scoped", "syntax", "macro", "elab",
  "attribute", "set_option", "distill", "axiom", "opaque", "abbrev", "variable",
  "universe", "export", "local", "notation", "infix", "infixl", "infixr",
  "prefix", "postfix", "declare_syntax_cat", "initialize", "macro_rules"
]

private def peekWord (input : String) (pos endPos : String.Pos.Raw) : String := Id.run do
  let mut q := pos
  while q < endPos do
    let ch := String.Pos.Raw.get input q
    if ch.isAlphanum || ch == '_' then q := String.Pos.Raw.next input q else break
  return String.Pos.Raw.extract input pos q

private def isTopLevelCommandStart (input : String) (pos endPos : String.Pos.Raw) : Bool :=
  if pos ≥ endPos then true
  else
    let ch := String.Pos.Raw.get input pos
    ch == '#' || ch == '@' || topLevelCommandKeywords.contains (peekWord input pos endPos)

/-- True if `pos` is on the same line as the immediately preceding non-whitespace character (e.g. `by exact h`). -/
private def isInlineAfterKeyword (input : String) (pos : String.Pos.Raw) : Bool := Id.run do
  let mut p := pos
  while p.byteIdx > 0 do
    let prev := String.Pos.Raw.prev input p
    let ch := String.Pos.Raw.get input prev
    if ch == '\n' || ch == '\r' then return false
    if ch != ' ' && ch != '\t' then return true
    p := prev
  return false

/-- Skip spaces, tabs, newlines, `--` line comments, and nested `/- -/` block comments. -/
private partial def skipWsAndComments (input : String) (pos endPos : String.Pos.Raw) :
    String.Pos.Raw :=
  let rec skipBlock (p : String.Pos.Raw) (depth : Nat) : String.Pos.Raw :=
    if p ≥ endPos || depth == 0 then p
    else
      let ch := String.Pos.Raw.get input p
      let p1 := String.Pos.Raw.next input p
      if ch == '/' && p1 < endPos && String.Pos.Raw.get input p1 == '-' then
        skipBlock (String.Pos.Raw.next input p1) (depth + 1)
      else if ch == '-' && p1 < endPos && String.Pos.Raw.get input p1 == '/' then
        skipBlock (String.Pos.Raw.next input p1) (depth - 1)
      else skipBlock p1 depth
  let rec go (p : String.Pos.Raw) : String.Pos.Raw :=
    if p ≥ endPos then p
    else
      let ch := String.Pos.Raw.get input p
      if ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' then
        go (String.Pos.Raw.next input p)
      else if ch == '-' then
        let p1 := String.Pos.Raw.next input p
        if p1 < endPos && String.Pos.Raw.get input p1 == '-' then
          let q := Id.run do
            let mut r := String.Pos.Raw.next input p1
            while r < endPos && String.Pos.Raw.get input r != '\n' do
              r := String.Pos.Raw.next input r
            return r
          go q
        else p
      else if ch == '/' then
        let p1 := String.Pos.Raw.next input p
        if p1 < endPos && String.Pos.Raw.get input p1 == '-' then
          let p2 := String.Pos.Raw.next input p1
          let isDoc := p2 < endPos &&
            (let c2 := String.Pos.Raw.get input p2; c2 == '-' || c2 == '!')
          if isDoc then p else go (skipBlock p2 1)
        else p
      else p
  go pos

/-- Strip a trailing `--` line comment (outside string literals) from a single line slice. -/
private def stripTrailingLineComment (line : String) : String := Id.run do
  let mut p : String.Pos.Raw := 0
  let endP := line.rawEndPos
  let mut inStr := false
  let mut esc := false
  while p < endP do
    let ch := String.Pos.Raw.get line p
    let p1 := String.Pos.Raw.next line p
    if inStr then
      if esc then esc := false
      else if ch == '\\' then esc := true
      else if ch == '"' then inStr := false
    else if ch == '"' then inStr := true
    else if ch == '-' && p1 < endP && String.Pos.Raw.get line p1 == '-' then
      return (String.Pos.Raw.extract line 0 p).trimAscii.toString
    p := p1
  return line.trimAscii.toString

/-- Scan one line from `pos` updating delimiter depth, returning `(lineEnd, newDepth, hitInlineStop)`. -/
private def scanLine (input : String) (pos endPos : String.Pos.Raw) (initDepth : Nat)
    (inlineStop : Bool) : String.Pos.Raw × Nat × Bool := Id.run do
  let mut p := pos
  let mut depth := initDepth
  let mut inStr := false
  let mut esc := false
  while p < endPos do
    let ch := String.Pos.Raw.get input p
    let p1 := String.Pos.Raw.next input p
    if ch == '\n' || ch == '\r' then return (p, depth, false)
    if inStr then
      if esc then esc := false
      else if ch == '\\' then esc := true
      else if ch == '"' then inStr := false
    else if ch == '"' then inStr := true
    else if ch == '-' && p1 < endPos && String.Pos.Raw.get input p1 == '-' then
      -- Line comment runs to EOL
      let mut q := String.Pos.Raw.next input p1
      while q < endPos &&
          String.Pos.Raw.get input q != '\n' && String.Pos.Raw.get input q != '\r' do
        q := String.Pos.Raw.next input q
      return (q, depth, false)
    else if ch == '(' || ch == '[' || ch == '{' || ch == '⟨' then depth := depth + 1
    else if ch == ')' || ch == ']' || ch == '}' || ch == '⟩' then
      if depth == 0 then
        if inlineStop && p > pos then return (p, 0, true)
      else depth := depth - 1
    else if ch == ',' && depth == 0 && inlineStop && p > pos then
      return (p, 0, true)
    p := p1
  return (p, depth, false)

/-- True if a trimmed line (without comments) ends with a sentence period `.`. -/
private def endsWithSentenceDot (trimmed : String) : Bool :=
  trimmed.endsWith "." && !trimmed.endsWith ".."

/-- True if a trimmed line starts with `Remark:` or `Note:`. -/
private def isRemarkLine (input : String) (pos endPos : String.Pos.Raw) : Bool :=
  let p7 : String.Pos.Raw := ⟨min (pos.byteIdx + 7) endPos.byteIdx⟩
  let p5 : String.Pos.Raw := ⟨min (pos.byteIdx + 5) endPos.byteIdx⟩
  String.Pos.Raw.extract input pos p7 == "Remark:" || String.Pos.Raw.extract input pos p5 == "Note:"

/-- Whether all of this is a mark that a proof is complete, which says nothing: "∎", "□", "QED". What is still open is said anyway. -/
private def isClosingMark (input : String) (pos endPos : String.Pos.Raw) : Bool :=
  ["∎", "□", "■", "◻", "QED", "QED.", "Q.E.D.", "Q.E.D", "q.e.d."].contains (stripTrailingLineComment (String.Pos.Raw.extract input pos endPos))

/-- Frame a single logical proof unit starting at `unitStart` (already past whitespace/comments),
returning `unitEnd` (byte offset right after the unit's last non-newline character). -/
private def frameOneUnit (c : ParserContext) (unitStart : String.Pos.Raw) (inlineMode : Bool) (unitCol? : Option Nat := none) :
    String.Pos.Raw × Bool := Id.run do
  let input := c.inputString
  let endPos := c.endPos
  -- A unit can begin in the middle of a line, after what the heading above it has taken.
  let unitCol := unitCol?.getD (c.fileMap.toPosition unitStart).column
  let (lineEnd0, depth0, hitStop) := scanLine input unitStart endPos 0 inlineMode
  if hitStop || isRemarkLine input unitStart lineEnd0 then
    return (lineEnd0, hitStop)
  let firstTrimmed := stripTrailingLineComment (String.Pos.Raw.extract input unitStart lineEnd0)
  let isBullet := firstTrimmed.startsWith "·"
  let endsWithWith := firstTrimmed == "with" || firstTrimmed.endsWith " with"
  -- Single-line `.`-terminated English sentence never swallows a next line unless delimiters are open
  if !isBullet && depth0 == 0 && endsWithSentenceDot firstTrimmed then
    return (lineEnd0, false)
  let mut curEnd := lineEnd0
  let mut depth := depth0
  let mut hasWith := endsWithWith
  while curEnd < endPos do
    let nextStart := skipWsAndComments input curEnd endPos
    if nextStart ≥ endPos then break
    let nextPos := c.fileMap.toPosition nextStart
    let nextCol := nextPos.column
    let nextCh := String.Pos.Raw.get input nextStart
    let continueLine :=
      if depth > 0 then true
      else if nextCol == 0 && isTopLevelCommandStart input nextStart endPos then false
      else if isBullet then nextCol > unitCol
      else if hasWith && nextCh == '|' && nextCol ≥ unitCol then true
      else if nextCol > unitCol then true
      else false
    if !continueLine then break
    let (nextEnd, nextDepth, _) := scanLine input nextStart endPos depth false
    let nextTrimmed := stripTrailingLineComment (String.Pos.Raw.extract input nextStart nextEnd)
    if nextTrimmed == "with" || nextTrimmed.endsWith " with" then hasWith := true
    curEnd := nextEnd
    depth := nextDepth
  return (curEnd, false)

/-- Check if all characters in `[pos, endPos)` are whitespace or comments. -/
private def reachedEndOfSlice (input : String) (pos endPos : String.Pos.Raw) : Bool :=
  skipWsAndComments input pos endPos ≥ endPos

/-- Whether more brackets are closed than opened from `pos` to `endPos`. -/
private def closesMore (input : String) (pos endPos : String.Pos.Raw) : Bool := Id.run do
  -- With enough open brackets before it, the scan counts all that are closed.
  let many := endPos.byteIdx - pos.byteIdx + 1
  let mut p := pos
  let mut depth := many
  while p < endPos do
    let (lineEnd, depth', _) := scanLine input p endPos depth false
    depth := depth'
    p := if lineEnd < endPos then String.Pos.Raw.next input lineEnd else endPos
  return depth < many

/-- What comes after `stx`, up to `next`, belongs to it. The slice that it was parsed in ends before that, but
`calc` and `have` look for the line break there. -/
private def withTrailing (input : String) (next : String.Pos.Raw) (stx : Syntax) : Syntax :=
  match stx.getTailInfo with
  | .original leading pos _ stop => stx.setTailInfo (.original leading pos (Substring.Raw.mk input stop next) stop)
  | _ => stx

/-- Try parsing a framed slice `[unitStart, unitEnd]` as Lean tactics via `tacticSeq1Indented`
(with ZERO Distill parsers in `tactic`). What comes next in the text starts at `next`. Returns `some #[tac1, ...]` on complete, error-free match. -/
private def tryParseLeanTactics (c : ParserContext) (s : ParserState)
    (unitStart unitEnd next : String.Pos.Raw) : Option (Array Syntax) :=
  if h : unitEnd ≤ c.endPos then
    let s1 := runWithin c s Lean.Parser.Tactic.tacticSeq1Indented.fn unitStart unitEnd h
    if !s1.hasError && reachedEndOfSlice c.inputString s1.pos unitEnd && s1.stxStack.size == 1 then
      let seqNode := s1.stxStack.back
      -- `tacticSeq1Indented` has shape `(tacticSeq1Indented #[null #[t1, sep, t2, ...]])`
      if seqNode.getNumArgs == 1 then
        let rawArgs := seqNode[0].getArgs
        let tacs := Id.run do
          let mut acc : Array Syntax := #[]
          for i in [:rawArgs.size] do
            if i % 2 == 0 then acc := acc.push rawArgs[i]!
          return acc
        if tacs.isEmpty then none else some (tacs.modify (tacs.size - 1) (withTrailing c.inputString next))
      else none
    else none
  else none

/-- The Lean tactics at `start`, if something else follows on the same line, as in `if h : p then by simp else 0`.
Also returns where they end. -/
private def leanTacticsBefore? (c : ParserContext) (s : ParserState) (start : String.Pos.Raw) :
    Option (Array Syntax × String.Pos.Raw) :=
  let s1 := Lean.Parser.Tactic.tacticSeq1Indented.fn c { s with pos := start, stxStack := SyntaxStack.empty, errorMsg := none }
  if s1.hasError || s1.pos ≤ start || s1.stxStack.size != 1 then none
  else
    let args := s1.stxStack.back[0].getArgs
    some ((Array.range args.size).filterMap fun i => if i % 2 == 0 then args[i]? else none, s1.pos)

/-- What to say about the sentence `[start, stop)` of a proof, which cannot be read -/
private def explainWithin (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw) (isOpen : Bool := false) : String :=
  if h : stop ≤ c.endPos then
    let read := runWithin c s (categoryParser `distill_sent_body 0).fn start stop h
    explainUnread c.inputString start read.pos stop ((read.errorMsg.map (·.expected)).getD []) isOpen
  else explainUnread c.inputString start start stop [] isOpen

/-- Parse one or more `.`-terminated Distill English sentences inside `[unitStart, unitEnd]`.
Returns `some #[dtSentence, ...]` when the entire slice parses as English sentences (with per-sentence
`dsbError` recovery if at least one sentence period `.` is present and another fails). -/
private def tryParseEnglishSentences (c : ParserContext) (s : ParserState)
    (unitStart unitEnd : String.Pos.Raw) (isUnderHeading := false) : Option (Array Syntax) := Id.run do
  let input := c.inputString
  let mut cur := skipWsAndComments input unitStart unitEnd
  if cur ≥ unitEnd then return none
  if isClosingMark input cur unitEnd then return none
  let firstDot := findSentenceDotPos input cur unitEnd
  if firstDot ≥ unitEnd || firstDot ≤ cur then return none
  let mut out : Array Syntax := #[]
  while cur < unitEnd do
    if isClosingMark input cur unitEnd then
      let atom := Syntax.atom (.original "".toRawSubstring cur (Substring.Raw.mk input unitEnd unitEnd) unitEnd) (String.Pos.Raw.extract input cur unitEnd)
      return some (out.push (Syntax.node .none ``dtRemark #[atom]))
    let dotPos := findSentenceDotPos input cur unitEnd
    if dotPos ≥ unitEnd || dotPos ≤ cur then
      -- Trailing non-period fragment after a valid sentence
      let msg := explainWithin c s cur unitEnd (isOpen := true)
      let errNode := mkParseErrorNode cur unitEnd msg
      out := out.push (Syntax.node .none ``dtUnparseableLine #[errNode])
      break
    let dotEnd := String.Pos.Raw.next input dotPos
    let parsed? : Option Syntax := do
      if h : dotPos ≤ c.endPos then
        let read (category : Name) : Option Syntax :=
          let s1 := runWithin c s (categoryParser category 0).fn cur dotPos h
          if !s1.hasError && reachedEndOfSlice input s1.pos dotPos && s1.stxStack.size == 1 then some (powersOnPaper s1.stxStack.back) else none
        -- The heading is done with its own line, so this is the first claim under it. One word, such as "Trivial", is no claim.
        let bare? := do
          guard (isUnderHeading && out.isEmpty && (String.Pos.Raw.extract input cur dotPos).any Char.isWhitespace && String.Pos.Raw.get input cur != '∎')
          let claim ← read `distill_under_heading
          return .node .none ``dsbPrefixed (#[mkNullNode] ++ claim.getArgs)
        let body ← read `distill_sent_body <|> bare?
        let afterWs := skipWsAndComments input dotEnd unitEnd
        let trail := Substring.Raw.mk input dotEnd afterWs
        let dotAtom := Syntax.atom (.original "".toRawSubstring dotPos trail dotEnd) "."
        let sentNode := Syntax.node .none ``dsSentence #[body, dotAtom]
        return Syntax.node .none ``dtSentence #[sentNode]
      none
    match parsed? with
    | some dtNode => out := out.push dtNode
    | none =>
      let errInfo := explainWithin c s cur dotPos
      let afterWs := skipWsAndComments input dotEnd unitEnd
      let trail := Substring.Raw.mk input dotEnd afterWs
      let errNode := mkParseErrorNode cur dotEnd errInfo "".toRawSubstring trail
      out := out.push (Syntax.node .none ``dtUnparseableLine #[errNode])
    cur := skipWsAndComments input dotEnd unitEnd
  return some out

/-- Parse `[start, colon)` as one sentence that is written with a ":" instead of a "." because its
steps follow (`We show that P:`). `next` is where they start. -/
private def tryParseColonHeader (c : ParserContext) (s : ParserState)
    (start colon next : String.Pos.Raw) : Option Syntax :=
  if h : colon ≤ c.endPos then
    let input := c.inputString
    let s1 := runWithin c s (categoryParser `distill_sent_body 0).fn start colon h
    if !s1.hasError && reachedEndOfSlice input s1.pos colon && s1.stxStack.size == 1 then
      let colonEnd := String.Pos.Raw.next input colon
      let trail := Substring.Raw.mk input colonEnd next
      let atom := Syntax.atom (.original "".toRawSubstring colon trail colonEnd) ":"
      some (Syntax.node .none ``dsSentence #[powersOnPaper s1.stxStack.back, atom])
    else none
  else none

/-- Whether a unit is one sentence that goes on after the ":" at the end of its first line, as in
`Observe that P : let x ∈ X; then Q.` It then goes on in lower case, unlike the steps of a proof. -/
private def isOneSentence (units : Array Syntax) (input : String) (next : String.Pos.Raw) : Bool :=
  units.size == 1 && units[0]!.isOfKind ``dtSentence && (String.Pos.Raw.get input next).isLower

/-- "Case 1:" and "Base case:" alone on their line, when the first sentence below says which case it is, as in "n is even.", "Suppose that n is even." or "n = 0.". That sentence belongs to
the heading, as it does on the same line. Returns both as one sentence, and where the steps below begin. -/
private def tryParseHeadingAbove (c : ParserContext) (s : ParserState) (header : Syntax) (start next : String.Pos.Raw) :
    Option (Syntax × String.Pos.Raw) := do
  let input := c.inputString
  let (lineEnd, _, _) := scanLine input next c.endPos 0 false
  let dot := findSentenceDotPos input next lineEnd
  guard (dot < lineEnd)
  let stop := String.Pos.Raw.next input dot
  let isNumbered := (header.find? (·.isOfKind ``dcCaseNumber)).isSome
  let isBase := ((header.reprint.getD "").toLower.splitOn "base case").length > 1
  let isValue := match (String.Pos.Raw.extract input next dot).splitOn " " with
    | [_, "=", _] => true
    | _ => false
  guard (isNumbered || (isBase && isValue))
  let #[joined] ← tryParseEnglishSentences c s start stop | none
  guard (joined.isOfKind ``dtSentence)
  return (joined[0], skipWsAndComments input stop c.endPos)

/-- Build a `Lean.Parser.Tactic.tacticSeq` node from an array of tactic/proof-step syntax nodes. -/
private def mkTacticSeqNode (tacs : Array Syntax) (after : Array Syntax := #[]) : Syntax := Id.run do
  let mut sepArgs : Array Syntax := #[]
  for i in [:tacs.size] do
    if i > 0 then sepArgs := sepArgs.push (Syntax.node .none `null #[])
    sepArgs := sepArgs.push tacs[i]!
  let indented :=
    Syntax.node .none ``Lean.Parser.Tactic.tacticSeq1Indented #[Syntax.node .none `null (sepArgs ++ after)]
  return Syntax.node .none ``Lean.Parser.Tactic.tacticSeq #[indented]

/-- Recursively frame and dispatch all proof units in `[startPos, c.endPos)` with offside column `baseCol`. -/
private partial def frameProofUnits (c : ParserContext) (s : ParserState)
    (startPos : String.Pos.Raw) (baseCol : Nat) (inlineMode : Bool) (isUnderHeading := false) (firstCol? : Option Nat := none) :
    Array Syntax × String.Pos.Raw := Id.run do
  let input := c.inputString
  let endPos := c.endPos
  let mut cur := skipWsAndComments input startPos endPos
  let mut tacs : Array Syntax := #[]
  let mut isFirst := true
  while cur < endPos do
    let ch := String.Pos.Raw.get input cur
    -- Closing outer delimiter stops inline `by` blocks (e.g. `exact ⟨by exact hp, hq⟩`)
    if inlineMode && (ch == ')' || ch == ']' || ch == '}' || ch == '⟩' || ch == ',') then
      break
    let pos := c.fileMap.toPosition cur
    if pos.column < baseCol then break
    if pos.column == 0 && isTopLevelCommandStart input cur endPos then break
    let unitCol := (if isFirst then firstCol? else none).getD pos.column
    let (unitEnd, hitInlineStop) := frameOneUnit c cur (inlineMode && isFirst) unitCol
    isFirst := false
    if unitEnd ≤ cur then break
    let nextCur := skipWsAndComments input unitEnd endPos
    let trailing := Substring.Raw.mk input unitEnd nextCur
    -- 1. Explicit `Remark:` / `Note:` line
    if isRemarkLine input cur unitEnd || isClosingMark input cur unitEnd then
      let raw := String.Pos.Raw.extract input cur unitEnd
      let atom := Syntax.atom (.original "".toRawSubstring cur trailing unitEnd) raw
      tacs := tacs.push (Syntax.node .none ``dtRemark #[atom])
      cur := nextCur
      if hitInlineStop then break
      continue
    -- 2. `·` bullet block: try Lean first; if mixed/English, wrap framed body in `Lean.cdot`
    if ch == '·' then
      match tryParseLeanTactics c s cur unitEnd nextCur with
      | some leanTacs =>
        tacs := tacs ++ leanTacs
      | none =>
        let afterDot := String.Pos.Raw.next input cur
        let bodyStart := skipWsAndComments input afterDot unitEnd
        let dotTrail := Substring.Raw.mk input afterDot bodyStart
        let dotAtom := Syntax.atom (.original "".toRawSubstring cur dotTrail afterDot) "·"
        let cdotTk := Syntax.node .none `Lean.cdotTk #[dotAtom]
        let bodyTacs :=
          if h : unitEnd ≤ c.endPos then
            let cB := c.setEndPos unitEnd (Nat.le_trans h c.endPos_valid)
            let bodyCol :=
              if bodyStart < unitEnd then (c.fileMap.toPosition bodyStart).column
              else unitCol + 1
            (frameProofUnits cB s bodyStart bodyCol false).1
          else #[]
        tacs := tacs.push (Syntax.node .none `Lean.cdot #[cdotTk, mkTacticSeqNode bodyTacs])
      cur := nextCur
      if hitInlineStop then break
      continue
    -- 3. Try Lean's pure `tacticSeq1Indented` on the bounded slice `[cur, unitEnd]`
    match tryParseLeanTactics c s cur unitEnd nextCur with
    | some leanTacs =>
      tacs := tacs ++ leanTacs
      cur := nextCur
      if hitInlineStop then break
      continue
    | none => pure ()
    if !endsWithSentenceDot (stripTrailingLineComment (String.Pos.Raw.extract input cur unitEnd)) then
      if let some (leanTacs, stop) := leanTacticsBefore? c s cur then
        -- The last line of a term, as in `(by⏎ intro h⏎ omega) h`: the bracket was opened before these tactics.
        let endsTerm := stop < unitEnd && closesMore input stop unitEnd
        if endsTerm || (inlineMode && tacs.isEmpty) then return (tacs ++ leanTacs, stop)
    -- 4. Try Distill's English sentence parser on the bounded slice `[cur, unitEnd]`
    let sentences? := tryParseEnglishSentences c s cur unitEnd (isUnderHeading && tacs.all (·.isOfKind ``dtRemark))
    -- A line that ends with ":" opens a section with the steps that are indented under it.
    let lineEnd := (scanLine input cur unitEnd 0 false).1
    let line := stripTrailingLineComment (String.Pos.Raw.extract input cur lineEnd)
    if line.endsWith ":" && !hitInlineStop then
      let colon := String.Pos.Raw.mk (cur.byteIdx + line.utf8ByteSize - 1)
      let next := skipWsAndComments input lineEnd endPos
      if !(sentences?.any (isOneSentence · input next)) then
        if let some header := tryParseColonHeader c s cur colon next then
          let nextCol := (c.fileMap.toPosition next).column
          let isAbove := next < endPos && nextCol > unitCol
          let above? := if isAbove then tryParseHeadingAbove c s header cur next else none
          let (steps, afterSteps) :=
            if let some (_, first) := above? then
              if first < endPos && (c.fileMap.toPosition first).column ≥ nextCol then frameProofUnits c s first nextCol false (firstCol? := some nextCol) else (#[], first)
            else if isAbove then frameProofUnits c s next nextCol false (isUnderHeading := true)
            else (#[], next)
          let isNumbered := (header.find? (·.isOfKind ``dcCaseNumber)).isSome
          let header := (above?.map (·.1)).getD header
          -- "Base case: m = 3. So …" on one line can begin with a claim, and what comes after that is no proof of it. Nor is it here.
          if above?.isSome && !isNumbered then
            tacs := tacs.push (Syntax.node .none ``dtSentence #[header]) ++ steps
            cur := afterSteps
            continue
          let steps := if steps.isEmpty then #[] else #[Syntax.node .none `null steps]
          tacs := tacs.push (Syntax.node .none ``dtSentence (#[header] ++ steps))
          cur := afterSteps
          continue
    match sentences? with
    | some engTacs =>
      -- If a `.`-terminated English sentence is followed by more-indented lines, group them
      -- as child tactics so any `@[distill_indented_section]` construct can handle them.
      let lastIsSent := match engTacs.back? with
        | some dt => dt.isOfKind ``dtSentence && dt.getNumArgs == 1 &&
                     dt[0].isOfKind ``dsSentence && dt[0].getNumArgs >= 1
        | none => false
      if lastIsSent && !hitInlineStop && nextCur < endPos then
        let nextCol := (c.fileMap.toPosition nextCur).column
        if nextCol > unitCol then
          let (childTacs, afterChildren) := frameProofUnits c s nextCur nextCol false
          -- "Case 2: n is odd. Then n = 2k + 1 for some k." goes on in the lines under it, and they do not prove its last sentence, unless that
          -- announces a claim.
          let first := (((engTacs.back!.reprint.getD "").trimAscii.toString.splitOn " ").take 5).map (·.toLower)
          let announces := first.any ["show", "prove", "claim", "claim:", "suffices"].contains || first.head? == some "to"
          let isCase := (String.Pos.Raw.extract input cur unitEnd).startsWith "Case "
          let header := if announces || !isCase then engTacs.size - 1 else 0
          for i in [:header] do tacs := tacs.push engTacs[i]!
          let headerSent := engTacs[header]![0]
          let sentNode :=
            Syntax.node .none ``dtSentence #[headerSent, Syntax.node .none `null (engTacs.extract (header + 1) ++ childTacs)]
          tacs := tacs.push sentNode
          cur := afterChildren
          continue
      tacs := tacs ++ engTacs
      cur := nextCur
      if hitInlineStop then break
      continue
    | none => pure ()
    -- 5. Unparseable line (uniform rule — handles leading `;`, `|`, and any malformed line;
    --    preserve Lean's tab diagnostic when a line contains a tab character)
    let rawUnit := String.Pos.Raw.extract input cur unitEnd
    let msg :=
      if rawUnit.contains '\t' then "tabs are not allowed; replace with spaces"
      else explainWithin c s cur unitEnd (isOpen := true)
    let errNode := mkParseErrorNode cur unitEnd msg "".toRawSubstring trailing
    tacs := tacs.push (Syntax.node .none ``dtUnparseableLine #[errNode])
    cur := nextCur
    if hitInlineStop then break
  return (tacs, cur)

/-- Top-level proof-block parser: delegates `{ ... }` to Lean's `tacticSeqBracketed`,
otherwise frames each proof line/block before dispatching to Lean or Distill English. After the
English keyword `proof`, an empty block parses as an unfinished proof anchored on that keyword. -/
def distillProofBlockFn : ParserFn := fun c s =>
  let emptyBlock (sWs : ParserState) : ParserState :=
    match s.stxStack.back with
    | .atom (.original _ p1 _ p2) "proof" =>
      let info := SourceInfo.synthetic p1 p2 (canonical := false)
      s.pushSyntax (mkTacticSeqNode #[Syntax.node info ``dtEndOfProofCheck #[]])
    | _ => sWs.mkUnexpectedError "expected tactic or proof step"
  let sWs := whitespace c s
  if sWs.pos < c.endPos && String.Pos.Raw.get c.inputString sWs.pos == '{' then
    let sBr := Lean.Parser.Tactic.tacticSeqBracketed.fn c sWs
    if sBr.hasError then sBr
    else
      let brNode := sBr.stxStack.back
      let seqNode := Syntax.node .none ``Lean.Parser.Tactic.tacticSeq #[brNode]
      { sBr with stxStack := sBr.stxStack.pop }.pushSyntax seqNode
  else
    let startPos := sWs.pos
    if startPos ≥ c.endPos then emptyBlock sWs
    else
      let inlineMode := isInlineAfterKeyword c.inputString startPos
      let baseCol := (c.fileMap.toPosition startPos).column
      let (tacs, finalPos) := frameProofUnits c sWs startPos baseCol inlineMode
      if tacs.isEmpty then emptyBlock sWs
      else
        let hasEnglish := tacs.any fun t =>
          t.isOfKind ``dtSentence || t.isOfKind ``dtRemark || t.isOfKind ``dtUnparseableLine
        let tacsFinal :=
          if hasEnglish then
            let lastTac := tacs.back!
            let anchor :=
              if lastTac.isOfKind ``dtSentence && lastTac.getNumArgs >= 1 then lastTac[0]
              else lastTac
            let info := match anchor.getPos?, anchor.getTailPos? with
              | some p1, some p2 => SourceInfo.synthetic p1 p2 (canonical := false)
              | _, _ => .none
            tacs.push (Syntax.node info ``dtEndOfProofCheck #[])
          else tacs
        -- After English, an empty separator has the line break that `have` and `calc` look for after a proof.
        let after : Array Syntax := if !hasEnglish then #[] else
          let stop := (tacs.back!.getTailPos?).getD finalPos
          #[.node .none `null #[.atom (.original "".toRawSubstring stop (Substring.Raw.mk c.inputString stop finalPos) stop) ""]]
        let sEnd := sWs.setPos finalPos
        sEnd.pushSyntax (mkTacticSeqNode tacsFinal after)

def distillProofBlock : Parser where
  fn := distillProofBlockFn
  info := { firstTokens := .unknown }

@[combinator_parenthesizer distillProofBlock]
def distillProofBlock.parenthesizer : PrettyPrinter.Parenthesizer :=
  Lean.Parser.Tactic.tacticSeq.parenthesizer
@[combinator_formatter distillProofBlock]
def distillProofBlock.formatter : PrettyPrinter.Formatter :=
  Lean.Parser.Tactic.tacticSeq.formatter


/-! ## 6. Statement Lines & `distill` Declaration Commands -/

/-- "Let A, B, and C be sets.", "Let n be an integer and m a natural number." -/
scoped syntax (name := dsLetBe)
  atomic("Let " distill_var_list &" be ") (&"a " <|> &"an " <|> &"two " <|> &"three " <|> &"four ")? descriptionParser
  (atomic((", ")? " and " (&"let ")? distill_var_list
    ((&"be " (&"a " <|> &"an " <|> &"two " <|> &"three " <|> &"four ")?) <|> &"a " <|> &"an ")) descriptionParser)*
  distillPeriod : distill_stmt_line
/-- "Let f : ℤ → ℤ be the function given by f(n) = 2 * n + 1", also in a proof -/
scoped syntax (name := functionPhrase)
  atomic(("Let " <|> &"Define " <|> (&"Consider " (&"the " &"function ")?)) ident " : " formulaParser
    ((&"be " (&"the " <|> &"a ")? ((&"function " (&"with " <|> ((&"given " <|> &"defined ") &"by "))?) <|> ((&"given " <|> &"defined ") &"by ")))
      <|> ((&"given " <|> &"defined ") &"by ") <|> "by "))
  formulaParser (&"for " (&"all " <|> &"every " <|> &"each ") ident)? : distill_function
scoped syntax (name := dsFunction) distill_function distillPeriod : distill_stmt_line
/-- "Let R be the relation on ℤ defined by x R y if and only if 3 ∣ x - y." -/
scoped syntax (name := dsRelation)
  atomic("Let " ident &"be " (&"the " <|> &"a ") &"relation " (&"on " <|> &"over ")) term:max
    (((&"defined " <|> &"given ") ("by " <|> &"as " <|> (&"so " &"that "))) <|> "with " <|> "where " <|> (&"such " &"that "))
    ident ppSpace ident ppSpace ident
    (atomic("if " "and " &"only " "if ") <|> &"iff " <|> " ↔ " <|> &"when " <|> (&"exactly " &"when ") <|> "if ")
    distill_prop distillPeriod : distill_stmt_line
/-- "Define a relation R on ℤ by x R y if and only if 3 ∣ x - y." -/
scoped syntax (name := dsDefineRelation)
  atomic("Define " (&"the " <|> &"a ")? &"relation " ident (&"on " <|> &"over ")) term:max
    (", "? ("by " (&"saying " &"that ")? <|> &"where " <|> (&"so " &"that ") <|> (&"such " &"that ")))
    ident ppSpace ident ppSpace ident
    (atomic("if " "and " &"only " "if ") <|> &"iff " <|> " ↔ " <|> &"when " <|> (&"exactly " &"when ") <|> "if ")
    distill_prop distillPeriod : distill_stmt_line
/-- "Let ε > 0 be a natural number." -/
scoped syntax (name := dsLetWithKind) (priority := low)
  "Let " objectsParser &"be " (&"a " <|> &"an ")? descriptionParser distillPeriod : distill_stmt_line
/-- ", y ∈ B" in "Let x ∈ A, y ∈ B and …" -/
syntax anotherObject := atomic(((", " (&"and ")?) <|> &"and ") notFollowedBy(&"let " <|> &"suppose " <|> &"assume ")) objectsParser
/-- "Let f : ℤ → ℤ and g : ℤ → ℤ be functions." With "a" or "an", what comes after "be" is only about the last one. -/
scoped syntax (name := dsLetEach) (priority := low)
  "Let " objectsParser anotherObject+ &"be " (&"a " <|> &"an ")? descriptionParser
  distillPeriod : distill_stmt_line
/-- "Let x ∈ A." -/
scoped syntax (name := dsLet) "Let " objectsParser distillPeriod : distill_stmt_line
scoped syntax (name := dsSuppose)
  ("Suppose " <|> "Assume ") (&"that ")? distill_assumptions distillPeriod : distill_stmt_line
/-- "Then P.", and "Prove that P." or "Prove: P." for an exercise. -/
scoped syntax (name := dsThen)
  ("Then " <|> atomic((&"Prove " <|> &"Show " <|> &"Verify " <|> &"Check " <|> &"Deduce ") (&"that " <|> ": ")) <|>
    atomic("We " (&"will ")? (&"prove " <|> &"show ") &"that ")) distill_prop distillPeriod : distill_stmt_line
/-- "Then:", with the formula on a line of its own -/
scoped syntax (name := dsThenBelow) atomic("Then " ":") distill_prop distillPeriod : distill_stmt_line
/-- What "Let" can say, where a sentence says several such things -/
declare_syntax_cat distill_let_part (behavior := both)
/-- "A = {1, 2, 3}" -/
scoped syntax (name := lpValue) atomic(ident " = ") formulaParser : distill_let_part
/-- "m be n^2", "X be the range of f" -/
scoped syntax (name := lpIs) (priority := low) atomic(ident &" be ") valueParser : distill_let_part
/-- "A and B be sets" -/
scoped syntax (name := lpBe) atomic(distill_var_list &" be ") (&"a " <|> &"an " <|> &"two " <|> &"three " <|> &"four ")? descriptionParser : distill_let_part
/-- "f : A → B be a function" -/
scoped syntax (name := lpWithKind) (priority := low) atomic(objectsParser &"be ") (&"a " <|> &"an ")? descriptionParser : distill_let_part
/-- "x ∈ A" -/
scoped syntax (name := lpObjects) (priority := low) objectsParser : distill_let_part
/-- What can come after "Let …, and" -/
declare_syntax_cat distill_let_more (behavior := both)
scoped syntax (name := lmLet) &"let " distill_let_part : distill_let_more
scoped syntax (name := lmSuppose) (&"suppose " <|> &"assume ") (&"that ")? distill_assumptions : distill_let_more
/-- "Let n ∈ ℕ and z ∈ ℤ.": the second "let" can be left out. After "Suppose", "and z ∈ ℤ" is a fact, and not here. -/
syntax lmObjects := distill_let_part
/-- "Let A = {1, 2, 3}.", "Let X be a set and let U, V ⊆ X.", "Let n be an integer, and suppose that n is odd." -/
scoped syntax (name := dsLetSeveral) (priority := 50)
  "Let " distill_let_part (((", " (&"and ")?) <|> &"and ") (distill_let_more <|> lmObjects))* distillPeriod : distill_stmt_line
/-- "Suppose that n is odd, and let m = 2 * n." -/
scoped syntax (name := dsSupposeSeveral) (priority := low)
  ("Suppose " <|> "Assume ") (&"that ")? distill_assumptions (((", " (&"and ")?) <|> &"and ") distill_let_more)+ distillPeriod : distill_stmt_line
/-- What a theorem says, without "Then": `1 + 1 = 2.` A definition cannot have such a line. -/
scoped syntax (name := dsClaim) distill_prop distillPeriod : distill_claim_line

scoped syntax (name := dncInfix)
  "notation " str (" with " &"precedence " num)? (" in " &"LaTeX " str)?
  : distill_notation_clause
scoped syntax (name := dncPrefix)
  &"prefix " "notation " str (" with " &"precedence " num)? (" in " &"LaTeX " str)?
  : distill_notation_clause
scoped syntax (name := dncPostfix)
  &"postfix " "notation " str (" with " &"precedence " num)? (" in " &"LaTeX " str)?
  : distill_notation_clause
scoped syntax (name := dncConst) &"symbol " str (" in " &"LaTeX " str)? : distill_notation_clause
scoped syntax (name := dncLatexOnly) &"LaTeX " str : distill_notation_clause

scoped syntax (name := ddbTerm) " := " term : distill_def_body
scoped syntax (name := ddbDefinedAs) &"Defined " &"as " term distillPeriod : distill_def_body
scoped syntax (name := ddbWhere) " where " (ident ident* " := " term)+ : distill_def_body
scoped syntax (name := ddbMatch) ("| " sepBy1(term, ", ") " => " term)+ : distill_def_body

/-- "to", "from" and "by" are words of what is defined too, as in "n is congruent to m" and "n is divisible by m", if they do not
end it: "the distance from x to y". -/
scoped syntax (name := definedWord)
  (englishDefinedWord <|> atomic(&"to " notFollowedBy(&"be " <|> &"mean ")) <|> &"from " <|> &"by ") : distill_defined_word
/-- In a list of what a word is about: "a, b, and c are pairwise coprime" -/
syntax definedComma := atomic(", " notFollowedBy(((&"or " <|> &"and ")? (&"write " <|> &"written " <|> &"that " <|> &"the "))))
/-- "We say that A is a proper subset of B, and write A ⊊ B, if A ⊆ B and A ≠ B." -/
scoped syntax (name := ddbSayAndWrite) (priority := high)
  atomic("We " &"say " (&"that ")? (distill_defined_word <|> definedComma)+ ", " &"and " &"write ") writtenForm (", ")?
  (atomic("if " &"and " &"only " "if ") <|> "if " <|> &"iff " <|> &"when ") distill_prop distillPeriod : distill_def_body
/-- "We define the union of A and B, written A ∪ B, to be {x | x ∈ A ∨ x ∈ B}." -/
scoped syntax (name := ddbDefineAndWrite) (priority := high)
  atomic("We " &"define " distill_defined_word+ ", " &"written ") writtenForm (", ")? &"to " &"be " formulaParser distillPeriod : distill_def_body
/-- "We write A ⊆ B if x ∈ B for every x ∈ A." -/
scoped syntax (name := ddbWriteIf) (priority := high)
  atomic("We " &"write " writtenForm ("if " <|> &"iff " <|> &"when ")) distill_prop distillPeriod : distill_def_body
/-- "We write A \\ B for {x | x ∈ A ∧ x ∉ B}." -/
scoped syntax (name := ddbWriteFor) (priority := high)
  atomic("We " &"write " writtenForm &"for ") formulaParser distillPeriod : distill_def_body
/-- Other words for what was just defined: "We may also say that A is a strict subset of B, or that A is strictly contained in B." -/
scoped syntax (name := dncAlsoSay)
  atomic("We " &"may " &"also " &"say " &"that ") sepBy1((distill_defined_word <|> definedComma)+, ", ", (atomic(", " (&"or " <|> &"and ") &"that ") <|> atomic((&"or " <|> &"and ") &"that ") <|> atomic(", " &"that ")))
  distillPeriod : distill_notation_clause
/-- "We may also call it the product of A and B." -/
scoped syntax (name := dncAlsoCall)
  atomic("We " &"may " &"also " &"call " &"it ") sepBy1((distill_defined_word <|> definedComma)+, ", ", (atomic(", " (&"or " <|> &"and ")) <|> ", "))
  distillPeriod : distill_notation_clause
/-- "We say that n is even if there exists k such that n = 2 * k." -/
scoped syntax (name := ddbSay)
  "We " &"say " (&"that ")? (distill_defined_word <|> definedComma)+
  (((&"exactly " <|> &"precisely " <|> &"just "))? (atomic("if " &"and " &"only " "if ") <|> "if " <|> &"iff " <|> &"when " <|> &"whenever "))
  distill_prop distillPeriod : distill_def_body
/-- "An integer n is even if there exists k such that n = 2 * k.", "We say that an integer n is even if …" and "A group G is called abelian if …" -/
scoped syntax (name := ddbCalled) (priority := high)
  atomic((&"A " <|> &"An " <|> (&"We " &"say " (&"that ")? (&"a " <|> &"an "))) objectsParser &"is " (&"called ")?) distill_defined_word+
  (((&"exactly " <|> &"precisely " <|> &"just "))? (atomic("if " &"and " &"only " "if ") <|> "if " <|> &"iff " <|> &"when " <|> &"whenever "))
  distill_prop distillPeriod : distill_def_body
/-- "We define the square of n to be n * n." -/
scoped syntax (name := ddbDefine)
  atomic("We " &"define " distill_defined_word+ &"to " &"be ") formulaParser distillPeriod : distill_def_body
/-- "We define Even n to mean that there exists k such that n = 2 * k." -/
scoped syntax (name := ddbMean)
  atomic("We " &"define " distill_defined_word+ &"to " &"mean ") (&"that ")? distill_prop distillPeriod : distill_def_body
/-- "We define a function f from ℕ to ℕ by f 0 = 1 and f (n + 1) = (n + 1) * f n." -/
scoped syntax (name := ddbFunction)
  atomic("We " &"define " (&"a " <|> &"the ") objectsParser &"by ")
  sepBy1(formulaParser, ", ", (atomic(", " &"and ") <|> ", " <|> &"and ")) distillPeriod : distill_def_body
/-- "A subset of B is a set A such that A ⊆ B." -/
scoped syntax (name := ddbNoun)
  atomic((&"A " <|> &"An ") (notFollowedBy(&"is ") distill_defined_word)+ &"is ") (&"an " <|> &"a ") objectsParser distillPeriod : distill_def_body

/-- "n is even if there exists k such that n = 2 * k.", after "Let n be an integer." -/
scoped syntax (name := ddbPlain) (priority := low)
  notFollowedBy("We " <|> "Let " <|> "Suppose " <|> "Assume " <|> "Then " <|> &"Defined ") (distill_defined_word <|> definedComma)+
  (((&"exactly " <|> &"precisely " <|> &"just "))? (atomic("if " &"and " &"only " "if ") <|> "if " <|> &"iff " <|> &"when " <|> &"whenever "))
  distill_prop distillPeriod : distill_def_body

private def definitionExamples : List String :=
  ["We say that n is even if n = 2 * k for some integer k.", "An integer n is even if n = 2 * k for some integer k."]

/-- Where the first empty line after `p` is, or `limit` -/
private partial def emptyLineAfter (input : String) (p limit : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let mut p := p
  while p < limit do
    if p.get input == '\n' then
      let mut q := p.next input
      while q < limit && (q.get input == ' ' || q.get input == '\t') do q := q.next input
      if q < limit && q.get input == '\n' then return p
    p := p.next input
  return limit

/-- How many lines end between `p` and the last word before it -/
private partial def newlinesBefore (input : String) (p : String.Pos.Raw) : Nat := Id.run do
  let mut p := p
  let mut n := 0
  while p.byteIdx > 0 do
    p := p.prev input
    unless (p.get input).isWhitespace do break
    if p.get input == '\n' then n := n + 1
  return n

private partial def endOfWordBefore (input : String) (p : String.Pos.Raw) : String.Pos.Raw :=
  if p.byteIdx > 0 && ((p.prev input).get input).isWhitespace then endOfWordBefore input (p.prev input) else p

/-- What a definition says. Lean's own forms of it begin with a sign or with `where`, and Lean says what is wrong in them. -/
def definitionBody : Parser :=
  let body := categoryParser `distill_def_body 0
  let said := explained body definitionExamples
  { said with fn := fun c s =>
      let start := s.pos
      let failure (message : String) (pos : String.Pos.Raw) :=
        { s with pos, errorMsg := some { unexpected := message }, stxStack := s.stxStack.push .missing }
      let begins (sign : String) := (String.Pos.Raw.extract c.inputString start (start + sign)) == sign
      let isLean := [":=", "|", "where"].any begins
      -- Another command, or the text below an empty line
      let isOver := (c.fileMap.toPosition start).column == 0 && (newlinesBefore c.inputString start > 1 ||
        !(["We ", "A ", "An ", "Defined "].any begins) && (c.tokens.matchPrefix c.inputString start).isSome)
      if !isLean && (start ≥ c.endPos || isOver) then
        failure s!"what is defined is missing here. It can say: {" | ".intercalate (definitionExamples.map fun e => s!"`{e}`")}" (endOfWordBefore c.inputString start)
      else if isLean then body.fn c s else Id.run do
        let s := said.fn c s
        -- A definition does not go on below an empty line, where the text goes on.
        let stop := emptyLineAfter c.inputString start (if s.pos < c.endPos then s.pos else c.endPos)
        if if s.hasError then stop < s.pos else (s.stxStack.back.getTailPos?).any (stop < ·) then
          return failure (explainUnread c.inputString start stop stop (isOpen := true) (examples := definitionExamples)) stop
        return s }

@[combinator_parenthesizer definitionBody]
def definitionBody.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `distill_def_body 0
@[combinator_formatter definitionBody]
def definitionBody.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.categoryParser.formatter `distill_def_body

scoped syntax (name := dfdField) withPosition(ident " : " (colGt term) (" := " (colGt term))?) : distill_field_decl
scoped syntax (name := dcdCtor)
  "| " ident bracketedBinder* (" : " term)? distill_notation_clause* : distill_ctor_decl

/-- A statement, and the word `proof` -/
def statementAndProof : Parser :=
  explained (many1 (categoryParser `distill_stmt_line 0 <|> categoryParser `distill_claim_line 0) >> symbol "proof")

scoped syntax (name := distillTheoremCmd)
  "distill " "theorem " englishTitleWord+
  statementAndProof distillProofBlock : command
scoped syntax (name := distillLemmaCmd)
  "distill " "lemma " englishTitleWord+
  statementAndProof distillProofBlock : command
scoped syntax (name := distillExampleCmd)
  "distill " "example"
  statementAndProof distillProofBlock : command

scoped syntax (name := distillDefCmd)
  "distill " "def " withPosition((lineEq distill_title_word)+) bracketedBinder* distill_stmt_line*
  distill_notation_clause* (" : " term)? distill_notation_clause*
  definitionBody distill_notation_clause* : command

/-- Words for something that has no definition of its own: "distill phrase / Let a and b be integers. /
We say that a and b are coprime if gcd a b = 1." -/
scoped syntax (name := distillWordsCmd)
  "distill " (&"noun " <|> &"adjective " <|> &"operation " <|> &"phrase ") distill_stmt_line* distill_def_body
  distill_notation_clause* : command

scoped syntax (name := distillStructureCmd)
  "distill " ("structure " <|> "class ") distill_title_word+ bracketedBinder* distill_stmt_line*
  distill_notation_clause* (" extends " sepBy1(term, ", "))? (" : " term)? " where " distill_field_decl* : command

/-- "We define p + q to be …", "We define p ≤ q to mean that …" and "We define the element 0 of Point to be …" for a type that has no such
operation yet. -/
scoped syntax (name := distillInstanceCmd)
  "distill " "instance" (ppSpace ident)? distill_stmt_line*
  atomic("We " &"define ") ((&"the " &"element " num &"of " definedFormulaParser) <|> definedFormulaParser)
  &"to " ((&"be " term) <|> (&"mean " (&"that ")? distill_prop)) distillPeriod : command

scoped syntax (name := distillInductiveCmd)
  "distill " "inductive " distill_title_word+ bracketedBinder* distill_stmt_line*
  (" : " term)? (" where ")? distill_ctor_decl+ : command

/-- What an English declaration has of Lean, for whoever uses it there: `@[distill_signature add_zero' {n : Nat} (h : P n)]`
gives its name, which arguments are implicit, and what the assumptions are called. An assumption is found by what
it says, so other ones can be added before it. -/
syntax (name := distillSignature) "distill_signature" (ppSpace ident)? (ppSpace bracketedBinder)* : attr

/-- Lean can have the operations of a definition in a class of their own, with an instance for each symbol:
`@[distill_operations RingOperations {add mul zero one}]`. These are the names, in the order in which the definition gives the
symbols. Names of the instances come after them, if Lean has not made them up. -/
syntax (name := distillOperations) "distill_operations" (ppSpace ident) (ppSpace "{" ident+ "}")+ : attr

/-- Documentation, attributes and modifiers before a declaration in English. -/
scoped syntax (name := distillModified)
  ((docComment (Lean.Parser.Term.attributes)?) <|> Lean.Parser.Term.attributes)
  (Lean.Parser.Command.visibility)? (Lean.Parser.Command.protected)? (Lean.Parser.Command.noncomputable)?
  lookahead("distill " ("theorem " <|> "lemma " <|> "example" <|> "def " <|> "structure " <|> "class " <|> "inductive " <|> "instance")) command : command

end Distill.English
