import Lean

/-!
# Distill English Syntax (Scoped Compositional Grammar)

Defines Lean-native syntax categories for controlled mathematical English statements and
proof tactics using an orthogonal, compositional design:

1. **Minimal scoped reserved connectives** (`and`, `or`, `by`) stop Lean's greedy `term` parser
   cleanly so `C ⊆ A and C ⊆ B` and `x ∈ A by the definition of subset` never parse as application.
2. **Non-reserved English words** (`&"it"`, `&"be"`, `&"get"`, `&"we"`, `&"So"`, `&"Thus"`,
   `&"Therefore"`, `&"First"`, `&"Case"`, `&"a"`, `&"the"`, `&"of"`, etc.) remain usable as Lean
   identifiers and constructors even when `open Distill.English` is active.
3. **`distill_prop` category** handles mathematical English propositions (`if P, Q`, `P implies Q`,
   `P whenever Q`, `P and Q`, `[either] P or Q`, `P holds`, `x belongs to S`, `there exists ...`).
4. **Compositional sentence layer** (`dtSentence`):
   `(distill_discourse)* distill_clause (distill_link distill_clause)* distillPeriod`
   factors discourse markers (`First,`, `Conversely,`, `Case 1:`, `For the forward inclusion,`,
   `To show P,`, `By <reason>,`), atomic proof clauses (intro, assume, split, conditional, causal,
   claim), and compound-sentence connectors (`;`, `, so`, `, hence`, `, thus`, `, and therefore`,
   `, which means`, `, giving`, `, proving`, etc.) orthogonally instead of duplicating flat rules.
5. **Sentence-final period (`distillPeriod`)**: handles both literal `.` and periods eagerly
   wrapped by Lean's `Term.completion` parser without corrupting field projections like `h.1.`.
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

/-- Run parser `p` bounded to the current sentence (stopping right before the sentence-ending `.`
at bracket-depth 0) so Lean's `term` parser cannot consume `. NextSentence` as a field projection. -/
def untilSentenceDotFn (p : ParserFn) : ParserFn := fun c s =>
  let dotPos := findSentenceDotPos c.inputString s.pos c.endPos
  if h : dotPos ≤ c.endPos then
    let cBounded := c.setEndPos dotPos (Nat.le_trans h c.endPos_valid)
    p cBounded s
  else
    p c s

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
declare_syntax_cat distill_prop (behavior := both)
declare_syntax_cat distill_fact_list (behavior := both)
declare_syntax_cat distill_reason
declare_syntax_cat distill_stmt_line
declare_syntax_cat distill_notation_clause (behavior := both)
declare_syntax_cat distill_def_body
declare_syntax_cat distill_field_decl
declare_syntax_cat distill_ctor_decl
declare_syntax_cat distill_discourse (behavior := symbol)
declare_syntax_cat distill_let_tail (behavior := both)
declare_syntax_cat distill_assume_mod
declare_syntax_cat distill_clause (behavior := symbol)
declare_syntax_cat distill_subclause (behavior := both)
declare_syntax_cat distill_link
declare_syntax_cat distill_sent_body (behavior := both)
declare_syntax_cat distill_sentence (behavior := both)

/-! ## 1. Registry Vocabulary Tokens (2 rules) -/

scoped syntax (name := dtwWord)
  (atomic(ident noWs "-" noWs ident) <|> ident <|> &"of" <|> &"the" <|> &"a" <|> &"an" <|> "and" <|> "or"
   <|> "for" <|> "by" <|> "in" <|> "with" <|> "from" <|> "to" <|> "if" <|> "then") : distill_title_word

scoped syntax (name := dpwWord)
  (atomic(ident noWs "-" noWs ident) <|> ident <|> &"of" <|> &"the" <|> &"a" <|> &"an"
   <|> "and" <|> "or" <|> "for" <|> "by" <|> "in" <|> "with" <|> "from" <|> "to"
   <|> "if" <|> "then" <|> "notation" <|> "inductive") : distill_phrase_word

/-! ## 2. Variable Lists & Fact Lists (4 rules) -/

scoped syntax (name := dvlMore)
  ident (atomic(", " "and ") <|> " and " <|> ", ") distill_var_list : distill_var_list
scoped syntax (name := dvlSingle) ident : distill_var_list

scoped syntax (name := dflCons)
  atomic(term (" holds")?
    (atomic(", " "and " notFollowedBy(&"therefore" <|> &"thus" <|> &"hence" <|> &"let" <|> &"pick" <|> &"take" <|> &"choose" <|> &"fix" <|> &"suppose" <|> &"assume"))
     <|> " and "
     <|> atomic(", " lookahead(term ", "))))
  distill_fact_list : distill_fact_list
scoped syntax (name := dflExists)
  atomic(&"there " "exists ") (&"an " <|> &"some " <|> &"a ")? (&"element ")? ident
  &"such " &"that " distill_prop : distill_fact_list
scoped syntax (name := dflSingle) (priority := low) term (" holds")? : distill_fact_list

/-! ## 3. Propositions (8 compositional rules) -/

scoped syntax (name := dpIf) "if " term ", " ("then ")? distill_prop : distill_prop
scoped syntax (name := dpForEvery)
  "for " (&"every " <|> &"all " <|> &"any ") ident ", " distill_prop : distill_prop
scoped syntax (name := dpExists)
  atomic(&"there " "exists ") (&"an " <|> &"some " <|> &"a ")? (&"element ")? ident
  &"such " &"that " distill_prop : distill_prop
scoped syntax (name := dpImplies)
  atomic(term " implies ") distill_prop : distill_prop
scoped syntax (name := dpWhenever)
  atomic(term " whenever ") distill_prop : distill_prop
scoped syntax (name := dpAnd)
  atomic(term (" holds")? " and " notFollowedBy(&"therefore" <|> &"thus" <|> &"hence"))
  distill_prop : distill_prop
scoped syntax (name := dpOr)
  (&"either ")? atomic(term " or ") distill_prop : distill_prop
scoped syntax (name := dpBothAnd)
  &"both " term " and " distill_prop : distill_prop
scoped syntax (name := dpBelongs)
  atomic(term:max (&" belongs " "to " <|> " in ")) term : distill_prop
scoped syntax (name := dpNotBelongs)
  atomic(term:max &" does " &"not " &"belong " "to ") term : distill_prop
scoped syntax (name := dpExistsIn)
  atomic(&"there " "exists ") (&"an " <|> &"some " <|> &"a ")? (&"element ")? ident " ∈ " term
  (&" such " &"that " distill_prop)? : distill_prop
scoped syntax (name := dpExistsBelongs)
  atomic(&"there " "exists ") (&"an " <|> &"some " <|> &"a ")? &"element " &"belonging " "to " term : distill_prop
scoped syntax (name := dpAndChain)
  atomic(term ", " term ", " "and ") distill_prop : distill_prop
scoped syntax (name := dpTerm) (priority := low) term (" holds")? : distill_prop

/-! ## 4. Justifications (1 rule) -/

scoped syntax (name := drBy)
  "by " ((&"the ")? &"definition " &"of ")? distill_phrase_word+ : distill_reason

/-! ## 5. Statement Lines & `distill theorem` Command (5 rules) -/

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
scoped syntax (name := dcdCtor) "| " ident bracketedBinder* (" : " term)? : distill_ctor_decl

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

/-! ## 6. Discourse & Justification Prefixes (4 rules) -/

scoped syntax (name := ddIffDir)
  (atomic("(" "⇒" ")") <|> atomic("(" "⇐" ")")) : distill_discourse

scoped syntax (name := ddMarker)
  (atomic(&"First" ", ") <|> atomic(&"Second" ", ") <|> atomic(&"Third" ", ")
   <|> atomic(&"Next" ", ") <|> atomic(&"Now" ", ") <|> atomic(&"Finally" ", ")
   <|> atomic(&"Conversely" ", ") <|> atomic(&"Similarly" ", ") <|> atomic(&"Likewise" ", ")
   <|> atomic(&"Symmetrically" ", ") <|> atomic(&"Indeed" ", ") <|> atomic(&"In " &"particular" ", ")
   <|> atomic(&"Now ")
   <|> atomic(&"Clearly" ", ") <|> atomic(&"Obviously" ", ")
   <|> atomic(&"Moreover" ", ") <|> atomic(&"Also" ", ") <|> atomic(&"Furthermore" ", ")
   <|> atomic(&"However" ", ") <|> atomic(&"Here" ", ")
   <|> atomic(&"Case " num (" (" term ")")? ": ")
   <|> atomic(&"Base " &"case" (" (" term ")")? (":" <|> ", "))
   <|> atomic(&"In " &"the " &"base " &"case" (", ")?)
   <|> atomic(&"Inductive " &"step" (" (" term ")")? (":" <|> ", "))
   <|> atomic(&"In " &"the " &"inductive " &"step" (", ")?)
   <|> atomic(&"In " (&"either " <|> &"both ") (&"case" <|> &"cases") (", ")?)
   <|> atomic(&"In " &"the " (&"first " <|> &"second " <|> &"other ") &"case" ", ")
   <|> atomic(&"For " &"the " (&"forward " <|> &"reverse " <|> &"opposite " <|> &"second " <|> &"first ")
        (&"inclusion" <|> &"direction") ", ")
   <|> atomic(&"For " &"the " (&"converse" <|> &"second") ", ")) : distill_discourse

scoped syntax (name := ddToShow)
  &"To " (&"show " <|> &"prove ") (distill_prop <|> distill_phrase_word+) ", " : distill_discourse

scoped syntax (name := ddByReason)
  atomic((&"By " <|> "by " <|> &"Using " <|> &"using " <|> &"Applying " <|> &"applying " <|> &"Unfolding " <|> &"unfolding ")
  notFollowedBy(&"reflexivity" <|> &"induction"))
  ((&"the ")? &"definition " &"of ")? distill_phrase_word+ (", ")? : distill_discourse

/-! ## 7. Compositional Core Clauses (6 families) -/

-- Typed / witness / element tails for `dcLetVar` (explicit syntax kinds, zero text-based dispatch)
scoped syntax (name := dltTyped) " : " term : distill_let_tail
scoped syntax (name := dltWitness)
  atomic((&" be " (&"an " <|> &"any ")? (&"arbitrary " <|> &"any ")? (&"element ")?)?
    (&"such " &"that " <|> " with " <|> " where ")) distill_prop : distill_let_tail
scoped syntax (name := dltElement)
  &" be " (&"an " <|> &"any ")? (&"arbitrary " <|> &"any ")? &"element" (&" of " term)? : distill_let_tail

-- Assumption modifiers for `dcAssume` (explicit syntax kinds, zero text-based dispatch)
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
  (&"Suppose " <|> &"suppose " <|> &"Assume " <|> &"assume ") (distill_assume_mod)? (&"that ")?
  distill_prop : distill_clause

-- (c) Reduce goal / split: `It suffices to show [that] P`, `We show/prove/apply <target>`
scoped syntax (name := dcSuffices)
  (&"It " <|> &"it ") &"suffices " "to " (&"show " <|> &"prove " <|> &"establish ") (&"that ")?
  distill_prop : distill_clause

scoped syntax (name := dcSplitGoal)
  (&"We " <|> &"we ") (&"show " <|> &"prove " <|> &"establish " <|> &"check " <|> &"apply " <|> &"consider ")
  (atomic(term " and " term) <|> distill_phrase_word+) : distill_clause

-- (d) Cases & conditional branches
scoped syntax (name := dcIfThen)
  (&"If " <|> "if ") (&"instead ")? distill_prop ", " ("then ")? distill_discourse* distill_subclause : distill_clause

scoped syntax (name := dcOtherwise)
  (&"Otherwise" <|> &"otherwise") (", ")? distill_subclause : distill_clause

scoped syntax (name := dcEitherCase)
  &"Either " term ", " "in " &"which " &"case " distill_subclause ", "
  "or " term ", " "in " &"which " &"case " distill_subclause : distill_clause

-- (e) Justified forward claim: `Because/Since/From <facts>, [verb] <prop> [<reason>]`
scoped syntax (name := dcClaim)
  (&"Because " <|> &"because " <|> &"Since " <|> &"since " <|> &"As " <|> &"as "
   <|> atomic(&"Given " (&"that ")?) <|> atomic(&"given " (&"that ")?)
   <|> &"From " <|> &"from " <|> &"Combining " <|> &"combining "
   <|> atomic(&"Together " "with ") <|> atomic(&"together " "with "))
  notFollowedBy(ident &"was ")
  distill_fact_list (", ")?
  (("we " (&"also " <|> &"immediately " <|> &"certainly " <|> &"must ")?
      (&"have " <|> &"get " <|> &"obtain " <|> &"conclude " <|> &"deduce " <|> &"know " <|> &"see " <|> &"find ") (&"that ")?)
   <|> (&"it " &"follows " (&"immediately ")? (&"that ")?)
   <|> (&"this " (&"gives " <|> &"yields "))
   <|> ("gives " <|> "yields "))?
  distill_prop (distill_reason)? : distill_clause

-- (f) Concluding / forward claim: `Since x was arbitrary, P` / `Therefore/Thus/Hence/So/Then/We have P [<reason>]`
scoped syntax (name := dcSinceArb)
  (&"Since " <|> &"Because " <|> &"As " <|> atomic(&"Given " (&"that ")?)) ident &"was " &"arbitrary" ", "
  ("we " (&"conclude " <|> &"have ") (&"that ")?)? distill_prop : distill_clause

scoped syntax (name := dcConclude)
  ((&"Then" <|> &"then" <|> &"Thus" <|> &"thus" <|> &"So" <|> &"so"
    <|> &"Hence" <|> &"hence" <|> &"Therefore" <|> &"therefore"
    <|> &"Consequently" <|> &"consequently"
    <|> ((&"Note " <|> &"note " <|> &"Notice " <|> &"notice " <|> &"Observe " <|> &"observe " <|> &"Recall " <|> &"recall ") (&"that ")?)
    <|> (&"We " (&"also " <|> &"immediately " <|> &"certainly ")?
          (&"have " <|> &"conclude " <|> &"obtain " <|> &"get " <|> &"know " <|> &"see " <|> &"note " <|> &"observe ") (&"that ")?)
    <|> ("we " (&"also " <|> &"immediately " <|> &"certainly ")?
          (&"have " <|> &"conclude " <|> &"obtain " <|> &"get ") (&"that ")?)) (", ")?)
  (&"again " <|> &"certainly " <|> &"clearly " <|> &"immediately ")?
  distill_prop (distill_reason)? : distill_clause

-- (g) Induction, reflexivity, equational rewriting, and explicit case-split clauses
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

/-! ## 8. Subclauses & Connectives (6 rules) -/

scoped syntax (name := dscClause) distill_clause : distill_subclause
-- Justified `(priority := low)`: structured clauses (`Let`, `Suppose`, `Because`, `Therefore`)
-- must take precedence over a bare `term` inside `distill_subclause`.
scoped syntax (name := dscBareClaim) (priority := low)
  distill_prop (distill_reason)? : distill_subclause

scoped syntax (name := dlSemi) "; " : distill_link
scoped syntax (name := dlColon) ": " : distill_link
scoped syntax (name := dlConseq)
  ((atomic(", " (&"so " <|> &"hence " <|> &"thus " <|> &"whence "
                 <|> &"giving " <|> &"yielding " <|> &"proving " <|> &"showing "))
    <|> " so ")
   (&"again " <|> &"certainly " <|> &"clearly " <|> &"immediately ")?) : distill_link
scoped syntax (name := dlAnd)
  atomic((", ")? "and " (&"therefore " <|> &"thus " <|> &"hence ")?) : distill_link
scoped syntax (name := dlWhichMeans)
  atomic(", " &"which " &"means " (&"that ")?) : distill_link

/-! ## 9. Compositional Sentence & Paragraph Entrypoint -/

scoped syntax (name := dsbPrefixed)
  lookahead(
    &"First" <|> &"Second" <|> &"Third" <|> &"Next" <|> &"Now" <|> &"Finally"
    <|> &"Conversely" <|> &"Similarly" <|> &"Likewise" <|> &"Symmetrically"
    <|> &"Indeed" <|> &"Clearly" <|> &"Obviously" <|> &"Moreover" <|> &"Also" <|> &"Furthermore" <|> &"However" <|> &"Here"
    <|> &"In" <|> &"For" <|> &"Case" <|> &"Base" <|> &"Inductive" <|> &"To"
    <|> &"By" <|> "by" <|> &"Using" <|> &"using" <|> &"Applying" <|> &"applying" <|> &"Unfolding" <|> &"unfolding" <|> "("
  )
  distill_discourse+ distill_subclause (distill_link distill_subclause)* : distill_sent_body

scoped syntax (name := dsbPlain)
  lookahead(
    &"Let" <|> &"let" <|> &"Take" <|> &"take" <|> &"Pick" <|> &"pick" <|> &"Fix" <|> &"fix" <|> &"Choose" <|> &"choose" <|> &"Consider" <|> &"consider"
    <|> &"Suppose" <|> &"suppose" <|> &"Assume" <|> &"assume"
    <|> &"We" <|> &"we" <|> &"It" <|> &"it"
    <|> &"If" <|> &"Otherwise" <|> &"otherwise" <|> &"Either"
    <|> &"Since" <|> &"since" <|> &"Because" <|> &"because" <|> &"As" <|> &"as" <|> &"Given" <|> &"given" <|> &"From" <|> &"from" <|> &"Combining" <|> &"combining" <|> &"Together" <|> &"together"
    <|> &"Then" <|> &"then" <|> &"Thus" <|> &"thus" <|> &"So" <|> &"so"
    <|> &"Hence" <|> &"hence" <|> &"Therefore" <|> &"therefore" <|> &"Consequently" <|> &"consequently"
    <|> &"Note" <|> &"note" <|> &"Notice" <|> &"notice" <|> &"Observe" <|> &"observe" <|> &"Recall" <|> &"recall"
    <|> &"This" <|> &"this" <|> &"Contradiction" <|> &"Proceed" <|> &"Rewriting" <|> &"rewriting" <|> &"There" <|> &"Base" <|> &"Inductive" <|> "By" <|> "by"
  )
  distill_clause (distill_link distill_subclause)* : distill_sent_body

def distillSentBody : Parser where
  fn := untilSentenceDotFn (categoryParser `distill_sent_body 0).fn
  info := { firstTokens := .unknown }

@[combinator_parenthesizer distillSentBody]
def distillSentBody.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

@[combinator_formatter distillSentBody]
def distillSentBody.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous

scoped syntax (name := dsSentence)
  lookahead(
    &"First" <|> &"Second" <|> &"Third" <|> &"Next" <|> &"Now" <|> &"Finally"
    <|> &"Conversely" <|> &"Similarly" <|> &"Likewise" <|> &"Symmetrically"
    <|> &"Indeed" <|> &"Clearly" <|> &"Obviously" <|> &"Moreover" <|> &"Also" <|> &"Furthermore" <|> &"However" <|> &"Here"
    <|> &"In" <|> &"For" <|> &"Case" <|> &"Base" <|> &"Inductive" <|> &"To"
    <|> &"By" <|> "by" <|> &"Using" <|> &"using" <|> &"Applying" <|> &"applying" <|> &"Unfolding" <|> &"unfolding" <|> "("
    <|> &"Let" <|> &"let" <|> &"Take" <|> &"take" <|> &"Pick" <|> &"pick" <|> &"Fix" <|> &"fix" <|> &"Choose" <|> &"choose" <|> &"Consider" <|> &"consider"
    <|> &"Suppose" <|> &"suppose" <|> &"Assume" <|> &"assume"
    <|> &"We" <|> &"we" <|> &"It" <|> &"it"
    <|> &"If" <|> &"Otherwise" <|> &"otherwise" <|> &"Either"
    <|> &"Since" <|> &"since" <|> &"Because" <|> &"because" <|> &"As" <|> &"as" <|> &"Given" <|> &"given" <|> &"From" <|> &"from" <|> &"Combining" <|> &"combining" <|> &"Together" <|> &"together"
    <|> &"Then" <|> &"then" <|> &"Thus" <|> &"thus" <|> &"So" <|> &"so"
    <|> &"Hence" <|> &"hence" <|> &"Therefore" <|> &"therefore" <|> &"Consequently" <|> &"consequently"
    <|> &"Note" <|> &"note" <|> &"Notice" <|> &"notice" <|> &"Observe" <|> &"observe" <|> &"Recall" <|> &"recall"
    <|> &"This" <|> &"this" <|> &"Contradiction" <|> &"Proceed" <|> &"Rewriting" <|> &"rewriting" <|> &"There"
  )
  distillSentBody distillPeriod : distill_sentence

-- Justified `(priority := low)` so standard Lean tactics (`let`, `have`, `if`, `by`, etc.)
-- always take precedence over English proof sentences/paragraphs.
scoped syntax (name := dtSentence) (priority := low)
  lookahead(
    &"First" <|> &"Second" <|> &"Third" <|> &"Next" <|> &"Now" <|> &"Finally"
    <|> &"Conversely" <|> &"Similarly" <|> &"Likewise" <|> &"Symmetrically"
    <|> &"Indeed" <|> &"Clearly" <|> &"Obviously" <|> &"Moreover" <|> &"Also" <|> &"Furthermore" <|> &"However" <|> &"Here"
    <|> &"In" <|> &"For" <|> &"Case" <|> &"Base" <|> &"Inductive" <|> &"To"
    <|> &"By" <|> "by" <|> &"Using" <|> &"using" <|> &"Applying" <|> &"applying" <|> &"Unfolding" <|> &"unfolding" <|> "("
    <|> &"Let" <|> &"let" <|> &"Take" <|> &"take" <|> &"Pick" <|> &"pick" <|> &"Fix" <|> &"fix" <|> &"Choose" <|> &"choose" <|> &"Consider" <|> &"consider"
    <|> &"Suppose" <|> &"suppose" <|> &"Assume" <|> &"assume"
    <|> &"We" <|> &"we" <|> &"It" <|> &"it"
    <|> &"If" <|> &"Otherwise" <|> &"otherwise" <|> &"Either"
    <|> &"Since" <|> &"since" <|> &"Because" <|> &"because" <|> &"As" <|> &"as" <|> &"Given" <|> &"given" <|> &"From" <|> &"from" <|> &"Combining" <|> &"combining" <|> &"Together" <|> &"together"
    <|> &"Then" <|> &"then" <|> &"Thus" <|> &"thus" <|> &"So" <|> &"so"
    <|> &"Hence" <|> &"hence" <|> &"Therefore" <|> &"therefore" <|> &"Consequently" <|> &"consequently"
    <|> &"Note" <|> &"note" <|> &"Notice" <|> &"notice" <|> &"Observe" <|> &"observe" <|> &"Recall" <|> &"recall"
    <|> &"This" <|> &"this" <|> &"Contradiction" <|> &"Proceed" <|> &"Rewriting" <|> &"rewriting" <|> &"There"
  )
  distillSentBody distillPeriod distill_sentence* : tactic

end Distill.English
