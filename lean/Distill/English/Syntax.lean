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
   `P and Q`, `[either] P or Q`, `P holds`, `x belongs to S`, `there exists ...`).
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

/-- Words allowed in a multi-word `distill theorem <title>` header. -/
declare_syntax_cat distill_title_word

/-- English binder lists: `A`, `A and B`, `A, B, and C`, etc. -/
declare_syntax_cat distill_var_list

/-- Mathematical propositions in English sentences (`if P, Q`, `P implies Q`, `P and Q`, etc.). -/
declare_syntax_cat distill_prop (behavior := both)

/-- Tail of a conjunction of English facts (`and Q`, `, and Q`, `, Q, and R`). -/
declare_syntax_cat distill_fact_tail

/-- Conjunction of English facts (`P`, `P and Q`, `P, Q, and R`). -/
declare_syntax_cat distill_fact_list

/-- English justification clauses (`by the definition of subset`, `by extensionality`, etc.). -/
declare_syntax_cat distill_reason

/-- Individual sentences inside a `distill theorem` statement header. -/
declare_syntax_cat distill_stmt_line

/-- Single word (including hyphenated words like `set-builder`) in a concept/theorem phrase. -/
declare_syntax_cat distill_phrase_word

/-- Optional discourse / case / goal-framing / reason lead-in prefix for a proof sentence. -/
declare_syntax_cat distill_discourse (behavior := symbol)

/-- An atomic English proof clause (without trailing period). -/
declare_syntax_cat distill_clause (behavior := symbol)
declare_syntax_cat distill_subclause (behavior := both)

/-- Compound-sentence connector linking two `distill_clause`s (`;`, `, so`, `, hence`, etc.). -/
declare_syntax_cat distill_link

/-! ## Title & Phrase Words (aligned with `distill_attr_word`) -/

scoped syntax ident : distill_title_word
scoped syntax &"of" : distill_title_word
scoped syntax &"the" : distill_title_word
scoped syntax &"a" : distill_title_word
scoped syntax &"an" : distill_title_word
scoped syntax "and" : distill_title_word
scoped syntax "or" : distill_title_word
scoped syntax "for" : distill_title_word
scoped syntax "by" : distill_title_word
scoped syntax "in" : distill_title_word
scoped syntax "with" : distill_title_word
scoped syntax "from" : distill_title_word
scoped syntax "to" : distill_title_word
scoped syntax "if" : distill_title_word
scoped syntax "then" : distill_title_word

scoped syntax (priority := high) atomic(ident noWs "-" noWs ident) : distill_phrase_word
scoped syntax ident : distill_phrase_word
scoped syntax &"of" : distill_phrase_word
scoped syntax &"the" : distill_phrase_word
scoped syntax &"a" : distill_phrase_word
scoped syntax &"an" : distill_phrase_word
scoped syntax "and" : distill_phrase_word
scoped syntax "or" : distill_phrase_word
scoped syntax "for" : distill_phrase_word
scoped syntax "by" : distill_phrase_word
scoped syntax "in" : distill_phrase_word
scoped syntax "with" : distill_phrase_word
scoped syntax "from" : distill_phrase_word
scoped syntax "to" : distill_phrase_word
scoped syntax "if" : distill_phrase_word
scoped syntax "then" : distill_phrase_word
scoped syntax "notation" : distill_phrase_word

/-! ## Variable Lists (`A`, `A and B`, `A, B, and C`) -/

scoped syntax (name := dvlSingle) ident : distill_var_list
scoped syntax (name := dvlAnd) ident " and " ident : distill_var_list
scoped syntax (name := dvlCommaAnd) ident ", " "and " ident : distill_var_list
scoped syntax (name := dvlCons) ident ", " distill_var_list : distill_var_list

/-! ## Propositions (`distill_prop`) -/

scoped syntax (name := dpIfComma) "if " term ", " distill_prop : distill_prop
scoped syntax (name := dpIfCommaThen) "if " term ", " "then " distill_prop : distill_prop
scoped syntax (name := dpForEvery)
  "for " (&"every " <|> &"all " <|> &"any ") ident ", " distill_prop : distill_prop
scoped syntax (name := dpExistsSuchThat)
  &"there " &"exists " (&"an " <|> &"some " <|> &"a ")? (&"element ")? ident
  &" such " &"that " distill_prop : distill_prop
scoped syntax (name := dpExistsIn) (priority := high)
  &"there " &"exists " (&"an " <|> &"some " <|> &"a ")? &"element "
  ((&"belonging " "to ") <|> "in ") term : distill_prop
scoped syntax (name := dpExistsAnd) (priority := high + 1)
  &"there " &"exists " (&"an " <|> &"some " <|> &"a ")? &"element "
  ((&"belonging " "to ") <|> "in ") term " and " distill_prop : distill_prop
scoped syntax (name := dpBelongsBoth) (priority := high)
  atomic(ident &" belongs " "to " &"both ") term " and " term : distill_prop
scoped syntax (name := dpBelongsSimul) (priority := high)
  atomic(ident &" belongs " &"simultaneously " "to ") term ", " term ", " "and " term : distill_prop
scoped syntax (name := dpBelongsTo) (priority := high)
  atomic(ident &" belongs " "to ") term : distill_prop
scoped syntax (name := dpImplies) (priority := high)
  atomic(term " implies ") distill_prop : distill_prop
scoped syntax (name := dpWhenever) (priority := high)
  atomic(term " whenever ") distill_prop : distill_prop
scoped syntax (name := dpBothHold) (priority := high)
  atomic(term " and " term " both " &"hold") : distill_prop
scoped syntax (name := dpTripleAnd) (priority := high)
  atomic(term ", " notFollowedBy(&"so" <|> &"hence" <|> &"thus" <|> &"whence" <|> &"which" <|> &"giving" <|> &"yielding" <|> &"proving" <|> &"showing") term ", " "and "
    notFollowedBy(&"therefore" <|> &"thus" <|> &"hence" <|> &"let" <|> &"pick" <|> &"take" <|> &"choose" <|> &"fix" <|> &"suppose" <|> &"assume" <|> &"together"))
  distill_prop : distill_prop
scoped syntax (name := dpBelongsWhenever) (priority := high + 1)
  atomic(ident &" belongs " "to " term " whenever ") distill_prop : distill_prop
scoped syntax (name := dpAnd)
  atomic(term (" holds")? " and " notFollowedBy(&"therefore" <|> &"thus" <|> &"hence"))
  distill_prop : distill_prop
scoped syntax (name := dpOr) (&"either ")? atomic(term " or ") distill_prop : distill_prop
scoped syntax (name := dpTermHolds) (priority := high) atomic(term " holds") : distill_prop
scoped syntax (name := dpTerm) term : distill_prop

/-! ## Fact Lists (`C ⊆ A and x ∈ C`, `P, Q, and R`) -/

scoped syntax (name := dftAnd) " and " term (distill_fact_tail)? : distill_fact_tail
scoped syntax (name := dftCommaAnd)
  atomic(", " "and " notFollowedBy(&"therefore" <|> &"thus" <|> &"hence" <|> &"let" <|> &"pick" <|> &"take" <|> &"choose" <|> &"fix" <|> &"suppose" <|> &"assume" <|> &"together") term) : distill_fact_tail
scoped syntax (name := dftComma) atomic(", " term distill_fact_tail) : distill_fact_tail

scoped syntax (name := dflList) term (" holds")? (distill_fact_tail)? : distill_fact_list

/-! ## Reasons (`by the definition of subset`, `by extensionality`, `by <name>`) -/

scoped syntax (name := drDefOf) "by " &"the " &"definition " &"of " distill_phrase_word+ : distill_reason
scoped syntax (name := drDefOfNoThe) "by " &"definition " &"of " distill_phrase_word+ : distill_reason
scoped syntax (name := drByPhrase) "by " distill_phrase_word+ : distill_reason

/-! ## Statement Lines (`Let ... .`, `Suppose ... .`, `Then ... .`) -/

scoped syntax (name := dsLetType)
  "Let " distill_var_list &" be " (&"a " <|> &"an ")? ident distillPeriod : distill_stmt_line

scoped syntax (name := dsLetTyped)
  "Let " distill_var_list " : " term distillPeriod : distill_stmt_line

scoped syntax (name := dsSuppose)
  ("Suppose " <|> "Assume ") (&"that ")? distill_fact_list distillPeriod : distill_stmt_line

scoped syntax (name := dsThen)
  "Then " distill_prop distillPeriod : distill_stmt_line

/-! ## Top-Level `distill theorem` Command -/

scoped syntax (name := distillTheoremCmd)
  "distill " "theorem " distill_title_word+
  distill_stmt_line+
  "proof"
  Lean.Parser.Tactic.tacticSeq : command

/-! ## Compositional Proof Sentence Building Blocks -/

-- 1. Discourse / Case / Goal-Framing / Reason Prefixes (`distill_discourse`)

scoped syntax (name := ddMarker)
  (atomic(&"First" ", ") <|> atomic(&"Second" ", ") <|> atomic(&"Third" ", ")
   <|> atomic(&"Next" ", ") <|> atomic(&"Now" ", ") <|> atomic(&"Finally" ", ")
   <|> atomic(&"Conversely" ", ") <|> atomic(&"Similarly" ", ") <|> atomic(&"Likewise" ", ")
   <|> atomic(&"Symmetrically" ", ") <|> atomic(&"Indeed" ", ") <|> atomic(&"In " &"particular" ", ")
   <|> atomic(&"Now ")) : distill_discourse

scoped syntax (name := ddDirection)
  (atomic("(" "⇒" ")") <|> atomic("(" "⇐" ")")) : distill_discourse

scoped syntax (name := ddForInclusion)
  &"For " &"the "
    (&"forward " <|> &"reverse " <|> &"opposite " <|> &"second " <|> &"first ")
    (&"inclusion" <|> &"direction") ", " : distill_discourse

scoped syntax (name := ddForConverse)
  (atomic(&"For " &"the " &"converse" ", ") <|> atomic(&"For " &"the " &"second" ", ")) : distill_discourse

scoped syntax (name := ddCaseNum)
  &"Case " num ": " : distill_discourse

scoped syntax (name := ddToShow)
  &"To " (&"show " <|> &"prove ") distill_prop ", " : distill_discourse

scoped syntax (name := ddByDef) (priority := high)
  &"By " (&"the ")? &"definition " &"of " distill_phrase_word+ ", " : distill_discourse

scoped syntax (name := ddByDefLower) (priority := high)
  "by " (&"the ")? &"definition " &"of " distill_phrase_word+ ", " : distill_discourse

scoped syntax (name := ddByPhrase)
  &"By " distill_phrase_word+ ", " : distill_discourse

-- 2. Atomic Proof Clauses (`distill_clause`)

/-- `Let x ∈ C` / `take any x ∈ A` / `pick an arbitrary x ∈ A ∪ B` / `Fix such a witness x ∈ A` -/
scoped syntax (name := dcLetMem)
  (&"Let " <|> &"let " <|> &"Take " <|> &"take " <|> &"Pick " <|> &"pick "
   <|> &"Fix " <|> &"fix " <|> &"Choose " <|> &"choose ")
  (&"such " &"a " &"witness ")? (&"an " <|> &"any ")? (&"arbitrary " <|> &"any ")?
  (&"element ")? ident " ∈ " term : distill_clause

/-- `Let x be an arbitrary element of A` / `Let x be any element such that x ∈ B` /
    `Let x be an arbitrary element and suppose x ∈ A` / `Let x be any element` -/
scoped syntax (name := dcLetArbOf)
  (&"Let " <|> &"let " <|> &"Take " <|> &"take ") ident &" be " (&"an " <|> &"any ")?
  (&"arbitrary " <|> &"any ")? &"element " &"of " term : distill_clause

scoped syntax (name := dcLetArbSuchThat)
  (&"Let " <|> &"let " <|> &"Take " <|> &"take ") ident &" be " (&"an " <|> &"any ")?
  (&"arbitrary " <|> &"any ")? &"element " &"such " &"that " ident " ∈ " term : distill_clause

scoped syntax (name := dcLetArbAndAssume)
  (&"Let " <|> &"let " <|> &"Take " <|> &"take ") ident &" be " (&"an " <|> &"any ")?
  (&"arbitrary " <|> &"any ")? &"element "
  " and " (&"suppose " <|> &"assume ") (&"that ")? ident " ∈ " term : distill_clause

scoped syntax (name := dcLetArbBare)
  (&"Let " <|> &"let " <|> &"Take " <|> &"take ") ident &" be " (&"an " <|> &"any ")?
  (&"arbitrary " <|> &"any ")? &"element" : distill_clause

/-- `Suppose [first] [that] P [and Q]` / `Assume [that] P [and Q]` -/
scoped syntax (name := dcAssumeProp) (priority := high)
  (&"Suppose " <|> &"suppose " <|> &"Assume " <|> &"assume ") (&"first ")? (&"that ")?
  distill_prop : distill_clause

/-- `We show/prove/establish/check both inclusions [directly | step by step]` /
    `We prove equality by double inclusion` / `To prove equality of the two sets, we establish mutual inclusion` -/
scoped syntax (name := dcBothInclusions) (priority := high)
  (&"We " <|> &"we ") (&"show " <|> &"prove " <|> &"establish " <|> &"check ")
     ((&"both " &"inclusions") <|> (&"mutual " &"inclusion")
      <|> (&"equality " "by " &"double " &"inclusion"))
     (&" directly" <|> (&" step " "by " &"step"))? : distill_clause

scoped syntax (name := dcToProveEquality) (priority := high)
  &"To " &"prove " &"equality " &"of " &"the " &"two " &"sets" ", "
  &"we " (&"show " <|> &"prove " <|> &"establish ") &"mutual " &"inclusion" : distill_clause

/-- `We prove both directions of the equivalence` / `We prove each implication separately` -/
scoped syntax (name := dcBothDirections) (priority := high)
  &"We " (&"show " <|> &"prove ")
    ((&"both " &"directions " &"of " &"the " &"equivalence")
     <|> (&"each " &"implication " &"separately")) : distill_clause

/-- `We show A ∩ A ⊆ A and A ⊆ A ∩ A` -/
scoped syntax (name := dcShowConj) (priority := low)
  &"We " (&"show " <|> &"prove " <|> &"establish ")
  notFollowedBy(&"both " <|> &"mutual " <|> &"equality " <|> &"each ")
  term " and " term : distill_clause

/-- `It suffices to show/establish [that] P` -/
scoped syntax (name := dcSuffices)
  (&"It " <|> &"it ") &"suffices " "to " (&"show " <|> &"establish ") (&"that ")?
  distill_prop : distill_clause

/-- `There are two cases` / `Because P, we consider two cases` -/
scoped syntax (name := dcWeApplyExt) (priority := high)
  &"We " &"apply " &"extensionality" : distill_clause

scoped syntax (name := dcTwoCases)
  &"There " &"are " &"two " &"cases" : distill_clause
scoped syntax (name := dcBecauseTwoCases) (priority := high)
  (&"Because " <|> &"Since ") term ", " &"we " &"consider " &"two " &"cases" : distill_clause

/-- `If [instead] P, [then] <clause>` -/
scoped syntax (name := dcIfThen)
  (&"If " <|> "if ") (&"instead ")? distill_prop ", " ("then ")? distill_subclause : distill_clause

/-- `Otherwise[,] <clause>` -/
scoped syntax (name := dcOtherwise)
  (&"Otherwise" <|> &"otherwise") (", ")? distill_subclause : distill_clause

/-- `Either P, in which case <clause>, or Q, in which case <clause>` -/
scoped syntax (name := dcEitherInCase) (priority := high)
  &"Either " term ", " "in " &"which " &"case " distill_subclause ", "
  "or " term ", " "in " &"which " &"case " distill_subclause (distill_link distill_subclause)* : distill_clause

/-- `Since x was arbitrary, [we conclude [that]] P` -/
scoped syntax (name := dcSinceArb) (priority := high)
  &"Since " ident &"was " &"arbitrary" ", "
  ("we " (&"conclude " <|> &"have ") (&"that ")?)? distill_prop : distill_clause

/-- Causal forward step: `Because/Since/From/Together with/Combining <facts>[,] [verb] <prop> [<reason>]` -/
scoped syntax (name := dcCausal)
  (&"Because " <|> &"because " <|> &"Since " <|> &"since "
   <|> &"From " <|> &"from " <|> (&"Together " "with ") <|> (&"together " "with ")
   <|> atomic((&"Combining " <|> &"combining ") notFollowedBy(&"the" <|> &"both")))
  distill_fact_list (", ")?
  (("we " (&"also " <|> &"immediately " <|> &"certainly " <|> &"must ")?
      (&"have " <|> &"get " <|> &"obtain " <|> &"conclude " <|> &"deduce " <|> &"form ") (&"that ")?)
   <|> (&"it " &"follows " (&"immediately ")? (&"that ")?)
   <|> (&"this " (&"gives " <|> &"yields "))
   <|> ("gives " <|> "yields "))?
  distill_prop (distill_reason)? : distill_clause

/-- `Using this element x, <prop>` -/
scoped syntax (name := dcUsingWitness)
  &"Using " &"this " (&"element ")? ident ", " distill_prop : distill_clause

/-- `Applying our assumption gives <prop>` -/
scoped syntax (name := dcApplyingAssumption)
  &"Applying " (&"our " <|> &"the ")? &"assumption " (&"gives " <|> &"yields ") distill_prop : distill_clause

/-- `Combining the two/both inclusions yields/gives <prop>` -/
scoped syntax (name := dcCombiningIncl) (priority := high)
  (&"Combining " <|> &"combining ") ((&"the " &"two ") <|> &"both ") (&"inclusions ")?
  (&"yields " <|> &"gives ") distill_prop : distill_clause

/-- `Therefore/Thus/Hence the two sets are equal` -/
scoped syntax (name := dcSetsEqual) (priority := high)
  (&"Therefore" <|> &"Thus" <|> &"Hence") (", ")? &"the " &"two " &"sets " &"are " &"equal" : distill_clause

/-- `we are done` -/
scoped syntax (name := dcDone)
  (&"we " <|> &"We ") &"are " &"done" : distill_clause

/-- Forward claim with an explicit English lead-in (`Then`, `Thus`, `So`, `Hence`, `Therefore`, `We have`, etc.). -/
scoped syntax (name := dcLeadClaim) (priority := low)
  ((&"Then" <|> &"then" <|> &"Thus" <|> &"thus" <|> &"So" <|> &"so"
    <|> &"Hence" <|> &"hence" <|> &"Therefore" <|> &"therefore"
    <|> &"Consequently" <|> &"consequently"
    <|> (&"This " &"shows") <|> (&"this " &"shows")
    <|> ((&"In " <|> "in ") ((&"either " &"case") <|> (&"both " &"cases")) ((&" we " (&"have " <|> &"get ")))?)
    <|> (&"We " (&"also " <|> &"immediately " <|> &"certainly ")?
          (&"have " <|> &"conclude " <|> &"obtain " <|> &"get " <|> &"know ") (&"that ")?)
    <|> ("we " (&"also " <|> &"immediately " <|> &"certainly ")?
          (&"have " <|> &"conclude " <|> &"obtain " <|> &"get ") (&"that ")?)) (", ")?)
  (&"clearly " <|> &"certainly " <|> &"immediately " <|> &"again " <|> (&"in " &"particular "))?
  notFollowedBy(&"the" &"two")
  distill_prop (distill_reason)? : distill_clause

/-- Clause allowed after a discourse prefix, `If P, [then]`, `Otherwise`, or a compound-sentence link:
either any full `distill_clause` or a bare `[modifier] <prop> [<reason>]` claim. -/
scoped syntax (name := dscClause) distill_clause : distill_subclause
scoped syntax (name := dscBareClaim) (priority := low)
  (atomic("by " (&"the ")? &"definition " &"of " ident (", ")?))?
  (&"clearly " <|> &"certainly " <|> &"immediately " <|> &"again " <|> atomic(&"in " &"particular "))?
  distill_prop (distill_reason)? : distill_subclause

-- 3. Compound-Sentence Connectors (`distill_link`)

scoped syntax (name := dlSemi) "; " : distill_link
scoped syntax (name := dlSo) atomic(", " (&"so " <|> &"hence " <|> &"thus " <|> &"whence ")) : distill_link
scoped syntax (name := dlBareSo) " so " : distill_link
scoped syntax (name := dlAndAdv)
  atomic(", " "and " (&"therefore " <|> &"thus " <|> &"hence ")) : distill_link
scoped syntax (name := dlAndClause) atomic(", " "and ") : distill_link
scoped syntax (name := dlWhichMeans) atomic(", " &"which " &"means " (&"that ")?) : distill_link
scoped syntax (name := dlParticiple)
  atomic(", " (&"giving " <|> &"yielding " <|> &"proving " <|> &"showing ")) : distill_link
scoped syntax (name := dlBareAndAdv)
  atomic(" and " (&"therefore " <|> &"thus " <|> &"hence ")) : distill_link

/-! ## Canonical Spike Tactics (High Priority for Exact Architecture Example Compatibility) -/

/-- `By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.` -/
scoped syntax (name := dtBySuffices) (priority := high)
  &"By " &"the " &"definition " &"of " distill_phrase_word+ ", "
  &"it " &"suffices " "to " &"show " (&"that ")? distill_prop distillPeriod : tactic

/-- `It suffices to show that P.` -/
scoped syntax (name := dtSuffices) (priority := high)
  &"It " &"suffices " &"to " &"show " (&"that ")? distill_prop distillPeriod : tactic

/-- `Let x ∈ C.` -/
scoped syntax (name := dtLetMem) (priority := high)
  &"Let " ident " ∈ " term distillPeriod : tactic

/-- `Let x.` / `Let x : T.` -/
scoped syntax (name := dtLetVar) (priority := high)
  &"Let " ident (" : " term)? distillPeriod : tactic

/-- `Suppose that P.` / `Assume that P.` -/
scoped syntax (name := dtAssume) (priority := high)
  (&"Suppose " <|> &"Assume ") (&"that ")? distill_fact_list distillPeriod : tactic

/-- `Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.` -/
scoped syntax (name := dtBecauseHave) (priority := high)
  (atomic(&"Similarly" ", "))? (&"Because " <|> &"because " <|> &"Since " <|> &"since ")
  notFollowedBy(ident &"was ")
  distill_fact_list ", "
  "we " (&"have " <|> &"get " <|> &"obtain " <|> &"conclude ") (&"that ")?
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.` -/
scoped syntax (name := dtSinceArb) (priority := high + 1)
  &"Since " ident &"was " &"arbitrary" ", "
  ("we " (&"conclude " <|> &"have ") (&"that ")?)? distill_prop distillPeriod : tactic

scoped syntax (name := dtSinceDirect) (priority := high)
  (atomic(&"Similarly" ", "))? (&"Since " <|> &"since " <|> &"Because " <|> &"because ")
  distill_fact_list ", "
  notFollowedBy(&"it " <|> &"we " <|> &"this ")
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `We have [that] P [by ...].` -/
scoped syntax (name := dtWeHave) (priority := high)
  &"We " (&"have " <|> &"conclude ") (&"that ")?
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `Therefore[,] P [by ...].` / `Hence[,] P [by ...].` -/
scoped syntax (name := dtTherefore) (priority := high)
  (&"Therefore" <|> &"Hence") (", ")?
  notFollowedBy(&"the")
  distill_prop (distill_reason)? distillPeriod : tactic

/-! ## Unified Compositional English Proof Sentence Tactic -/

/-- General compositional English proof sentence:
optional discourse/case/reason prefixes + atomic clause + optional linked follow-up clauses + `.`. -/
scoped syntax (name := dtSentencePrefixed) (priority := low)
  lookahead(
    &"First" <|> &"Second" <|> &"Third" <|> &"Next" <|> &"Now" <|> &"Finally"
    <|> &"Conversely" <|> &"Similarly" <|> &"Likewise" <|> &"Symmetrically"
    <|> &"Indeed" <|> &"In" <|> &"For" <|> &"Case" <|> &"To" <|> &"By" <|> "by" <|> "("
  )
  distill_discourse+ distill_subclause (distill_link distill_subclause)* distillPeriod : tactic

scoped syntax (name := dtSentence) (priority := low)
  lookahead(
    &"Let" <|> &"let" <|> &"Take" <|> &"take" <|> &"Pick" <|> &"pick" <|> &"Fix" <|> &"fix" <|> &"Choose" <|> &"choose"
    <|> &"Suppose" <|> &"suppose" <|> &"Assume" <|> &"assume"
    <|> &"We" <|> &"we" <|> &"To" <|> &"It" <|> &"it" <|> &"There"
    <|> &"If" <|> "if" <|> &"Otherwise" <|> &"otherwise" <|> &"Either"
    <|> &"Since" <|> &"since" <|> &"Because" <|> &"because" <|> &"From" <|> &"from"
    <|> &"Together" <|> &"together" <|> &"Combining" <|> &"combining"
    <|> &"Using" <|> &"Applying"
    <|> &"Then" <|> &"then" <|> &"Thus" <|> &"thus" <|> &"So" <|> &"so"
    <|> &"Hence" <|> &"hence" <|> &"Therefore" <|> &"therefore" <|> &"Consequently" <|> &"consequently"
    <|> &"This" <|> &"this" <|> &"In"
  )
  distill_clause (distill_link distill_subclause)* distillPeriod : tactic

end Distill.English
