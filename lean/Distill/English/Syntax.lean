import Lean

/-!
# Distill English Syntax (Scoped Grammar & Parsing Spike)

Defines Lean-native syntax categories for controlled mathematical English statements and
proof tactics.

Key parser-collision design rules:
1. **Minimal scoped reserved connectives** (`and`, `or`, `by`) stop Lean's greedy `term` parser
   cleanly so `C ⊆ A and C ⊆ B` and `x ∈ A by the definition of subset` never parse as application.
2. **Non-reserved English words** (`&"proof"`, `&"it"`, `&"be"`, `&"get"`, `&"we"`, `&"Let"`,
   `&"So"`, `&"Thus"`, `&"Therefore"`, `&"a"`, `&"the"`, `&"of"`, etc.) remain usable as Lean
   identifiers and constructors even when `open Distill.English` is active.
3. **`distill_prop` category** gives `"if " term ", " distill_prop` its own syntax separate from
   Lean's `if ... then ... else ...` term syntax.
4. **Sentence-final period (`distillPeriod`)**: handles both literal `.` and periods eagerly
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
    match popAndUnwrap 3 s.stxStack [] with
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

/-- Words allowed in a multi-word `distill theorem <title>` header. -/
declare_syntax_cat distill_title_word

/-- English binder lists: `A`, `A and B`, `A, B, and C`, etc. -/
declare_syntax_cat distill_var_list

/-- Mathematical propositions in English sentences (including `if P, Q`). -/
declare_syntax_cat distill_prop

/-- Tail of a conjunction of English facts (`and Q`, `, and Q`, `, Q, and R`). -/
declare_syntax_cat distill_fact_tail

/-- Conjunction of English facts (`P`, `P and Q`, `P, Q, and R`). -/
declare_syntax_cat distill_fact_list

/-- English justification clauses (`by the definition of subset`, `by <theorem>`, etc.). -/
declare_syntax_cat distill_reason

/-- Individual sentences inside a `distill theorem` statement header. -/
declare_syntax_cat distill_stmt_line

/-- Single word in a concept/theorem phrase inside a reason (`definition of <words>`). -/
declare_syntax_cat distill_phrase_word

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

/-! ## Variable Lists (`A`, `A and B`, `A, B, and C`) -/

scoped syntax (name := dvlSingle) ident : distill_var_list
scoped syntax (name := dvlAnd) ident " and " ident : distill_var_list
scoped syntax (name := dvlCommaAnd) ident ", " "and " ident : distill_var_list
scoped syntax (name := dvlCons) ident ", " distill_var_list : distill_var_list

/-! ## Propositions (`if P, Q` and general Lean `term`) -/

scoped syntax (name := dpIfComma) "if " term ", " distill_prop : distill_prop
scoped syntax (name := dpIfCommaThen) "if " term ", " "then " distill_prop : distill_prop
scoped syntax (name := dpAnd) atomic(term " and ") distill_prop : distill_prop
scoped syntax (name := dpOr) (&"either ")? atomic(term " or ") distill_prop : distill_prop
scoped syntax (name := dpTerm) term : distill_prop

/-! ## Fact Lists (`C ⊆ A and x ∈ C`, `P, Q, and R`) -/

scoped syntax (name := dftAnd) " and " term : distill_fact_tail
scoped syntax (name := dftCommaAnd) atomic(", " "and " term) : distill_fact_tail
scoped syntax (name := dftComma) atomic(", " term distill_fact_tail) : distill_fact_tail

scoped syntax (name := dflList) term (distill_fact_tail)? : distill_fact_list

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

/-! ## English Proof Tactics (Coexisting with Standard Lean Tactics) -/

/-- `By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.` -/
scoped syntax (name := dtBySuffices) (priority := high)
  &"By " &"the " &"definition " &"of " distill_phrase_word+ ", "
  &"it " &"suffices " &"to " &"show " (&"that ")? distill_prop distillPeriod : tactic

/-- `It suffices to show that P.` -/
scoped syntax (name := dtSuffices)
  &"It " &"suffices " &"to " &"show " (&"that ")? distill_prop distillPeriod : tactic

/-- `Let x ∈ C.` -/
scoped syntax (name := dtLetMem)
  &"Let " ident " ∈ " term distillPeriod : tactic

/-- `Let x.` / `Let x : T.` -/
scoped syntax (name := dtLetVar)
  &"Let " ident (" : " term)? distillPeriod : tactic

/-- `Suppose that P.` / `Assume that P.` -/
scoped syntax (name := dtAssume)
  (&"Suppose " <|> &"Assume ") (&"that ")? distill_fact_list distillPeriod : tactic

/-- `Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.`
    `Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.` -/
scoped syntax (name := dtBecauseHave)
  (atomic(&"Similarly" ", "))? (&"Because " <|> &"because " <|> &"Since " <|> &"since ")
  distill_fact_list ", "
  &"we " (&"have " <|> &"get " <|> &"obtain " <|> &"conclude ") (&"that ")?
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.` -/
scoped syntax (name := dtSinceDirect)
  (atomic(&"Similarly" ", "))? (&"Since " <|> &"since " <|> &"Because " <|> &"because ")
  distill_fact_list ", "
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `We have [that] P [by ...].` -/
scoped syntax (name := dtWeHave)
  &"We " (&"have " <|> &"conclude ") (&"that ")?
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `Therefore[,] P [by ...].` / `Hence[,] P [by ...].` -/
scoped syntax (name := dtTherefore)
  (&"Therefore" <|> &"Hence") (", ")?
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `Let x be an arbitrary element of A.` / `Take x be an arbitrary element of A.` -/
scoped syntax (name := dtLetArbOf)
  (&"Let " <|> &"Take ") ident &" be " (&"an ")? (&"arbitrary " <|> &"any ")? &"element " &"of " term distillPeriod : tactic

/-- `Take an arbitrary element x ∈ A.` -/
scoped syntax (name := dtTakeMem)
  &"Take " (&"an ")? (&"arbitrary " <|> &"any ")? &"element " ident " ∈ " term distillPeriod : tactic

/-- `Let x be any element such that x ∈ B.` -/
scoped syntax (name := dtLetArbSuchThat)
  (&"Let " <|> &"Take ") ident &" be " (&"an ")? (&"arbitrary " <|> &"any ")? &"element "
  &"such " &"that " ident " ∈ " term distillPeriod : tactic

/-- `Let x be an arbitrary element and suppose x ∈ A.` / `... and assume x ∈ A.` -/
scoped syntax (name := dtLetArbAndAssume)
  (&"Let " <|> &"Take ") ident &" be " (&"an ")? (&"arbitrary " <|> &"any ")? &"element "
  " and " (&"suppose " <|> &"assume ") (&"that ")? ident " ∈ " term distillPeriod : tactic

/-- `Because B ⊆ C, it follows that x ∈ C.` / `Since x ∈ A, it follows that x ∈ A ∪ B.` -/
scoped syntax (name := dtBecauseFollows)
  (atomic(&"Similarly" ", "))? (&"Because " <|> &"because " <|> &"Since " <|> &"since ")
  distill_fact_list ", "
  &"it " &"follows " (&"that ")?
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `By the definition of intersection, x ∈ A and x ∈ B.` -/
scoped syntax (name := dtByDefClaim) (priority := low)
  &"By " (&"the ")? &"definition " &"of " distill_phrase_word+ ", "
  distill_prop distillPeriod : tactic

/-- `Then x ∈ A and x ∈ B.` / `Thus A ⊆ B.` / `So A ⊆ B.` -/
scoped syntax (name := dtThenClaim)
  (&"Then" <|> &"Thus" <|> &"So") (", ")?
  distill_prop (distill_reason)? distillPeriod : tactic

/-- `Since x was arbitrary, we conclude that A ⊆ C.` -/
scoped syntax (name := dtSinceArbitrary) (priority := high)
  &"Since " ident &"was " &"arbitrary" ", "
  (&"we " (&"conclude " <|> &"have ") (&"that ")?)?
  distill_prop distillPeriod : tactic

/-- `We show both inclusions.` / `We prove both inclusions.` -/
scoped syntax (name := dtShowBothInclusions)
  &"We " (&"show " <|> &"prove ") &"both " &"inclusions" distillPeriod : tactic

/-- `Case 1: Suppose x ∈ A.` / `Case 2: Suppose x ∈ B.` -/
scoped syntax (name := dtCaseSuppose)
  &"Case " num ": " (&"Suppose " <|> &"Assume ") (&"that ")? distill_prop distillPeriod : tactic

/-- `In particular, P [by ...].` -/
scoped syntax (name := dtInParticular)
  &"In " &"particular" ", " distill_prop (distill_reason)? distillPeriod : tactic

end Distill.English
