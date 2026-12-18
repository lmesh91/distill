import Lean
import Distill.Definitions.Sets

/-!
# Distill.English.Notation

LaTeX math as real Lean 4 terms — with **no separate Formula AST**.

Lean 4's own `Expr` is the single semantic representation:
1. Native Lean 4 set/logic notation (`∈`, `∉`, `⊆`, `∩`, `∪`, `∖`, `∅`, `∧`, `∨`, `→`, `↔`, `¬`,
   `∀`, `∃`, `≠`, `{x | P x}`) works directly everywhere as standard `term`s.
2. Inline MathLive LaTeX expressions can be written directly inside `.lean` files using the
   collision-free delimiter `latex[ ... ]` (e.g. `latex[x \in A \cap B]`,
   `latex[\{x \mid x \in A \land x \notin B\}]`) — or as raw strings via `latexTerm "…"`.
   A custom scanner reads raw characters inside `latex[ ... ]` (respecting nested `[ ... ]`) so
   LaTeX backslashes `\`, braces `{ }`, and `$` never clash with Lean 4's parser. The body is
   deterministically normalized to Lean term syntax and elaborated directly into a real Lean `Expr`
   via `Lean.Elab.Term.elabTerm`.
3. `supportedLatexCommands` exports the canonical table of MathLive LaTeX commands supported by
   Distill.
-/

namespace Distill.English

open Lean Elab Term Parser

/-! ## Native Set Operations & Standard Notation -/

/-- Set difference `A ∖ B = {x | x ∈ A ∧ x ∉ B}` as a transparent abbreviation so Lean's kernel
treats `x ∈ A ∖ B` as definitionally equal to `x ∈ A ∧ x ∉ B`. -/
abbrev setDiff (A B : Distill.Set α) : Distill.Set α :=
  {x | x ∈ A ∧ x ∉ B}

/-- The empty set `∅ = {x | False}` as a transparent abbreviation. -/
abbrev setEmpty : Distill.Set α :=
  {_x | False}

/-- Standard `∅` notation for `Distill.Set α` via Lean's built-in `EmptyCollection` typeclass
(zero notation conflict with Lean core). -/
instance : EmptyCollection (Distill.Set α) where
  emptyCollection := setEmpty

/-- Set difference infix notation `A ∖ B` (Unicode `∖`, U+2216). -/
infixl:70 " ∖ " => Distill.English.setDiff

/-! ## Canonical Supported MathLive LaTeX Commands -/

/-- Explicit, canonical table of supported MathLive LaTeX commands matching
`Distill.Definitions.Sets` and Lean 4 core logic.
Each entry is `(latexCommand, leanSymbol)`. -/
def supportedLatexCommands : Array (String × String) := #[
  -- Binary / relation operators
  ("\\in", "∈"),
  ("\\notin", "∉"),
  ("\\subseteq", "⊆"),
  ("\\cap", "∩"),
  ("\\cup", "∪"),
  ("\\setminus", "∖"),
  ("\\land", "∧"),
  ("\\lor", "∨"),
  ("\\to", "→"),
  ("\\rightarrow", "→"),
  ("\\iff", "↔"),
  ("\\leftrightarrow", "↔"),
  ("\\ne", "≠"),
  ("\\neq", "≠"),
  -- Prefix / constants / binders
  ("\\neg", "¬"),
  ("\\lnot", "¬"),
  ("\\forall", "∀"),
  ("\\exists", "∃"),
  ("\\emptyset", "∅"),
  ("\\mathrm{True}", "True"),
  ("\\mathrm{False}", "False")
]

/-! ## Deterministic MathLive LaTeX → Lean 4 Term Normalizer -/

private def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def startsWithAt (chars : Array Char) (idx : Nat) (pat : String) : Bool :=
  let p := pat.toList.toArray
  if idx + p.size > chars.size then
    false
  else
    Id.run do
      for k in [:p.size] do
        if chars[idx + k]! != p[k]! then
          return false
      return true

/-- Maps a single LaTeX command name (without leading `\`) to its Lean 4 symbol, if supported. -/
private def translateCommandName (cmd : String) : Option String :=
  match cmd with
  | "in" => some " ∈ "
  | "notin" => some " ∉ "
  | "subseteq" => some " ⊆ "
  | "cap" => some " ∩ "
  | "cup" => some " ∪ "
  | "setminus" => some " ∖ "
  | "land" => some " ∧ "
  | "lor" => some " ∨ "
  | "to" | "rightarrow" => some " → "
  | "iff" | "leftrightarrow" => some " ↔ "
  | "ne" | "neq" => some " ≠ "
  | "neg" | "lnot" => some "¬ "
  | "forall" => some "∀ "
  | "exists" => some "∃ "
  | "emptyset" => some "∅"
  | "mid" => some " | "
  | "colon" => some " : "
  | "left" | "right" => some ""
  | _ => none

/-- Deterministically translates MathLive LaTeX math (with optional surrounding `$...$` or `$$...$$`)
into idiomatic Lean 4 term syntax.

Preserves normal Lean terms unchanged, handles `\mathrm{True}` / `\mathrm{False}`,
`\left(` / `\right)`, `\{` / `\}`, `\mid`, spacing commands (`\,`, `\;`, `\ `), and all commands
in `supportedLatexCommands` using exact command-name boundaries so `\in` never corrupts longer
identifiers. -/
def normalizeLatexToLeanTerm (raw : String) : String := Id.run do
  let trimmed := raw.trimAscii.toString
  -- Strip optional surrounding `$$...$$` or `$...$`
  let body :=
    if trimmed.startsWith "$$" && trimmed.endsWith "$$" && trimmed.length ≥ 4 then
      ((trimmed.drop 2).dropEnd 2).toString.trimAscii.toString
    else if trimmed.startsWith "$" && trimmed.endsWith "$" && trimmed.length ≥ 2 then
      ((trimmed.drop 1).dropEnd 1).toString.trimAscii.toString
    else
      trimmed
  let chars := body.toList.toArray
  let n := chars.size
  let mut i : Nat := 0
  let mut out : String := ""
  while i < n do
    let c := chars[i]!
    if c == '\\' then
      -- Check `\mathrm{True}` / `\mathrm{False}`
      if startsWithAt chars i "\\mathrm{True}" then
        out := out ++ "True"
        i := i + "\\mathrm{True}".length
      else if startsWithAt chars i "\\mathrm{False}" then
        out := out ++ "False"
        i := i + "\\mathrm{False}".length
      else if i + 1 < n then
        let nxt := chars[i + 1]!
        if nxt == '{' || nxt == '}' then
          out := out.push nxt
          i := i + 2
        else if nxt == ',' || nxt == ';' || nxt == ':' || nxt == ' ' || nxt == '!' then
          out := out.push ' '
          i := i + 2
        else if isAsciiAlpha nxt then
          let mut j := i + 1
          while j < n && isAsciiAlpha chars[j]! do
            j := j + 1
          let cmd := String.ofList (chars.extract (i + 1) j).toList
          match translateCommandName cmd with
          | some repl =>
            out := out ++ repl
            i := j
          | none =>
            -- Preserve unknown backslash sequence verbatim so Lean reports a clear error
            out := out.push '\\'
            out := out ++ cmd
            i := j
        else
          out := out.push c
          i := i + 1
      else
        out := out.push c
        i := i + 1
    else
      out := out.push c
      i := i + 1
  -- Collapse redundant whitespace cleanly
  let parts := out.splitOn " " |>.filter (fun s => !s.isEmpty)
  return String.intercalate " " parts

/-! ## Collision-Free `latex[ ... ]` Parser & Direct Term Elaborator -/

/-- Scans from just after the opening `[` until the matching `]` (respecting nested `[...]`),
returning the position immediately after the closing `]`. -/
private def scanMatchingBracket (input : String) (startPos : String.Pos.Raw) :
    Option String.Pos.Raw := Id.run do
  let mut pos := startPos
  let mut depth : Nat := 1
  while !String.Pos.Raw.atEnd input pos do
    let ch := String.Pos.Raw.get input pos
    let nextPos := String.Pos.Raw.next input pos
    if ch == '[' then
      depth := depth + 1
      pos := nextPos
    else if ch == ']' then
      if depth == 1 then
        return some nextPos
      else
        depth := depth - 1
        pos := nextPos
    else
      pos := nextPos
  return none

/-- Custom `ParserFn` that consumes raw characters inside `[ ... ]` (balancing nested `[` and `]`)
and stores the exact raw LaTeX string as a single `Syntax.mkLit` leaf.
Because it operates at the character level before Lean's tokenizer, `\in`, `\{`, `\}`, and `$`
have zero token clashes with Lean 4's parser. -/
def rawLatexBracketFn : ParserFn := fun c s =>
  let input := c.inputString
  let startPos := s.pos
  if !String.Pos.Raw.atEnd input startPos && String.Pos.Raw.get input startPos == '[' then
    let innerStart := String.Pos.Raw.next input startPos
    match scanMatchingBracket input innerStart with
    | some endPos =>
      let innerEnd := String.Pos.Raw.prev input endPos
      let rawSlice := String.Pos.Raw.extract input innerStart innerEnd
      let s := s.setPos endPos
      let s := whitespace c s
      let trailingStop := s.pos
      let info := SourceInfo.original
                    (Substring.Raw.mk input startPos startPos) startPos
                    (Substring.Raw.mk input endPos trailingStop) endPos
      let atom := Syntax.mkLit `latexRawLit rawSlice info
      s.pushSyntax atom
    | none =>
      s.mkError "unterminated `latex[...]` expression (missing closing `]`)"
  else
    s.mkError "expected `[` after `latex`"

/-- Raw bracketed LaTeX parser combinator used by `latex[ ... ]`. -/
def rawLatexBracket : Parser where
  fn := rawLatexBracketFn
  info := { firstTokens := .tokens ["["] }

@[combinator_parenthesizer rawLatexBracket]
def rawLatexBracket.parenthesizer : Lean.PrettyPrinter.Parenthesizer := pure ()

@[combinator_formatter rawLatexBracket]
def rawLatexBracket.formatter : Lean.PrettyPrinter.Formatter := pure ()

/-- Inline LaTeX term syntax: `latex[x \in A \cap B]`.
Elaborates directly to a real Lean `Expr` with zero token clashes. -/
syntax (name := latexBracketTerm) "latex" noWs rawLatexBracket : term

/-- String-based LaTeX term syntax: `latexTerm "x \\in A \\cap B"` or `latexTerm r#"x \in A \cap B"#`. -/
syntax (name := latexStrTerm) "latexTerm" str : term

/-- Parses and elaborates a raw MathLive LaTeX string directly into a real Lean `Expr`. -/
def elabLatexString (raw : String) (expectedType? : Option Expr := none) : TermElabM Expr := do
  let leanSrc := normalizeLatexToLeanTerm raw
  match Lean.Parser.runParserCategory (← getEnv) `term leanSrc "<latex>" with
  | .ok stx =>
    elabTerm stx expectedType?
  | .error err =>
    throwError "[distill:syntax] Could not parse LaTeX math `{raw}` (normalized to `{leanSrc}`): {err}"

@[term_elab latexBracketTerm]
def elabLatexBracketTerm : TermElab := fun stx expectedType? => do
  if stx.getKind == ``latexBracketTerm && stx.getNumArgs ≥ 2 then
    let lit := stx[1]
    let raw := match lit with
      | .node _ `latexRawLit #[.atom _ val] => val
      | .atom _ val => val
      | other => other.getAtomVal
    elabLatexString raw expectedType?
  else
    throwUnsupportedSyntax

@[term_elab latexStrTerm]
def elabLatexStrTerm : TermElab := fun stx expectedType? => do
  match stx with
  | `(latexStrTerm| latexTerm $s:str) =>
    elabLatexString s.getString expectedType?
  | _ => throwUnsupportedSyntax

end Distill.English
