import Lean

/-!
# Distill.English.Errors

Plain-English translator for Lean 4 elaboration and tactic diagnostics.
Always preserves `raw` so the UI can display the original Lean message on request.
-/

namespace Distill.English

open Lean

/-- A Lean 4 diagnostic translated into clear, jargon-free mathematical English,
with the original `raw` message and machine-readable `category` preserved. -/
structure PlainEnglishError where
  plain : String
  raw : String
  category : String
  deriving Inhabited, Repr, BEq, ToJson, FromJson

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def extractQuotedAfter (s marker : String) (openQ closeQ : Char) : Option String :=
  match s.splitOn marker with
  | _ :: rest :: _ =>
    let tail := rest.trimAsciiStart.toString
    if tail.startsWith (String.singleton openQ) then
      let afterOpen := (tail.drop 1).toString
      match afterOpen.splitOn (String.singleton closeQ) with
      | ident :: _ :: _ => some ident
      | _ => none
    else
      none
  | _ => none

/-- Extracts an identifier from Lean's `unknown identifier 'X'` or `Unknown identifier \`X\`` errors. -/
private def extractUnknownIdent (raw : String) : Option String :=
  extractQuotedAfter raw "unknown identifier" '\'' '\''
  <|> extractQuotedAfter raw "Unknown identifier" '`' '`'
  <|> extractQuotedAfter raw "Unknown identifier" '\'' '\''
  <|> extractQuotedAfter raw "unknown constant" '\'' '\''
  <|> extractQuotedAfter raw "Unknown constant" '`' '`'

/-- Extracts the first line after a marker (e.g. `has type` / `is expected to have type`). -/
private def extractClauseLine (raw marker : String) : Option String :=
  match raw.splitOn marker with
  | _ :: rest :: _ =>
    let line := (rest.splitOn "\n").headD "" |>.trimAscii.toString
    if line.isEmpty then none else some line
  | _ => none

/-- Strips a leading `[distill:<tag>]` prefix from an internal error string. -/
private def stripDistillTag (raw tag : String) : String :=
  let prefixStr := s!"[distill:{tag}]"
  match raw.splitOn prefixStr with
  | _ :: rest :: _ => rest.trimAscii.toString
  | _ => raw.trimAscii.toString

/-- Translates a raw Lean 4 error string into a `PlainEnglishError`. -/
def translateLeanError (raw : String) : PlainEnglishError :=
  let trimmed := raw.trimAscii.toString
  -- 1. Structured Distill English tactic errors
  if containsSubstr trimmed "[distill:justification]" then
    let detail := stripDistillTag trimmed "justification"
    let plain :=
      if detail.isEmpty then
        "I couldn't verify this claim from the given justification and assumptions."
      else
        s!"I couldn't verify this claim from the given justification and assumptions. ({detail})"
    { plain, raw, category := "justification_failed" }
  else if containsSubstr trimmed "[distill:assumption]" then
    let detail := stripDistillTag trimmed "assumption"
    let plain :=
      if detail.isEmpty then
        "The current goal doesn't start with an assumption of that form."
      else
        s!"The current goal doesn't start with an assumption of that form. ({detail})"
    { plain, raw, category := "invalid_assumption" }
  else if containsSubstr trimmed "[distill:intro]" then
    let detail := stripDistillTag trimmed "intro"
    let plain :=
      if detail.isEmpty then
        "The current goal doesn't introduce a variable of that form."
      else
        s!"The current goal doesn't introduce a variable of that form. ({detail})"
    { plain, raw, category := "invalid_intro" }
  else if containsSubstr trimmed "[distill:conclusion]" then
    let detail := stripDistillTag trimmed "conclusion"
    let plain :=
      if detail.isEmpty then
        "The stated conclusion doesn't match the current proof goal."
      else
        s!"The stated conclusion doesn't match the current proof goal. ({detail})"
    { plain, raw, category := "conclusion_mismatch" }
  else if containsSubstr trimmed "[distill:cases]" then
    let detail := stripDistillTag trimmed "cases"
    let plain :=
      if detail.isEmpty then
        "I couldn't split into cases on that statement."
      else
        s!"I couldn't split into cases on that statement. ({detail})"
    { plain, raw, category := "invalid_cases" }
  else if containsSubstr trimmed "[distill:obtain]" then
    let detail := stripDistillTag trimmed "obtain"
    let plain :=
      if detail.isEmpty then
        "I couldn't extract an existential witness from that statement."
      else
        s!"I couldn't extract an existential witness from that statement. ({detail})"
    { plain, raw, category := "invalid_obtain" }
  else if containsSubstr trimmed "[distill:syntax]" then
    let detail := stripDistillTag trimmed "syntax"
    { plain := s!"I couldn't parse that mathematical expression. {detail}"
      raw
      category := "syntax_error" }
  -- 2. Standard Lean 4 kernel & elaborator diagnostics
  else if containsSubstr trimmed "unknown identifier" || containsSubstr trimmed "Unknown identifier"
      || containsSubstr trimmed "unknown constant" || containsSubstr trimmed "Unknown constant" then
    let plain := match extractUnknownIdent trimmed with
      | some ident =>
        s!"I don't recognize '{ident}' in the current proof context. Check spelling or introduce it first."
      | none =>
        "I don't recognize one of the names used here in the current proof context. Check spelling or introduce it first."
    { plain, raw, category := "unknown_identifier" }
  else if containsSubstr trimmed "type mismatch" || containsSubstr trimmed "Type mismatch" then
    let plain :=
      match extractClauseLine trimmed "is expected to have type", extractClauseLine trimmed "has type" with
      | some expected, some actual =>
        s!"This expression doesn't match what's needed here: expected `{expected}`, but got `{actual}`."
      | _, _ =>
        "This expression doesn't match the expected mathematical type or statement."
    { plain, raw, category := "type_mismatch" }
  else if containsSubstr trimmed "unsolved goals" then
    { plain := "This step doesn't finish the current proof obligation yet."
      raw
      category := "unsolved_goals" }
  else if containsSubstr trimmed "justification failed" then
    { plain := "I couldn't verify this claim from the given justification and assumptions."
      raw
      category := "justification_failed" }
  else if containsSubstr trimmed "not an assumption" || containsSubstr trimmed "not an implication" then
    { plain := "The current goal doesn't start with an assumption of that form."
      raw
      category := "invalid_assumption" }
  else if containsSubstr trimmed "failed to synthesize" then
    { plain := "A required mathematical operation or notation isn't defined for these objects."
      raw
      category := "missing_instance" }
  else if containsSubstr trimmed "expected token" || containsSubstr trimmed "unexpected token"
      || containsSubstr trimmed "expected command" then
    { plain := "I couldn't read the syntax of this step. Check punctuation, parentheses, and phrasing."
      raw
      category := "syntax_error" }
  else
    let firstLine := (trimmed.splitOn "\n").headD trimmed |>.trimAscii.toString
    let plain :=
      if firstLine.isEmpty then
        "Lean couldn't verify this proof step."
      else
        s!"Lean couldn't verify this proof step: {firstLine}"
    { plain, raw, category := "elaboration_error" }

/-- Translates a Lean `Exception` inside `MetaM` into a `PlainEnglishError`. -/
def translateException (e : Exception) : MetaM PlainEnglishError := do
  let raw ← e.toMessageData.toString
  return translateLeanError raw

/-- Throws a structured Distill English error inside `MetaM` / `TacticM` that
`translateLeanError` recognizes cleanly. -/
def throwDistillError (tag : String) (detail : String) : MetaM α :=
  throwError "[distill:{tag}] {detail}"

end Distill.English
