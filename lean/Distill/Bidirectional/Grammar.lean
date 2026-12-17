import Distill.Bidirectional.IR
import Distill.Informalizer.Concept

/-!
# Deterministic Reversible Canonical Grammar & Flexible English Parser (Demo-Level Scope)

Parses natural mathematical English into structured proof steps and declarations for the
demo-level set-theory domain (`Set`, `∈`, `∉`, `⊆`, `∩`, `∪`, `=`, `∧`, `∨`, `→`, `∀`, `¬`,
`{x | p x}`, and demo theorems/concepts), handling many natural rephrasings without an LLM.

Also supports registered `distill concept` phrases dynamically so custom libraries inherit
English→Lean parsing from the same unified concept definition.
-/

namespace Distill.Bidirectional

open Lean Distill.Informalizer

/-! ## Math Expression Normalization (English / ASCII / LaTeX → Lean) -/

/-- Returns true if `s` contains `sub` as a substring. -/
def hasSubstr (s sub : String) : Bool :=
  !sub.isEmpty && (s.splitOn sub).length > 1

/-- Replaces all occurrences of `pattern` with `replacement` in `s`. -/
def replaceAll (s pattern replacement : String) : String :=
  if pattern.isEmpty then s
  else replacement.intercalate (s.splitOn pattern)

/-- Strips surrounding `$ ... $` or `` `...` `` delimiters and trailing punctuation. -/
def stripMathDelims (s : String) : String :=
  let s := replaceAll s "$" ""
  let s := replaceAll s "`" ""
  let s := s.trimAscii.toString
  if s.endsWith "." || s.endsWith "," || s.endsWith ";" then
    (s.dropEnd 1).trimAscii.toString
  else s

/-- Normalizes LaTeX, Unicode, ASCII, and natural English math phrases into clean Lean 4 syntax.
Also applies any custom `ConceptSpec` phrases registered in the environment. -/
def normalizeMathExpr (raw : String) (concepts : Array ConceptSpec := #[]) : String := Id.run do
  let mut s := stripMathDelims raw
  -- Apply custom concept phrases only when their notation maps cleanly to Lean syntax
  for c in concepts do
    if let some tex := c.notationTex? then
      if !(tex.contains '\\') then
        for ph in c.phrases do
          if !ph.isEmpty then
            s := replaceAll s s!" {ph} " s!" {tex} "
  -- LaTeX commands → Unicode Lean operators
  let latexSubs : List (String × String) := [
    ("\\subseteq", "⊆"), ("\\subset", "⊆"),
    ("\\notin", "∉"), ("\\in", "∈"),
    ("\\cap", "∩"), ("\\cup", "∪"),
    ("\\land", "∧"), ("\\wedge", "∧"),
    ("\\lor", "∨"), ("\\vee", "∨"),
    ("\\to", "→"), ("\\rightarrow", "→"), ("\\implies", "→"),
    ("\\iff", "↔"), ("\\leftrightarrow", "↔"),
    ("\\forall", "∀"), ("\\exists", "∃"),
    ("\\neg", "¬"), ("\\lnot", "¬"),
    ("\\neq", "≠"), ("\\ne", "≠"),
    ("\\mid", "|"),
    ("\\{", "{"), ("\\}", "}"),
    ("\\alpha", "α"), ("\\beta", "β"), ("\\gamma", "γ"),
    ("\\;", " "), ("\\:", " "), ("\\,", " "), ("\\ ", " ")
  ]
  for (pat, rep) in latexSubs do
    s := replaceAll s pat rep
  -- Natural English / ASCII operator phrases → Unicode Lean operators
  let phraseSubs : List (String × String) := [
    (" is not an element of ", " ∉ "),
    (" does not belong to ", " ∉ "),
    (" is not in ", " ∉ "),
    (" not in ", " ∉ "),
    (" is an element of ", " ∈ "),
    (" belongs to ", " ∈ "),
    (" is in ", " ∈ "),
    (" is a subset of ", " ⊆ "),
    (" is contained in ", " ⊆ "),
    (" subseteq ", " ⊆ "),
    (" subset ", " ⊆ "),
    (" intersect ", " ∩ "),
    (" intersection ", " ∩ "),
    (" cap ", " ∩ "),
    (" union ", " ∪ "),
    (" cup ", " ∪ "),
    (" implies ", " → "),
    (" -> ", " → "),
    (" <-> ", " ↔ "),
    (" and ", " ∧ "),
    (" or ", " ∨ "),
    (" equals ", " = "),
    (" in ", " ∈ "),
    ("/\\", "∧"),
    ("\\/", "∨")
  ]
  for (pat, rep) in phraseSubs do
    s := replaceAll s pat rep
  -- Collapse double spaces
  while hasSubstr s "  " do
    s := replaceAll s "  " " "
  return s.trimAscii.toString

/-- Canonical Lean→English formatter for simple set expressions (used for round-trip verification). -/
def formatCanonicalMath (leanExpr : String) : String :=
  let s := leanExpr.trimAscii.toString
  let s := replaceAll s "⊆" "\\subseteq"
  let s := replaceAll s "∉" "\\notin"
  let s := replaceAll s "∈" "\\in"
  let s := replaceAll s "∩" "\\cap"
  let s := replaceAll s "∪" "\\cup"
  let s := replaceAll s "∧" "\\land"
  let s := replaceAll s "∨" "\\lor"
  let s := replaceAll s "→" "\\to"
  let s := replaceAll s "∀" "\\forall"
  let s := replaceAll s "¬" "\\neg"
  s!"${s}$"

/-! ## Parsed Proof Step AST -/

/-- Structured mathematical intent parsed from a single English proof sentence. -/
inductive ParsedStep where
  /-- Introduce arbitrary element(s), optionally with a membership set: "Let $x \in A$." -/
  | introElement (vars : Array String) (setExpr? : Option String := none)
  /-- Assume a proposition: "Assume $P$." / "Suppose $x \in A$." -/
  | assumeProp (prop : String) (name? : Option String := none)
  /-- Forward derivation / intermediate fact: "Then $x \in A$." / "By `hCA`, $x \in A$." -/
  | derive (prop : String) (name? : Option String := none) (reason? : Option String := none)
  /-- Unfold a definition (e.g. intersection, subset, union) into a fact. -/
  | byDefinition (conceptName : String) (prop? : Option String := none)
  /-- Apply set extensionality: "By extensionality for sets." -/
  | extensionality
  /-- Split a conjunction goal: "Show both sides." / "Split." -/
  | splitConj
  /-- Choose left or right disjunct: "Prove the left side." / "Prove the right side." -/
  | chooseSide (isLeft : Bool)
  /-- Case analysis on a hypothesis: "By cases on `h`." -/
  | caseSplit (hyp : String)
  /-- Conclude the current goal: "Hence $x \in A$." / "Therefore $x \in A$ by `hx`." -/
  | conclude (prop? : Option String := none) (reason? : Option String := none)
  /-- Explicit proof gap / unfinished step: "TODO" / "It remains to show ..." / "sorry". -/
  | gap (note? : Option String := none)
  /-- Ambiguous sentence with multiple candidate interpretations (Spec I-3.3). -/
  | ambiguous (candidates : Array SemanticInterpretation)
  /-- Unrecognized sentence with an actionable guidance hint (Spec I-4.1/I-4.2). -/
  | unknown (hint : String)
  deriving Inhabited, Repr, BEq

/-! ## Helper string utilities -/

private def stripPrefixCI (s pre : String) : Option String :=
  if s.toLower.startsWith pre.toLower then
    some ((s.drop pre.length).trimAscii.toString)
  else none

private def stripAnyPrefixCI (s : String) (prefixes : List String) : Option String :=
  prefixes.findSome? (stripPrefixCI s)

private def stripTrailingPunct (s : String) : String :=
  let s := s.trimAscii.toString
  if s.endsWith "." || s.endsWith ";" || s.endsWith "," then
    (s.dropEnd 1).trimAscii.toString
  else s

/-- Extracts an optional trailing `(by X)` or `by X` or `from X` justification. -/
private def splitReason (s : String) : String × Option String :=
  let s := stripTrailingPunct s
  -- Check "(by ...)" or "(from ...)"
  if let [before, after] := s.splitOn "(by " then
    let r := (after.dropEnd (if after.endsWith ")" then 1 else 0)).trimAscii.toString
    (stripTrailingPunct before, some (stripMathDelims r))
  else if let [before, after] := s.splitOn " by " then
    (stripTrailingPunct before, some (stripMathDelims after))
  else if let [before, after] := s.splitOn " from " then
    (stripTrailingPunct before, some (stripMathDelims after))
  else (s, none)

/-- Splits an English clause at the first comma `, ` if present. -/
private def splitFirstComma (s : String) : Option (String × String) :=
  match s.splitOn "," with
  | [] | [_] => none
  | head :: rest => some (head.trimAscii.toString, (",".intercalate rest).trimAscii.toString)

/-- Parses a single natural English proof sentence into a `ParsedStep`, supporting many
common mathematical rephrasings. -/
def parseEnglishStep (raw : String) (concepts : Array ConceptSpec := #[]) : ParsedStep := Id.run do
  let s := stripTrailingPunct raw
  if s.isEmpty then
    return .unknown "Enter a proof step such as \"Let x ∈ A.\", \"Then x ∈ A and x ∈ B.\", or \"Hence x ∈ A.\""
  let low := s.toLower

  -- 1. Explicit gap / sorry / TODO
  if low == "sorry" || low == "todo" || low == "..." || low == "to be proved" ||
     low.startsWith "it remains to show" || low.startsWith "todo:" || low.startsWith "gap:" then
    return .gap (some s)

  -- 2. Extensionality
  if hasSubstr low "extensionality" || low == "ext" ||
     hasSubstr low "both inclusions" ||
     hasSubstr low "each is a subset of the other" then
    return .extensionality

  -- 3. Left / Right disjunct
  if low == "left" || low.startsWith "prove the left" || low.startsWith "show the left" ||
     low.startsWith "consider the left" || low.startsWith "choose the left" then
    return .chooseSide true
  if low == "right" || low.startsWith "prove the right" || low.startsWith "show the right" ||
     low.startsWith "consider the right" || low.startsWith "choose the right" then
    return .chooseSide false

  -- 4. Split conjunction
  if low == "split" || low == "constructor" || low.startsWith "split into" ||
     low.startsWith "show both" || low.startsWith "prove both" then
    return .splitConj

  -- 5. Cases
  if let some rest := stripAnyPrefixCI s ["by cases on ", "case analysis on ", "cases on ", "split cases on ", "cases "] then
    let target := stripMathDelims rest
    if !target.isEmpty then
      return .caseSplit target

  -- 6. Reflexivity / QED / Done
  if low == "rfl" || hasSubstr low "by reflexivity" || low == "reflexivity" then
    return .conclude none (some "rfl")
  if low == "done" || low == "qed" || low == "q.e.d" || low == "this completes the proof" then
    return .conclude none none

  -- 7. Ambiguous bare "by definition" without saying which concept or result
  if low == "by definition" || low == "unfold" || low == "unfold definition" then
    return .ambiguous #[
      { id := "def-intersection", label := "Unfold intersection (x ∈ A ∧ x ∈ B)",
        leanCode := "have h : x ∈ A ∧ x ∈ B := hx",
        explanation := "Expand set intersection membership into a conjunction" },
      { id := "def-subset", label := "Unfold subset (intro x hx)",
        leanCode := "intro x hx",
        explanation := "Expand subset definition by taking an arbitrary element" }
    ]

  -- 8. "By definition of <concept>, <prop>"
  if let some rest := stripAnyPrefixCI s ["by the definition of ", "by definition of ", "from the definition of "] then
    if let some (conceptPart, propPart) := splitFirstComma rest then
      let body := stripAnyPrefixCI propPart ["we have ", "we get ", "we obtain ", "it follows that "] |>.getD propPart
      let prop := normalizeMathExpr body concepts
      return .byDefinition conceptPart.toLower (if prop.isEmpty then none else some prop)
    else
      return .byDefinition rest.toLower none

  -- 9. "Let ..." / "Take ..." / "Fix ..." / "Consider ..." / "Given ..."
  if let some rest := stripAnyPrefixCI s [
      "let ", "take an arbitrary ", "take arbitrary ", "take any ", "take ",
      "fix an arbitrary ", "fix any ", "fix ", "consider an arbitrary ", "consider ",
      "given an arbitrary ", "given "] then
    let norm := normalizeMathExpr rest concepts
    -- Check for "x ∈ S" or "x, y ∈ S"
    if let [lhs, rhs] := norm.splitOn "∈" then
      let vars := (lhs.splitOn ",").filterMap fun v =>
        let v := v.trimAscii.toString
        if v.isEmpty then none else some v
      let setExpr := rhs.trimAscii.toString
      if !vars.isEmpty && !setExpr.isEmpty then
        return .introElement vars.toArray (some setExpr)
    -- Check for "x be arbitrary" / "x be an element of S" / "x be an arbitrary element of S"
    if let [lhs, rhs] := rest.splitOn " be " then
      let rhsLow := rhs.toLower
      if let some setPart := stripAnyPrefixCI rhs [
          "an arbitrary element of ", "an element of ", "arbitrary in ", "in "] then
        let vars := (stripMathDelims lhs).splitOn "," |>.filterMap fun v =>
          let v := v.trimAscii.toString
          if v.isEmpty then none else some v
        return .introElement vars.toArray (some (normalizeMathExpr setPart concepts))
      else if rhsLow.startsWith "arbitrary" || rhsLow.startsWith "an arbitrary" || rhsLow.startsWith "any" then
        let vars := (stripMathDelims lhs).splitOn "," |>.filterMap fun v =>
          let v := v.trimAscii.toString
          if v.isEmpty then none else some v
        return .introElement vars.toArray none
    -- Plain variable(s): "Let x"
    let vars := (stripMathDelims rest).splitOn "," |>.filterMap fun v =>
      let v := v.trimAscii.toString
      if v.isEmpty then none else some v
    if !vars.isEmpty && vars.all (fun v => !v.contains ' ') then
      return .introElement vars.toArray none

  -- 10. "Suppose ..." / "Assume ..."
  if let some rest := stripAnyPrefixCI s [
      "suppose that ", "suppose ", "assume that ", "assume "] then
    let norm := normalizeMathExpr rest concepts
    -- "Suppose x ∈ A" is often how mathematicians start a subset proof (`intro x hx`)
    if let [lhs, rhs] := norm.splitOn "∈" then
      let v := lhs.trimAscii.toString
      let setExpr := rhs.trimAscii.toString
      if !v.isEmpty && !v.contains ' ' && !setExpr.isEmpty then
        return .introElement #[v] (some setExpr)
    return .assumeProp norm none

  -- 11. Concluding steps: "Hence ...", "Therefore ...", "Thus ...", "So ...", "This follows from ..."
  if let some rest := stripAnyPrefixCI s [
      "hence ", "therefore ", "thus ", "conclude that ", "conclude ",
      "this shows that ", "this shows ", "this gives ", "combining these gives ",
      "combining them gives ", "so we conclude ", "which gives "] then
    let cleaned := replaceAll rest ", which completes the proof" ""
    let cleaned := replaceAll cleaned " which completes the proof" ""
    let (propPart, reason?) := splitReason cleaned
    let prop := normalizeMathExpr propPart concepts
    return .conclude (if prop.isEmpty then none else some prop) reason?

  if let some rest := stripAnyPrefixCI s [
      "this follows from ", "this holds by ", "this follows by ", "exact "] then
    return .conclude none (some (stripMathDelims rest))

  -- 12. "By <reason>, <prop>" (e.g., "By inter_subset_left, A ∩ B ⊆ A." or "By subset_inter, C ⊆ A ∩ B.")
  if let some rest := stripAnyPrefixCI s ["by ", "from ", "using ", "applying ", "apply "] then
    if let some (reasonPart, propPart) := splitFirstComma rest then
      let reason := stripMathDelims reasonPart
      let body := stripAnyPrefixCI propPart ["we have ", "we get ", "we obtain ", "we conclude ", "it follows that "] |>.getD propPart
      let prop := normalizeMathExpr body concepts
      if propPart.toLower.startsWith "we conclude" then
        return .conclude (some prop) (some reason)
      return .derive prop none (some reason)
    else
      -- Standalone "By hx" or "Apply subset_inter"
      return .conclude none (some (stripMathDelims rest))

  -- 13. "Since <reason>, we have <prop>"
  if let some rest := stripAnyPrefixCI s ["since ", "because ", "as "] then
    if let some (reasonPart, propPart) := splitFirstComma rest then
      let body := stripAnyPrefixCI propPart [
        "we have ", "we get ", "we obtain ", "we know that ", "we know ",
        "it follows that ", "then "] |>.getD propPart
      let prop := normalizeMathExpr body concepts
      return .derive prop none (some (normalizeMathExpr reasonPart concepts))

  -- 14. Forward derivations: "Then ...", "We have ...", "Note that ...", "Claim: ..."
  if let some rest := stripAnyPrefixCI s [
      "then ", "we have that ", "we have ", "note that ", "observe that ",
      "we get ", "we obtain ", "claim: ", "we claim that ", "we claim ", "have "] then
    let (propPart, reason?) := splitReason rest
    -- Check optional "name : prop"
    if let [nm, pr] := propPart.splitOn ":" then
      let nm := nm.trimAscii.toString
      if !nm.isEmpty && !nm.contains ' ' then
        return .derive (normalizeMathExpr pr concepts) (some nm) reason?
    return .derive (normalizeMathExpr propPart concepts) none reason?

  return .unknown "Try starting with \"Let x ∈ A.\", \"Since ..., we have ...\", \"By extensionality for sets.\", \"By <theorem>, ...\", or \"Hence ...\"."

/-! ## English Declaration Composer (Theorems, Definitions, Concepts, Notes) -/

/-- Kind of top-level item composed from English. -/
inductive ComposedDeclKind where
  | theorem
  | lemma
  | definition
  | concept
  | note
  deriving Inhabited, Repr, BEq, DecidableEq

instance : ToJson ComposedDeclKind where
  toJson
    | .theorem => "theorem"
    | .lemma => "lemma"
    | .definition => "definition"
    | .concept => "concept"
    | .note => "note"

instance : FromJson ComposedDeclKind where
  fromJson? j := do
    match ← j.getStr? with
    | "theorem" => pure .theorem
    | "lemma" => pure .lemma
    | "definition" => pure .definition
    | "concept" => pure .concept
    | "note" => pure .note
    | other => throw s!"unknown decl kind: {other}"

/-- Generates clean, idiomatic Lean 4 code for a top-level English declaration (theorem, lemma,
definition, distill concept, or textbook passage note). -/
private def escapeLeanString (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc
    | '\t' => acc ++ "\\t"
    | _    => acc.push c

private def hasWholeIdentToken (s : String) (tok : String) : Bool :=
  let isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''
  let parts := s.splitOn tok
  if parts.length ≤ 1 then false
  else
    let rec check : List String → Bool
      | [] | [_] => false
      | a :: b :: rest =>
        let leftOk := match a.toList.getLast? with | some c => !isIdentChar c | none => true
        let rightOk := match b.toList.head? with | some c => !isIdentChar c | none => true
        if leftOk && rightOk then true else check (b :: rest)
    check parts

def composeLeanDecl (kind : ComposedDeclKind) (name : String) (statement : String)
    (extra : String := "") (concepts : Array ConceptSpec := #[]) : String :=
  let cleanName := (name.trimAscii.toString).replace " " "_"
  let declName := if cleanName.isEmpty then "my_claim" else cleanName
  match kind with
  | .note =>
    s!"/-!\n{statement.trimAscii.toString}\n-/"
  | .concept =>
    let defText := escapeLeanString statement.trimAscii.toString
    let notationTrim := extra.trimAscii.toString
    let notationLine :=
      if notationTrim.isEmpty then ""
      else s!"\n  notation := \"{escapeLeanString notationTrim}\""
    s!"distill_concept {declName} where\n  name := \"{escapeLeanString declName}\"\n  definition := \"{defText}\"{notationLine}"
  | .definition =>
    let body := normalizeMathExpr statement concepts
    let params := if extra.trimAscii.toString.isEmpty then "{α : Type} (A B : Set α)" else extra.trimAscii.toString
    s!"def {declName} {params} : Prop :=\n  {body}"
  | .theorem | .lemma => Id.run do
    let kw := if kind == .lemma then "lemma" else "theorem"
    let rawStmt := statement.trimAscii.toString
    -- Auto-infer set binders from standalone capital letters A, B, C appearing in the statement
    let norm := normalizeMathExpr rawStmt concepts
    let mut binders : Array String := #[]
    for v in ["A", "B", "C"] do
      if hasWholeIdentToken norm v then
        binders := binders.push v
    let binderStr :=
      if !extra.trimAscii.toString.isEmpty then extra.trimAscii.toString
      else if binders.isEmpty then ""
      else s!"\{α : Type} ({" ".intercalate binders.toList} : Set α)"
    let spacer := if binderStr.isEmpty then "" else s!" {binderStr}"
    return s!"{kw} {declName}{spacer} : {norm} := by\n  sorry"

end Distill.Bidirectional
