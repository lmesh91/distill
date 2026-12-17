import Distill.Bidirectional.IR
import Distill.Informalizer.Concept

/-!
# General Deterministic Reversible Grammar & Flexible English Parser

Parses natural mathematical English into structured proof steps and declarations across
arbitrary rephrasings without requiring an LLM. Covers set theory and propositional/predicate
logic constructs (`Set`, `∈`, `∉`, `⊆`, `∩`, `∪`, `=`, `∧`, `∨`, `→`, `∀`, `¬`, `{x | p x}`,
compound conditional sentences like `"If x ∈ A ∩ B, then x ∈ A."`, arbitrary-element conclusions
like `"Therefore A ∩ B ⊆ A because x was arbitrary."`, and incremental English theorem
statements like `"Let A, B be sets."` + `"Then A ∩ B ⊆ A."`).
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

/-- Rewrites natural English membership-in-both/either phrases like
`"x is in both A and B"` → `"x ∈ A ∧ x ∈ B"` and `"x is in A and B"` → `"x ∈ A ∧ x ∈ B"`. -/
private def expandEnglishMembershipConjunctions (raw : String) : String := Id.run do
  let mut s := raw
  let patterns : List (String × String × String) := [
    (" belongs to both ", " and ", "∧"),
    (" is in both ", " and ", "∧"),
    (" lies in both ", " and ", "∧"),
    (" is an element of both ", " and ", "∧"),
    (" belongs to either ", " or ", "∨"),
    (" is in either ", " or ", "∨"),
    (" lies in either ", " or ", "∨"),
    (" is an element of either ", " or ", "∨"),
    (" belongs to ", " and ", "∧"),
    (" is in ", " and ", "∧"),
    (" lies in ", " and ", "∧"),
    (" is an element of ", " and ", "∧"),
    (" belongs to ", " or ", "∨"),
    (" is in ", " or ", "∨"),
    (" lies in ", " or ", "∨"),
    (" is an element of ", " or ", "∨")
  ]
  for (mid, conj, op) in patterns do
    if let [lhs, rhs] := s.splitOn mid then
      if let [a, b] := rhs.splitOn conj then
        let x := lhs.trimAscii.toString
        let a := a.trimAscii.toString
        let b := b.trimAscii.toString
        let bHasVerb := hasSubstr b "∈" || hasSubstr b "∉" || hasSubstr b " is " || hasSubstr b " belongs " || hasSubstr b " lies " || hasSubstr b "⊆"
        if !x.isEmpty && !a.isEmpty && !b.isEmpty && !bHasVerb then
          s := s!"{x} ∈ {a} {op} {x} ∈ {b}"
  return s

/-- Normalizes LaTeX, Unicode, ASCII, and natural English math phrases into clean Lean 4 syntax.
Also applies any custom `ConceptSpec` phrases registered in the environment. -/
def normalizeMathExpr (raw : String) (concepts : Array ConceptSpec := #[]) : String := Id.run do
  let mut s := stripMathDelims raw
  -- Strip leading "both " or "either " when followed by a conjunction/disjunction
  if s.toLower.startsWith "both " then
    s := (s.drop 5).trimAscii.toString
  else if s.toLower.startsWith "either " then
    s := (s.drop 7).trimAscii.toString
  s := expandEnglishMembershipConjunctions s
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
    ("\\notin", "∉"), ("\\not\\in", "∉"), ("\\in", "∈"),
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
    (" lies in ", " ∈ "),
    (" is in ", " ∈ "),
    (" is a subset of ", " ⊆ "),
    (" is contained in ", " ⊆ "),
    (" is included in ", " ⊆ "),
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
    (" is equal to ", " = "),
    (" in ", " ∈ "),
    ("/\\", "∧"),
    ("\\/", "∨")
  ]
  for (pat, rep) in phraseSubs do
    s := replaceAll s pat rep
  -- Ensure spacing around binary Unicode operators when typed densely (e.g. `A∩B⊆A`)
  for op in ["⊆", "∉", "∈", "∩", "∪", "∧", "∨", "→", "↔", "≠", "="] do
    s := replaceAll s op s!" {op} "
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
  /-- Assume a proposition: "Assume $P$." / "Suppose $P$." -/
  | assumeProp (prop : String) (name? : Option String := none)
  /-- Conditional / combined introduction + derivation:
  "If $x \in A \cap B$, then $x \in A$." (optionally with trailing conclusion ", so $A \cap B \subseteq A$"). -/
  | ifThen (antecedent : String) (consequent : String) (conclusion? : Option String := none)
  /-- Forward derivation / intermediate fact: "Then $x \in A$." / "By `hCA`, $x \in A$." -/
  | derive (prop : String) (name? : Option String := none) (reason? : Option String := none)
  /-- Unfold a definition (e.g. intersection, subset, union) into a fact. -/
  | byDefinition (conceptName : String) (prop? : Option String := none)
  /-- Apply set extensionality: "By extensionality for sets." / "We show $A \subseteq B$ and $B \subseteq A$." -/
  | extensionality
  /-- Split a conjunction goal: "Show both sides." / "Split." -/
  | splitConj
  /-- Choose left or right disjunct: "Prove the left side." / "Prove the right side." -/
  | chooseSide (isLeft : Bool)
  /-- Case analysis on a hypothesis or disjunction: "By cases on `h`." / "Either $x \in A$ or $x \in B$." -/
  | caseSplit (hypOrProp : String)
  /-- Conclude the current goal: "Hence $x \in A$." / "Therefore $A \cap B \subseteq A$ because $x$ was arbitrary." -/
  | conclude (prop? : Option String := none) (reason? : Option String := none) (byArbitrary : Bool := false)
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

/-- Checks whether a string looks like a mathematical formula (contains math operators or `$`). -/
private def looksLikeMathFormula (s : String) : Bool :=
  let ops := ["∈", "∉", "⊆", "∩", "∪", "∧", "∨", "→", "↔", "=", "∀", "∃", "¬", "≠"]
  ops.any (hasSubstr s)

/-- Strips trailing arbitrary-element remarks (`because x was arbitrary`, `since x is arbitrary`,
`as x was arbitrary`, `which completes the proof`, `as desired`) and reports whether an
arbitrary-element justification was present. -/
private def stripArbitraryRemark (s : String) : String × Bool := Id.run do
  let low := s.toLower
  let hasArb := hasSubstr low "was arbitrary" || hasSubstr low "is arbitrary" ||
    hasSubstr low "were arbitrary" || hasSubstr low "for arbitrary"
  let mut out := s
  for sep in [", because ", " because ", ", since ", " since ", ", as ", " as "] do
    let parts := out.splitOn sep
    if parts.length ≥ 2 then
      let tailLow := (parts.getLast!).toLower
      if hasSubstr tailLow "arbitrary" || hasSubstr tailLow "desired" || hasSubstr tailLow "completes" then
        out := sep.intercalate parts.dropLast
  for phrase in [
    ", which completes the proof", " which completes the proof",
    ", as desired", " as desired", ", qed", " qed", ", q.e.d.", " q.e.d."
  ] do
    if out.toLower.endsWith phrase then
      out := (out.dropEnd phrase.length).trimAscii.toString
  return (stripTrailingPunct out, hasArb)

/-- Extracts an optional trailing `(by X)` or `by X` or `from X` justification. -/
private def splitReason (s : String) : String × Option String :=
  let s := stripTrailingPunct s
  if let [before, after] := s.splitOn "(by " then
    let r := (after.dropEnd (if after.endsWith ")" then 1 else 0)).trimAscii.toString
    (stripTrailingPunct before, some (stripMathDelims r))
  else if let [before, after] := s.splitOn " by " then
    (stripTrailingPunct before, some (stripMathDelims after))
  else if let [before, after] := s.splitOn " from " then
    (stripTrailingPunct before, some (stripMathDelims after))
  else if let [before, after] := s.splitOn " using " then
    (stripTrailingPunct before, some (stripMathDelims after))
  else (s, none)

/-- Splits an English clause at the first comma `, ` if present. -/
private def splitFirstComma (s : String) : Option (String × String) :=
  match s.splitOn "," with
  | [] | [_] => none
  | head :: rest => some (head.trimAscii.toString, (",".intercalate rest).trimAscii.toString)

/-- Splits an optional trailing concluding clause (`, so R`, `, hence R`, `, therefore R`, `, thus R`). -/
private def splitTrailingConclusion (s : String) : String × Option String := Id.run do
  for sep in [", so ", "; so ", ", hence ", "; hence ", ", therefore ", "; therefore ", ", thus ", "; thus "] do
    let parts := s.splitOn sep
    if parts.length == 2 then
      return (stripTrailingPunct parts[0]!, some (stripTrailingPunct parts[1]!))
  return (s, none)

/-- Splits `raw` into individual sentences on newlines or `. ` outside `$...$` math spans. -/
def splitSentencesOutsideMath (raw : String) : Array String := Id.run do
  let chars := raw.toList.toArray
  let mut out : Array String := #[]
  let mut cur : List Char := []
  let mut inMath : Bool := false
  let mut i : Nat := 0
  while i < chars.size do
    let c := chars[i]!
    if c == '$' then
      inMath := !inMath
      cur := cur ++ [c]
      i := i + 1
    else if !inMath && c == '\n' then
      let seg := stripTrailingPunct (String.ofList cur)
      if !seg.isEmpty then out := out.push seg
      cur := []
      i := i + 1
    else if !inMath && c == '.' && i + 1 < chars.size && chars[i + 1]! == ' ' then
      let seg := stripTrailingPunct (String.ofList cur)
      let lowSeg := seg.toLower
      if lowSeg.endsWith "e.g" || lowSeg.endsWith "i.e" || lowSeg.endsWith "q.e" || lowSeg.endsWith "q.e.d" then
        cur := cur ++ [c]
        i := i + 1
      else
        if !seg.isEmpty then out := out.push seg
        cur := []
        i := i + 2
    else
      cur := cur ++ [c]
      i := i + 1
  let tail := stripTrailingPunct (String.ofList cur)
  if !tail.isEmpty then out := out.push tail
  return out

def parseEnglishStep (raw : String) (concepts : Array ConceptSpec := #[]) : ParsedStep := Id.run do
  let s0 := stripTrailingPunct raw
  let s := stripAnyPrefixCI s0 [
    "in addition, ", "in addition ", "in particular, ", "in particular ",
    "furthermore, ", "furthermore ", "similarly, ", "similarly ",
    "likewise, ", "likewise ", "moreover, ", "moreover ",
    "finally, ", "finally ", "clearly, ", "clearly ", "obviously, ", "obviously ",
    "first, ", "second, ", "next, ", "next ", "now, ", "now ", "also, ", "also "
  ] |>.getD s0
  if s.isEmpty then
    return .unknown "Write a proof step in English, e.g. \"If x ∈ A ∩ B, then x ∈ A.\" or \"Let x ∈ A.\""
  let low := s.toLower

  -- 1. Explicit gap / sorry / TODO
  if low == "sorry" || low == "todo" || low == "..." || low == "to be proved" ||
     low.startsWith "it remains to show" || low.startsWith "todo:" || low.startsWith "gap:" then
    return .gap (some s)

  -- 2. Extensionality (many natural phrasings)
  if hasSubstr low "extensionality" || low == "ext" ||
     hasSubstr low "both inclusions" ||
     hasSubstr low "each is a subset of the other" ||
     hasSubstr low "mutual inclusion" ||
     hasSubstr low "two sets are equal if they have the same elements" ||
     ((low.startsWith "we show " || low.startsWith "we prove " || low.startsWith "it suffices to show " ||
       low.startsWith "show that ") &&
      hasSubstr (normalizeMathExpr s concepts) "⊆" && hasSubstr (normalizeMathExpr s concepts) "∧") then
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

  -- 5. Cases / Disjunction split
  if let some rest := stripAnyPrefixCI s [
      "by cases on ", "case analysis on ", "cases on ", "split cases on ",
      "consider cases on ", "consider the cases ", "cases "] then
    let target := stripMathDelims rest
    if !target.isEmpty then
      return .caseSplit target
  if low.startsWith "either " && hasSubstr low " or " then
    return .caseSplit (normalizeMathExpr s concepts)

  -- 6. Reflexivity / QED / Done
  if low == "rfl" || hasSubstr low "by reflexivity" || low == "reflexivity" then
    return .conclude none (some "rfl") false
  if low == "done" || low == "qed" || low == "q.e.d" || low == "this completes the proof" ||
     low == "as desired" || low == "which completes the proof" then
    return .conclude none none false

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

  -- 8. Conditional / combined introduction + body:
  --    "If x ∈ A ∩ B, then x ∈ A." / "Whenever x ∈ A ∩ B, x ∈ A." / "For any x ∈ A ∩ B, x ∈ A."
  --    "Suppose x ∈ A ∩ B; then x ∈ A." / "Let x ∈ A ∩ B; then x ∈ A."
  if let some rest := stripAnyPrefixCI s [
      "if ", "whenever ", "for any ", "for all ", "for every "] then
    let (bodyNoConc, conc?) := splitTrailingConclusion rest
    let splitIf? : Option (String × String) :=
      if let [a, b] := bodyNoConc.splitOn ", then " then some (a, b)
      else if let [a, b] := bodyNoConc.splitOn " then " then some (a, b)
      else if let [a, b] := bodyNoConc.splitOn "; then " then some (a, b)
      else splitFirstComma bodyNoConc
    if let some (antRaw, consRaw) := splitIf? then
      let consClean := stripAnyPrefixCI consRaw [
        "then ", "we have that ", "we have ", "we get ", "we obtain ", "it follows that ", "in particular, "
      ] |>.getD consRaw
      let ant := normalizeMathExpr antRaw concepts
      let cons := normalizeMathExpr consClean concepts
      let concNorm? := conc?.map fun c => normalizeMathExpr (stripArbitraryRemark c).1 concepts
      if !ant.isEmpty && !cons.isEmpty then
        return .ifThen ant cons concNorm?

  -- Semicolon/comma compound intro+then: "Suppose x ∈ A ∩ B; then x ∈ A." / "Let x ∈ A ∩ B, so x ∈ A."
  if let some rest := stripAnyPrefixCI s ["suppose that ", "suppose ", "assume that ", "assume ", "let ", "take ", "given "] then
    let compoundSplit? : Option (String × String) :=
      if let [a, b] := rest.splitOn "; then " then some (a, b)
      else if let [a, b] := rest.splitOn ", then " then some (a, b)
      else if let [a, b] := rest.splitOn ", so " then some (a, b)
      else if let [a, b] := rest.splitOn "; " then some (a, b)
      else none
    if let some (antRaw, consRaw) := compoundSplit? then
      let ant := normalizeMathExpr antRaw concepts
      let consClean := stripAnyPrefixCI consRaw ["then ", "we have ", "we get ", "we obtain "] |>.getD consRaw
      let cons := normalizeMathExpr consClean concepts
      if looksLikeMathFormula ant && looksLikeMathFormula cons then
        return .ifThen ant cons none

  -- 9. "Since x was arbitrary, A ∩ B ⊆ A." / "Because x is arbitrary, ..."
  if let some rest := stripAnyPrefixCI s ["since ", "because ", "as "] then
    if let some (reasonPart, propPart) := splitFirstComma rest then
      let rLow := reasonPart.toLower
      if hasSubstr rLow "arbitrary" then
        let body := stripAnyPrefixCI propPart [
          "we have ", "we conclude that ", "we conclude ", "it follows that ", "then "
        ] |>.getD propPart
        let prop := normalizeMathExpr (stripArbitraryRemark body).1 concepts
        return .conclude (if prop.isEmpty then none else some prop) none true

  -- 10. "By definition of <concept>, <prop>"
  if let some rest := stripAnyPrefixCI s [
      "by the definition of ", "by definition of ", "from the definition of "] then
    if let some (conceptPart, propPart) := splitFirstComma rest then
      let body := stripAnyPrefixCI propPart [
        "we have ", "we get ", "we obtain ", "it follows that ", "we know "
      ] |>.getD propPart
      let prop := normalizeMathExpr body concepts
      return .byDefinition conceptPart.toLower (if prop.isEmpty then none else some prop)
    else
      return .byDefinition rest.toLower none

  -- 11. "Let ..." / "Take ..." / "Fix ..." / "Consider ..." / "Given ..." / "Pick ..."
  if let some rest := stripAnyPrefixCI s [
      "let ", "take an arbitrary ", "take arbitrary ", "take any ", "take an element ", "take ",
      "pick an arbitrary ", "pick any ", "pick ",
      "fix an arbitrary ", "fix any ", "fix ",
      "consider an arbitrary ", "consider any ", "consider ",
      "given an arbitrary ", "given any ", "given "] then
    if let [lhs, rhs] := rest.splitOn " be " then
      let rhsLow := rhs.toLower
      if let some setPart := stripAnyPrefixCI rhs [
          "an arbitrary element of ", "an element of ", "arbitrary in ", "a member of ", "in "] then
        let vars := (stripMathDelims lhs).splitOn "," |>.filterMap fun v =>
          let v := v.trimAscii.toString
          if v.isEmpty then none else some v
        return .introElement vars.toArray (some (normalizeMathExpr setPart concepts))
      else if rhsLow.startsWith "arbitrary" || rhsLow.startsWith "an arbitrary" || rhsLow.startsWith "any" then
        let vars := (stripMathDelims lhs).splitOn "," |>.filterMap fun v =>
          let v := v.trimAscii.toString
          if v.isEmpty then none else some v
        return .introElement vars.toArray none
    let norm := normalizeMathExpr rest concepts
    if let [lhs, rhs] := norm.splitOn "∈" then
      let vars := (lhs.splitOn ",").filterMap fun v =>
        let v := v.trimAscii.toString
        if v.isEmpty then none else some v
      let setExpr := rhs.trimAscii.toString
      if !vars.isEmpty && !setExpr.isEmpty then
        return .introElement vars.toArray (some setExpr)
    let vars := (stripMathDelims rest).splitOn "," |>.filterMap fun v =>
      let v := v.trimAscii.toString
      if v.isEmpty then none else some v
    if !vars.isEmpty && vars.all (fun v => !v.contains ' ') then
      return .introElement vars.toArray none

  -- 12. "Suppose ..." / "Assume ..."
  if let some rest := stripAnyPrefixCI s [
      "suppose that ", "suppose ", "assume that ", "assume "] then
    let norm := normalizeMathExpr rest concepts
    if let [lhs, rhs] := norm.splitOn "∈" then
      let v := lhs.trimAscii.toString
      let setExpr := rhs.trimAscii.toString
      if !v.isEmpty && !v.contains ' ' && !setExpr.isEmpty then
        return .introElement #[v] (some setExpr)
    return .assumeProp norm none

  -- 13. Concluding steps: "Hence ...", "Therefore ...", "Thus ...", "So ...", "This proves ..."
  if let some rest := stripAnyPrefixCI s [
      "hence ", "therefore ", "thus ", "conclude that ", "conclude ",
      "we conclude that ", "we conclude ",
      "this proves that ", "this proves ", "this shows that ", "this shows ",
      "this gives ", "combining these gives ", "combining them gives ",
      "so we conclude that ", "so we conclude ", "so ", "which gives ", "which proves "] then
    let (cleaned, byArb) := stripArbitraryRemark rest
    let (propPart, reason?) := splitReason cleaned
    let prop := normalizeMathExpr propPart concepts
    return .conclude (if prop.isEmpty then none else some prop) reason? byArb

  if let some rest := stripAnyPrefixCI s [
      "this follows from ", "this holds by ", "this follows by ", "exact "] then
    return .conclude none (some (stripMathDelims rest)) false

  -- 14. "By <reason>, <prop>"
  if let some rest := stripAnyPrefixCI s ["by ", "from ", "using ", "applying ", "apply "] then
    if let some (reasonPart, propPart) := splitFirstComma rest then
      let reason := stripMathDelims reasonPart
      let body := stripAnyPrefixCI propPart [
        "we have ", "we get ", "we obtain ", "we conclude that ", "we conclude ", "it follows that "
      ] |>.getD propPart
      let (cleaned, byArb) := stripArbitraryRemark body
      let prop := normalizeMathExpr cleaned concepts
      if propPart.toLower.startsWith "we conclude" then
        return .conclude (some prop) (some reason) byArb
      return .derive prop none (some reason)
    else
      return .conclude none (some (stripMathDelims rest)) false

  -- 15. "Since <reason>, we have <prop>"
  if let some rest := stripAnyPrefixCI s ["since ", "because ", "as "] then
    if let some (reasonPart, propPart) := splitFirstComma rest then
      let body := stripAnyPrefixCI propPart [
        "we have that ", "we have ", "we get ", "we obtain ", "we know that ", "we know ",
        "it follows that ", "in particular, ", "then "
      ] |>.getD propPart
      let prop := normalizeMathExpr body concepts
      return .derive prop none (some (normalizeMathExpr reasonPart concepts))

  -- 16. Forward derivations: "Then ...", "We have ...", "In particular, ...", "Note that ..."
  if let some rest := stripAnyPrefixCI s [
      "then ", "we have that ", "we have ", "note that ", "observe that ",
      "in particular, ", "in particular ", "it follows that ", "clearly, ", "clearly ",
      "we get ", "we obtain ", "claim: ", "we claim that ", "we claim ", "have "] then
    let (propPart, reason?) := splitReason rest
    if let [nm, pr] := propPart.splitOn ":" then
      let nm := nm.trimAscii.toString
      if !nm.isEmpty && !nm.contains ' ' then
        return .derive (normalizeMathExpr pr concepts) (some nm) reason?
    return .derive (normalizeMathExpr propPart concepts) none reason?

  -- 17. Bare mathematical statement (e.g. "$x \in A$." or "$x \in A$ and $x \in B$.")
  let (cleaned, byArb) := stripArbitraryRemark s
  let (propPart, reason?) := splitReason cleaned
  let bareNorm := normalizeMathExpr propPart concepts
  if looksLikeMathFormula bareNorm then
    if byArb then
      return .conclude (some bareNorm) reason? true
    return .derive bareNorm none reason?

  return .unknown "Could not interpret this step automatically."

/-- Parses a possibly multi-sentence English input (or `"We have P, so Q."`) into a sequence
of `ParsedStep`s so compound prose executes cleanly step-by-step. -/
def parseEnglishSteps (raw : String) (concepts : Array ConceptSpec := #[]) : Array ParsedStep := Id.run do
  let sentences := splitSentencesOutsideMath raw
  if sentences.isEmpty then
    return #[parseEnglishStep raw concepts]
  let mut out : Array ParsedStep := #[]
  for sent in sentences do
    let low := sent.toLower
    let isConditional := low.startsWith "if " || low.startsWith "whenever " ||
      low.startsWith "for any " || low.startsWith "for all " || low.startsWith "for every "
    if !isConditional then
      let (head, conc?) := splitTrailingConclusion sent
      if let some conc := conc? then
        let pHead := parseEnglishStep head concepts
        let (concClean, byArb) := stripArbitraryRemark conc
        let (concProp, concReason?) := splitReason concClean
        let concNorm := normalizeMathExpr concProp concepts
        let pTail : ParsedStep :=
          if concNorm.isEmpty then .conclude none concReason? byArb
          else .conclude (some concNorm) concReason? byArb
        out := out.push pHead |>.push pTail
        continue
    out := out.push (parseEnglishStep sent concepts)
  return out

/-! ## Incremental English Statement / Declaration Builder -/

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

/-- Parses variable names from a binder list like `"$A$, $B$"` or `"A, B, and C"`. -/
private def parseVarList (raw : String) : Array String := Id.run do
  let s := stripMathDelims raw
  let s := replaceAll s ", and " ","
  let s := replaceAll s " and " ","
  let mut out : Array String := #[]
  for tok in s.splitOn "," do
    let v := tok.trimAscii.toString
    if !v.isEmpty && !v.contains ' ' then
      out := out.push v
  return out

/-- Composes a complete Lean 4 declaration from natural English statement lines
(e.g. `"Let $A$, $B$ be sets.\nThen $A \cap B \subseteq A$."` or `"Let A, B, C be sets.\nSuppose C ⊆ A and C ⊆ B.\nThen C ⊆ A ∩ B."`).
If `extra` is given as an English title (for `theorem`/`lemma`), emits a `distill_citation` as well. -/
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
    -- Pure Lean 4 (without Mathlib) uses `theorem` for both theorems and lemmas.
    let kw := "theorem"
    let rawLines := (splitSentencesOutsideMath statement).toList
    let mut setBinders : Array String := #[]
    let mut propHyps : Array String := #[]
    let mut goalStmt : String := ""
    for line in rawLines do
      -- 1. Binder line: "Let A, B be sets [and x ∈ A]." / "Suppose A and B are sets." / "For any sets X and Y, <goal>"
      if let some rest := stripAnyPrefixCI line ["let ", "suppose ", "given ", "for any ", "for all "] then
        if let [lhs, rhs] := rest.splitOn " be " then
          if hasSubstr rhs.toLower "set" then
            for v in parseVarList lhs do
              if !setBinders.contains v then setBinders := setBinders.push v
            -- Preserve trailing inline premise such as "sets and $x \in S$"
            if let [_, trailing] := rhs.splitOn " and " then
              let normT := normalizeMathExpr trailing concepts
              if hasSubstr normT "∈" || hasSubstr normT "∉" || hasSubstr normT "⊆" || hasSubstr normT "=" then
                propHyps := propHyps.push normT
            continue
        if let [lhs, rhs] := rest.splitOn " are " then
          if hasSubstr rhs.toLower "set" then
            for v in parseVarList lhs do
              if !setBinders.contains v then setBinders := setBinders.push v
            if let [_, trailing] := rhs.splitOn " and " then
              let normT := normalizeMathExpr trailing concepts
              if hasSubstr normT "∈" || hasSubstr normT "∉" || hasSubstr normT "⊆" || hasSubstr normT "=" then
                propHyps := propHyps.push normT
            continue
        if let some restSet := stripAnyPrefixCI rest ["sets ", "set "] then
          -- Handle single-sentence `"For any sets X and Y, X ∩ Y ⊆ Y"` by splitting at `, `
          match splitFirstComma restSet with
          | some (varsPart, afterComma) =>
            let normAfter := normalizeMathExpr afterComma concepts
            if hasSubstr normAfter "⊆" || hasSubstr normAfter "=" || hasSubstr normAfter "∈" || hasSubstr normAfter "→" then
              for v in parseVarList varsPart do
                if !setBinders.contains v then setBinders := setBinders.push v
              let cleanedAfter := stripAnyPrefixCI afterComma [
                "then ", "show that ", "show ", "prove that ", "prove ", "we have "
              ] |>.getD afterComma
              goalStmt := normalizeMathExpr cleanedAfter concepts
              continue
            else
              for v in parseVarList restSet do
                if !setBinders.contains v then setBinders := setBinders.push v
              continue
          | none =>
            for v in parseVarList restSet do
              if !setBinders.contains v then setBinders := setBinders.push v
            continue
      -- 2. Hypothesis line: "Suppose C ⊆ A and C ⊆ B." / "Assume ..."
      if let some rest := stripAnyPrefixCI line ["suppose that ", "suppose ", "assume that ", "assume ", "if ", "with "] then
        let norm := normalizeMathExpr rest concepts
        for part in norm.splitOn "∧" do
          let p := part.trimAscii.toString
          if !p.isEmpty then propHyps := propHyps.push p
        continue
      -- 3. Conclusion line: "Then A ∩ B ⊆ A." / "Show ..." / "Show that ..." / bare formula
      let cleaned := stripAnyPrefixCI line [
        "then ", "show that ", "show ", "prove that ", "prove ", "we have ", "we want to show that ", "we want to show "
      ] |>.getD line
      goalStmt := normalizeMathExpr cleaned concepts

    if goalStmt.isEmpty then
      goalStmt := normalizeMathExpr statement concepts

    -- General free-variable inference from syntactic roles in goal/hyps (no hardcoded A/B/C list!)
    let allFormulaText := goalStmt ++ " " ++ " ".intercalate propHyps.toList
    let mut elemBinders : Array String := #[]
    let keywords : List String := ["Set", "Prop", "Type", "Nat", "Bool", "True", "False", "Int", "Option", "List", "And", "Or", "Not"]
    let tokens := (allFormulaText.replace "(" " ").replace ")" " " |>.replace "," " " |>.splitOn " "
      |>.filter (fun t => !t.isEmpty)
    let tokArr := tokens.toArray
    for (tok, idx) in tokArr.zipIdx do
      let prev? := if idx > 0 then tokArr[idx - 1]? else none
      let next? := tokArr[idx + 1]?
      let isIdent := !tok.isEmpty && tok.toList.all (fun c => c.isAlphanum || c == '_' || c == '\'') &&
        (match tok.toList[0]? with | some c => c.isAlpha || c == '_' | none => false) &&
        !keywords.contains tok
      if isIdent then
        let boundByQuant := prev? == some "∀" || prev? == some "∃"
        if !boundByQuant then
          if next? == some "∈" || next? == some "∉" then
            if !elemBinders.contains tok && !setBinders.contains tok then
              elemBinders := elemBinders.push tok
          else if prev? == some "∈" || prev? == some "∉" ||
                  prev? == some "⊆" || next? == some "⊆" ||
                  prev? == some "∩" || next? == some "∩" ||
                  prev? == some "∪" || next? == some "∪" then
            if !setBinders.contains tok && !elemBinders.contains tok then
              setBinders := setBinders.push tok

    let mut binderParts : Array String := #[]
    if !setBinders.isEmpty || !elemBinders.isEmpty then
      binderParts := binderParts.push "{α : Type}"
    if !setBinders.isEmpty then
      binderParts := binderParts.push s!"({" ".intercalate setBinders.toList} : Set α)"
    if !elemBinders.isEmpty then
      binderParts := binderParts.push s!"({" ".intercalate elemBinders.toList} : α)"
    for (hp, idx) in propHyps.zipIdx do
      let hName := if propHyps.size == 1 then "h" else s!"h{idx + 1}"
      binderParts := binderParts.push s!"({hName} : {hp})"

    let extraTrim := extra.trimAscii.toString
    -- If `extra` looks like raw Lean binders (`(...)` or `{...}`), use it as binders;
    -- otherwise treat it as an English title and emit `distill_citation`.
    let (binderStr, citationLine) :=
      if extraTrim.startsWith "(" || extraTrim.startsWith "{" then
        (extraTrim, "")
      else if !extraTrim.isEmpty then
        (" ".intercalate binderParts.toList,
         s!"\n\ndistill_citation {declName} \"{escapeLeanString extraTrim}\"")
      else
        (" ".intercalate binderParts.toList, "")

    let spacer := if binderStr.isEmpty then "" else s!" {binderStr}"
    return s!"{kw} {declName}{spacer} : {goalStmt} := by\n  sorry{citationLine}"

end Distill.Bidirectional
