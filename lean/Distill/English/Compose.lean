import Lean
import Distill.English.Notation
import Distill.English.Errors
import Distill.Bidirectional.IR

/-!
# Distill.English.Compose

Compact, Lean-native declaration composer and inline MathLive delimiter normalizer.
Replaces the legacy string-matching `Grammar.lean` composer using
`Distill.English.normalizeLatexToLeanTerm` and Lean 4's own command/term parser.
-/

namespace Distill.English

open Lean Distill.Bidirectional

/-- Normalizes inline MathLive `$...$` / `$$...$$` segments inside a single line of controlled
English (or a bare LaTeX/Lean expression) via `normalizeLatexToLeanTerm`, preserving all
controlled English keywords verbatim. -/
private def normalizeLineMath (line : String) : String := Id.run do
  let chars := line.toList.toArray
  let n := chars.size
  if !chars.contains '$' then
    return normalizeLatexToLeanTerm line
  let mut i : Nat := 0
  let mut out : String := ""
  while i < n do
    if chars[i]! == '$' then
      let isDouble := i + 1 < n && chars[i + 1]! == '$'
      let startIdx := if isDouble then i + 2 else i + 1
      let mut j := startIdx
      let mut found := false
      while j < n do
        if isDouble then
          if j + 1 < n && chars[j]! == '$' && chars[j + 1]! == '$' then
            found := true
            break
        else
          if chars[j]! == '$' then
            found := true
            break
        j := j + 1
      if found then
        let inner := String.ofList (chars.extract startIdx j).toList
        let norm := normalizeLatexToLeanTerm inner
        if !out.isEmpty && !out.endsWith " " && !out.endsWith "(" && !out.endsWith "[" then
          out := out.push ' '
        out := out ++ norm
        i := if isDouble then j + 2 else j + 1
        if i < n && chars[i]! != ' ' && chars[i]! != ',' && chars[i]! != '.' &&
            chars[i]! != ')' && chars[i]! != ']' && chars[i]! != ':' then
          out := out.push ' '
      else
        out := out.push '$'
        i := i + 1
    else
      out := out.push chars[i]!
      i := i + 1
  -- Normalize any remaining bare LaTeX commands outside `$...$`
  normalizeLatexToLeanTerm out

/-- Normalizes MathLive `$...$` / `$$...$$` delimiters across single- or multi-line English
tactic/statement input while preserving line structure and controlled English phrasing. -/
def normalizeEnglishStepMath (raw : String) : String :=
  let lines := raw.splitOn "\n"
  let normLines := lines.map fun l =>
    let ind := String.ofList (l.toList.takeWhile (fun c => c == ' ' || c == '\t'))
    let body := l.trimAscii.toString
    if body.isEmpty then "" else ind ++ normalizeLineMath body
  "\n".intercalate normLines

private def escapeLeanString (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"'  => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc
    | '\t' => acc ++ "\\t"
    | _    => acc.push c

/-- Converts a possibly blank or English-title name into a valid Lean 4 identifier. -/
def sanitizeDeclName (raw : String) : String := Id.run do
  let t := raw.trimAscii.toString
  if t.isEmpty then return "my_claim"
  let isAlreadyValid :=
    match t.toList with
    | [] => false
    | c :: cs => (c.isAlpha || c == '_') && cs.all (fun ch => ch.isAlphanum || ch == '_' || ch == '\'')
  if isAlreadyValid then return t
  let mut out := ""
  let mut prevUnderscore := false
  for c in t.toList do
    if c.isAlphanum then
      out := out.push c.toLower
      prevUnderscore := false
    else if !prevUnderscore && !out.isEmpty then
      out := out.push '_'
      prevUnderscore := true
  let cleaned := out.trimAscii.toString
  let cleaned := if cleaned.endsWith "_" then (cleaned.dropEnd 1).toString else cleaned
  if cleaned.isEmpty then return "my_claim"
  match cleaned.toList with
  | c :: _ => if c.isDigit then s!"claim_{cleaned}" else cleaned
  | [] => "my_claim"

/-- Output of `composeEnglishDeclCore`. -/
structure ComposedDeclOut where
  leanCode : String
  leanName : String
  error? : Option String := none
  parsedFormula? : Option String := none
  deriving Inhabited, Repr

/-- Collects single-letter uppercase set variables (`A`..`Z`, excluding `P`/`Q`/`R` when used as props)
occurring as standalone tokens in `s`. -/
private def collectFreeUpperSetVars (s : String) : Array String := Id.run do
  let chars := s.toList.toArray
  let n := chars.size
  let mut vars : Array String := #[]
  for i in [:n] do
    let c := chars[i]!
    if 'A' ≤ c && c ≤ 'Z' then
      let prevOk := i == 0 || !(chars[i - 1]!.isAlphanum || chars[i - 1]! == '_')
      let nextOk := i + 1 == n || !(chars[i + 1]!.isAlphanum || chars[i + 1]! == '_' || chars[i + 1]! == '\'')
      if prevOk && nextOk then
        let nm := String.singleton c
        if !vars.contains nm then
          vars := vars.push nm
  return vars

/-- Checks whether `s` already looks like a Lean signature containing explicit binders and `:`. -/
private def looksLikeLeanSig (s : String) : Bool :=
  let t := s.trimAscii.toString
  (t.startsWith "(" || t.startsWith "{" || t.startsWith "[") && (t.splitOn ":").length > 1

/-- Strips common English statement prefixes like `"If P, then Q"` into `"P → Q"`. -/
private def desugarSimpleEnglishProp (s : String) : String :=
  let t := s.trimAscii.toString
  let t := if t.endsWith "." then (t.dropEnd 1).toString.trimAscii.toString else t
  let low := t.toLower
  if low.startsWith "if " then
    match t.splitOn ", then " with
    | [lhs, rhs] =>
      let p := (lhs.drop 3).toString.trimAscii.toString
      s!"({p}) → ({rhs.trimAscii.toString})"
    | _ =>
      match t.splitOn " then " with
      | [lhs, rhs] =>
        let p := (lhs.drop 3).toString.trimAscii.toString
        s!"({p}) → ({rhs.trimAscii.toString})"
      | _ => t
  else t

/-- Validates a generated Lean command string against Lean's own parser when `env?` is available. -/
private def validateLeanCommandSyntax (env? : Option Environment) (code : String) : Option String :=
  match env? with
  | none => none
  | some env =>
    match Lean.Parser.runParserCategory env `command code "<compose>" with
    | .ok _ => none
    | .error err => some (translateLeanError err).plain

/-- Composes idiomatic Lean 4 code for a top-level theorem, lemma (always emitting `theorem`),
definition, `distill_concept`, or textbook passage (`/-! ... -/`) using
`normalizeLatexToLeanTerm` and Lean's own parser. -/
def composeEnglishDeclCore (kind : ComposedDeclKind) (name statement extra : String)
    (params? body? : Option String := none) (isProp? : Option Bool := none)
    (env? : Option Environment := none) : ComposedDeclOut :=
  let leanName := sanitizeDeclName name
  match kind with
  | .note =>
    let body := statement.trimAscii.toString
    let title := name.trimAscii.toString
    let code :=
      if title.isEmpty then s!"/-! {body} -/"
      else if body.isEmpty then s!"/-!\n## {title}\n-/"
      else s!"/-!\n## {title}\n{body}\n-/"
    { leanCode := code, leanName }
  | .concept =>
    let target :=
      let ex := extra.trimAscii.toString
      if ex.isEmpty then leanName else ex
    let dispName := if name.trimAscii.toString.isEmpty then target else name.trimAscii.toString
    let defText := statement.trimAscii.toString
    let code :=
      s!"distill_concept {target} where\n  name := \"{escapeLeanString dispName}\"\n  definition := \"{escapeLeanString defText}\""
    { leanCode := code, leanName := target }
  | .definition =>
    let pStr := (params?.getD "").trimAscii.toString
    let bStr := (body?.getD "").trimAscii.toString
    let sStr := normalizeEnglishStepMath statement.trimAscii.toString
    let code :=
      if !bStr.isEmpty then
        let normParams := if pStr.isEmpty then "" else normalizeEnglishStepMath pStr
        let normBody := normalizeEnglishStepMath bStr
        let needsAlpha := ((normParams.splitOn "Set α").length > 1 || (normBody.splitOn "Set α").length > 1) &&
          (normParams.splitOn "α :").length == 1 && (normParams.splitOn "{α").length == 1
        let alphaPrefix := if needsAlpha then "{α : Type} " else ""
        let retTy :=
          if isProp? == some true then " : Prop"
          else if normBody.startsWith "{" && (normBody.splitOn "|").length > 1 then " : Set α"
          else ""
        let binderPart := if normParams.isEmpty then alphaPrefix else s!"{alphaPrefix}{normParams}"
        let space := if binderPart.isEmpty then "" else " "
        s!"def {leanName}{space}{binderPart.trimAscii.toString}{retTy} :=\n  {normBody}"
      else if (sStr.splitOn ":=").length > 1 then
        s!"def {leanName} {sStr}"
      else
        let vars := collectFreeUpperSetVars sStr
        let retTy := if isProp? == some true then " : Prop" else ""
        if vars.isEmpty then
          s!"def {leanName}{retTy} :=\n  {sStr}"
        else
          let binders := " ".intercalate vars.toList
          s!"def {leanName} " ++ "{α : Type} (" ++ binders ++ s!" : Set α){retTy} :=\n  {sStr}"
    let err? := validateLeanCommandSyntax env? code
    { leanCode := code, leanName, error? := err?, parsedFormula? := some sStr }
  | .theorem | .lemma =>
    -- Always emit `theorem` (both `.theorem` and `.lemma` map to Lean `theorem`)
    let normStmt := normalizeEnglishStepMath statement.trimAscii.toString
    let propStr := desugarSimpleEnglishProp normStmt
    let code :=
      if looksLikeLeanSig normStmt then
        let needsAlpha := (normStmt.splitOn "Set α").length > 1 &&
          (normStmt.splitOn "{α").length == 1 && (normStmt.splitOn "(α").length == 1
        let alphaPrefix := if needsAlpha then "{α : Type} " else ""
        s!"theorem {leanName} {alphaPrefix}{normStmt} := by\n  sorry"
      else
        let vars := collectFreeUpperSetVars propStr
        let extraHyps :=
          let ex := normalizeEnglishStepMath extra.trimAscii.toString
          if ex.startsWith "(" || ex.startsWith "{" || ex.startsWith "[" then s!" {ex}" else ""
        if vars.isEmpty then
          s!"theorem {leanName}{extraHyps} : {propStr} := by\n  sorry"
        else
          let binders := " ".intercalate vars.toList
          s!"theorem {leanName} " ++ "{α : Type} (" ++ binders ++ s!" : Set α){extraHyps} : {propStr} := by\n  sorry"
    let err? := validateLeanCommandSyntax env? code
    { leanCode := code, leanName, error? := err?, parsedFormula? := some propStr }

end Distill.English
