import Distill
import Survey.Prose

/-!
# Proofreading

Reads what Distill shows for the files in `scripts/survey/gallery` as a careful reader would, and
points at everything that does not look like mathematical English: Lean that leaks through, words
that are repeated, a sentence without an end. A finding says where it is and quotes the text.

The rules know nothing about how a sentence was made, so they also catch mistakes that nobody
thought of. When someone points out a mistake that no rule finds, add the rule first.
-/

open Lean Distill Distill.Core

namespace Survey

structure Finding where
  file : String
  declName : String
  /-- What is wrong, as a short name that findings are counted by. -/
  kind : String
  text : String

/-- What a reader sees: words, and formulas as LaTeX. -/
inductive Seen where
  | words (s : String)
  | formula (latex : String) (isTypeset : Bool)
  deriving Inhabited, BEq

/-- A formula as it is seen, without the keys of its explanations. -/
private def withoutMarks (latex : String) : String :=
  match latex.splitOn "\\htmlData{says=" with
  | [] => latex
  | first :: rest => first ++ String.join (rest.map fun part => "}".intercalate ((part.splitOn "}").drop 1))

partial def seen (text : RichText) : List Seen :=
  text.toList.flatMap fun
    | .text s => [.words s]
    | .math s latex? => [.formula (withoutMarks (latex?.getD s)) latex?.isSome]
    | .code s => [.words s!"`{s}`"]
    | .atom _ children => seen children

def Seen.show : Seen → String
  | .words s => s
  | .formula s _ => s!"${s}$"

/-- Operators that books write like this, and that LaTeX has no command for. -/
private def operators : List String := ["im", "lcm", "lpf", "span", "tr", "rank"]

/-- The names in `\mathrm{…}`, which are neither symbols nor letters. -/
private def namesIn (latex : String) : List String :=
  let inside (open_ : String) := (latex.splitOn open_).drop 1 |>.map fun rest => (rest.splitOn "}").headD ""
  inside "\\mathrm{" ++ (inside "\\operatorname{").filter (!operators.contains ·)

private def has (s part : String) : Bool := (s.splitOn part).length > 1

private def wordsOf (s : String) : List String :=
  (s.split fun (c : Char) => !(c.isAlphanum || c == '\'' || c == '-' || c == '.' || c == '_' || c == '§')).toStringList.filter (!·.isEmpty)

/-- Mistakes in a formula. `own` are the names that the file defines, which are as they should be. -/
def checkFormula (own : List String) (latex : String) (isTypeset : Bool) : List String := Id.run do
  let mut found := []
  let isVariable := latex.length ≤ 3 && latex.toList.all fun c => c.isAlphanum || c == '\'' || c == '_' || c.val > 0x370
  if !isTypeset && !isVariable && !own.contains latex then found := "formula is not typeset" :: found
  if latex.trimAscii.isEmpty then found := "empty formula" :: found
  if (namesIn latex).any fun n => !own.contains (n.replace "\\_" "_") && n != "id" then found := "Lean name in a formula" :: found
  if ["↑", "✝", "[anonymous]", "?m", ":=", "=>", "\\text{?}"].any (has latex) then found := "Lean syntax in a formula" :: found
  -- `P ∧ (Q ∨ R)` and `{x | ∃ y, …}` are clearer than any words.
  let isMixed := (["\\land", "\\lor", "\\Rightarrow", "\\iff"].filter (has latex)).length > 1 &&
    !["\\forall", "\\exists"].any (has latex)
  if !isMixed && !has latex "\\mid" && ["\\forall", "\\exists", "\\land", "\\lor", "\\Rightarrow", "\\iff", "\\neg"].any (has latex) then
    found := "logic in symbols" :: found
  -- `¬ 0 ≤ x` is `x < 0`, at least for numbers.
  if ["\\nleq", "\\nless", "\\ngeq", "\\ngtr"].any (has latex) && latex.any Char.isDigit then
    found := "comparison that is negated" :: found
  if ["\\text{False}", "\\text{True}"].any (has latex) then found := "True or False in a formula" :: found
  return found

/-- Mistakes in one sentence or several, as they are shown together. -/
def checkText (own : List String) (text : RichText) : List String := Id.run do
  let parts := seen text
  let mut found := parts.flatMap fun | .formula s t => checkFormula own s t | .words _ => []
  let prose := parts.map fun | .words s => s | .formula .. => "§"
  let prose := String.join prose
  let sentence := prose.trimAscii.toString
  if sentence.isEmpty then return "no text" :: found
  if !(sentence.endsWith "." || sentence.endsWith ":") then found := "no full stop" :: found
  if sentence.front.isLower then found := "starts in lower case" :: found
  for (a, b) in (sentence.splitOn ". ").zip ((sentence.splitOn ". ").drop 1) do
    if !a.isEmpty && !b.isEmpty && b.front.isLower then found := "starts in lower case" :: found
  -- "an N", "a k": what counts is how the letter is read.
  for (a, b) in parts.zip (parts.drop 1) do
    if let (.words w, .formula f _) := (a, b) then
      let isVowel := f.length ≤ 3 && "aefhilmnorsxAEFHILMNORSX8".contains f.front
      if (w.endsWith " a " && isVowel) || (w.endsWith " an " && !isVowel) then found := "a or an" :: found
  if has sentence "  " || has sentence " ," || has sentence " ." || has sentence "§§" then found := "spacing" :: found
  if has sentence ".." || has sentence ",," || has sentence ",." then found := "punctuation" :: found
  if "→∀∃λ↦⟨⟩↑✝¬∧∨≤≥∈∉⊆=".toList.any (sentence.contains ·) then found := "symbols among the words" :: found
  let ws := wordsOf sentence
  for w in ws do
    let inner := w.dropSuffix "."
    if inner.contains '.' || w.contains '_' then found := "Lean name among the words" :: found
    if ["fun", "Prop", "True", "False", "Nat", "Int", "sorry"].contains inner.toString then
      found := "Lean word among the words" :: found
  let lower := ws.map (·.toLower)
  for (a, b) in lower.zip (lower.drop 1) do
    if a == b && !["that", "had", "§"].contains a then found := "word twice" :: found
    if b.startsWith "§" then continue
    if (a == "a" && (["a", "e", "i", "o"].any fun v => b.startsWith v) && !["one", "one-to-one"].contains b) ||
       (a == "an" && !(["a", "e", "i", "o", "u", "h", "n", "x"].any fun v => b.startsWith v)) then
      found := "a or an" :: found
  for ((a, _), c) in (lower.zip (lower.drop 1)).zip (lower.drop 2) do
    -- "bound of bound", but not "sets of sets".
    if a == c && !a.endsWith "s" && ["bound", "set", "element", "definition", "suppose", "we"].contains a then
      found := "word twice" :: found
  return found

private def said (text : RichText) : String := String.join ((seen text).map (·.show))

/-- "Take $k = k$", or "Since P, it suffices to show that P". -/
def saysNothing (text : RichText) : List String := Id.run do
  let sentence := said text
  let mut found := []
  if sentence.startsWith "Take " then
    for part in seen text do
      if let .formula f _ := part then
        if let [a, b] := f.splitOn " = " then if a == b then found := "object chosen as itself" :: found
  for marker in ["it suffices to show that ", "we have that "] do
    if let [reason, claim] := sentence.splitOn marker then
      let claim := (claim.dropSuffix ".").toString
      if (reason.splitOn " and ").any fun r => ((r.dropPrefix "Since ").dropPrefix "Because ").toString == claim ++ ", " then
        found := "reason is the claim" :: found
  return found

/-- A long fact is said in full although the reader has seen it, and kinds of objects are said again. -/
def repeatedFacts (before : List String) (steps : List String) : List (String × String) := Id.run do
  let mut found := []
  let mut before := before
  let mut last := ""
  for s in steps do
    if s.startsWith "Since " || s.startsWith "Because " then
      for marker in [", we ", ", it suffices"] do
        let fact := ((((s.splitOn marker).headD "").dropPrefix "Since ").dropPrefix "Because ").toString
        -- After the other facts, as in "Since ε > 0, and for every …".
        let fact := ((fact.splitOn ", and ").getLast?.getD fact)
        if (s.splitOn marker).length > 1 && fact.length > 100 && before.any (has · fact) then
          found := ("long fact in full again", s) :: found
    if let ([_, a], [_, b]) := (last.splitOn "$ be a", s.splitOn "$ be a") then
      if a == b && s.startsWith "Let " && last.startsWith "Let " && !has a "." == !has b "." && (s.splitOn ". ").length == 1 then
        found := ("objects of one kind apart", s) :: found
    before := s :: before
    last := s
  return found

/-- A step repeats what the reader has just read. -/
partial def repeated (parent? : Option String) (steps : Array InteractiveStep) : List String := Id.run do
  let mut found := []
  let mut before? := none
  for s in steps do
    let text := said s.text
    if parent? == some text || before? == some text then found := found ++ [text]
    before? := some text
    found := found ++ repeated (some text) s.children
  return found

/-- Everything that a reader would stumble over in one declaration. -/
def proofread (file : String) (own : List String) (d : InteractiveDecl) : Array Finding := Id.run do
  let finding (kind text : String) : Finding := { file, declName := d.declName, kind, text }
  let mut found := #[]
  let steps := (allSteps d.steps).filter (!·.isUnexplained)
  let texts := (d.statement?.getD #[], false) :: steps.toList.map fun s =>
    (s.text, s.origin == .authored && s.sourceMode == .english)
  for (text, isWritten) in texts do
    for kind in (checkText own text ++ saysNothing text).eraseDups do
      -- The editor typesets what the author writes, and `scripts/test-display.py` looks at that.
      if isWritten && kind == "formula is not typeset" then continue
      -- An inductive type and its elements have the names that the file gives them.
      if d.role == "inductive" && kind == "Lean name in a formula" then continue
      found := found.push (finding kind (said text))
  -- The document shows the source, with these words and formulas.
  if let some written := d.statementSource? then
    -- What the author wrote is typeset by the editor.
    if d.headerOrigin == .lean then
     for kind in (checkText own written).eraseDups.filter ["formula is not typeset", "symbols among the words"].contains do
      found := found.push (finding kind ("on the page: " ++ said written))
  for s in steps do
    let some written := s.sourceText? | continue
    let shown := "on the page: " ++ said written
    if String.join (written.toList.map TextPart.plain) != s.englishSource?.getD "" then
      found := found.push (finding "words of another sentence" (shown ++ " but it is: " ++ s.englishSource?.getD ""))
    let kinds := (checkText own written).filter ["formula is not typeset", "symbols among the words", "Lean name in a formula"].contains
    for kind in kinds.eraseDups do found := found.push (finding kind shown)
  for s in allSteps d.steps do
    if s.isUnexplained then found := found.push (finding "step shown as Lean" (shorten ((s.leanSource? <|> s.tactic?).getD "")))
  let statement := said (d.statement?.getD #[])
  for (kind, text) in repeatedFacts [statement] (steps.toList.map (said ·.text)) do found := found.push (finding kind text)
  for text in repeated none d.steps do found := found.push (finding "step repeats another" text)
  return found

def galleryDir : System.FilePath := "../scripts/survey/gallery"

/-- Proofread a file. Fails if Lean does not accept it, since then the gallery itself is wrong. -/
unsafe def proofreadFile (env : Environment) (path : System.FilePath) : IO (Nat × Array Finding) := do
  let checked ← checkFile env path
  for m in checked.messages.toArray do
    if m.severity == .error then throw <| IO.userError s!"{path}:{m.pos.line}: {← m.data.toString}"
  let inspection ← checked.inspection
  let all := (checked.commands.back?.map fun c => c.state.env.constants.map₂.toList.map (·.1)).getD []
  let own := inspection.declarations.toList.flatMap fun d =>
    let name := d.declName.toName
    -- The parts of a structure and of an inductive type have the names that the file gives them.
    let parts := all.filter (·.getPrefix == name) |>.map (·.getString!)
    [d.declName, name.getString!] ++ parts
  let findings := inspection.declarations.flatMap (proofread (path.fileName.getD "") own)
  let count := inspection.declarations.foldl (fun n d => n + 1 + (allSteps d.steps).size) 0
  return (count, findings)

end Survey
