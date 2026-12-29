import Distill.English.Wording

/-!
# Suggested readings

For a sentence that cannot be read, the closest ones that can. Small changes are tried, and only what
the parser accepts is suggested: a word spelled right or left out, another way to begin, or two
sentences instead of one. The text only changes when its author accepts a suggestion.
-/

namespace Distill.English

open Lean Distill.Core

/-- Words of sentences that are not in a wording. -/
private def commonWords : List String := [
  "a", "an", "all", "be", "been", "were", "was", "has", "have", "can", "no", "on", "at", "any", "each", "both", "either", "when", "and", "are", "as", "because", "by", "definition", "every", "exists", "exist", "for", "from", "hence",
  "if", "in", "is", "it", "let", "not", "of", "only", "or", "our", "since", "so", "some", "such", "suppose", "that",
  "the", "then", "there", "therefore", "this", "thus", "to", "we", "which", "with", "contradiction", "assume"]

private def isWord (s : String) : Bool := s.length > 1 && s.toList.all Char.isAlpha

/-- `text`, with what is done to each part that is a word, one at a time. A comma stays. -/
private def changeOneWord (parts : List String) (change : String → List (Option String)) : List (List String) :=
  (List.range parts.length).flatMap fun i =>
    let part := parts[i]!
    let word := part.takeWhile Char.isAlpha |>.toString
    let rest := (part.drop word.length).toString
    if !isWord word || rest.length > 1 then [] else
      (change word).map fun
        | some new => parts.set i (new ++ rest)
        | none => parts.eraseIdx i

/-- Words that a sentence means something else without. They are never left out. -/
private def neededWords : List String := [
  "not", "no", "none", "never", "neither", "nor", "cannot", "unless", "if", "only", "without", "suppose", "assume",
  "otherwise", "contradiction", "false", "every", "some", "all", "exists", "unique", "most", "least", "or"]

private def keepsNeededWords (before after : List String) : Bool :=
  let needed (parts : List String) := parts.filterMap fun part =>
    let word := (part.takeWhile Char.isAlpha).toString.toLower
    if neededWords.contains word then some word else none
  (needed before).all (needed after).contains

/-- What follows one of these is not the claim of a sentence: "Rewrite using a = b" does not claim it. -/
private def beforeAnObject : List String := [
  "using", "by", "with", "from", "of", "because", "since", "to", "for", "at", "in", "on", "as", "when", "via", "apply",
  "and", "where", "until", "let", "take", "choose", "define"]

/-- Up to `limit` sentences that are like this one and can be read, the closest first. `known` are names
that stand for something here, and are not words. With them comes the claim that
they make if it still has to be checked: that it can be read does not mean that it makes sense. -/
def suggestReadings (env : Environment) (sentence : String) (known : String → Bool := fun _ => false)
    (limit : Nat := 3) : Array String × Option Syntax := Id.run do
  let sentence := (sentence.trimAscii.toString.dropSuffix ".").trimAscii.toString
  if sentence.length > 300 then return (#[], none)
  let isRead (s : String) : Bool := (Parser.runParserCategory env `distill_sentence (s ++ ".")).isOk
  -- "So n^2 = 2k + 1 which is odd"
  for word in ["which", "a contradiction"] do
    if let first :: more@(_ :: _) := sentence.splitOn s!" {word} " then
      let s := s!"{first}, {word} {s!" {word} ".intercalate more}"
      if !first.endsWith "," && isRead s then return (#[s ++ "."], none)
  let words := commonWords ++ (wordingWordsExt.getState env).toList
  let parts := (sentence.split Char.isWhitespace).toStringList.filter (!·.isEmpty)
  let mut found : Array String := #[]
  let mut tries := 0
  -- A word that is almost one of ours.
  let respelled := changeOneWord parts fun word =>
    if known word || words.contains word.toLower then [] else
      let near := (words.filterMap fun w => if w.length < 3 then none else
        -- In a short word, a second mistake makes it any other word.
        let limit := if word.length < 3 then 0 else if word.length > 4 then 2 else 1
        (Lean.EditDistance.levenshtein word.toLower w limit).bind fun d => if d ≤ limit then some (d, w) else none).mergeSort (·.1 ≤ ·.1)
      (near.take 2).map fun (_, w) => some (if word.front.isUpper then w.capitalize else w)
  let near := (similarWords env [.noun, .adjective, .verb, .operation] · |>.toList)
  let renamed := changeOneWord parts fun word =>
    if known word || words.contains word.toLower then [] else ((near word).filter (!·.contains ' ')).take 2 |>.map some
  -- Words that say nothing, alone or with those around them: "Because of the fact that P, Q".
  let isNamed (word : String) := (similarWords env [.noun, .adjective, .verb, .operation] word).any fun form =>
    (form.splitOn " ").contains word
  let isExtra (part : String) := isWord part && !known part && !commonWords.contains part.toLower && !isNamed part.toLower
  let isUnknown (part : String) := isExtra part && !words.contains part.toLower
  let isPlain (part : String) := !part.isEmpty && part.toList.all Char.isAlpha && !known part
  let shorter := changeOneWord parts fun word => if isExtra word then [none] else []
  let shorterByMore := (List.range parts.length).flatMap fun i => [2, 3, 4].filterMap fun n =>
    let run := (parts.drop i).take n
    if i > 0 && !parts[i - 1]!.endsWith ":" && run.length == n && run.all isPlain && run.any isUnknown then some (parts.take i ++ parts.drop (i + n)) else none
  -- The first of these leaves out the fewest words before the rest of the sentence.
  let shorterByMore := (shorterByMore.filter (keepsNeededWords parts)).find? fun candidate =>
    isRead (" ".intercalate candidate).capitalize
  for candidate in respelled ++ renamed ++ shorter.filter (keepsNeededWords parts) ++ shorterByMore.toList do
    if tries > 80 || found.size ≥ limit then break
    tries := tries + 1
    let s := (" ".intercalate candidate).capitalize
    if isRead s && !found.contains (s ++ ".") then found := found.push (s ++ ".")
  if !found.isEmpty then return (found, none)
  -- "a^2 = 2 * k. Then …": a sentence starts with a word, and not with a formula. As written it can be a claim or something to look at.
  if parts.head?.any fun first => known (first.takeWhile fun c => c.isAlphanum || c == '_' || c == '\'').toString || !first.front.isAlpha then
    if isRead ("Then " ++ sentence) then return (#[s!"Then {sentence}."], none)
  -- Two sentences: "P, so Q" and "P, which means that Q".
  for link in [", so ", ", whence ", ", and so ", ", hence ", ", thus ", ", therefore ", ", which means that ", ", but ", ", and ", " so "] do
    match sentence.splitOn link with
    | first :: more@(_ :: _) =>
      let second := "Therefore, " ++ link.intercalate more
      if isRead first && isRead second then return (#[s!"{first}. {second}."], none)
    | _ => pure ()
  -- Another way to begin: what comes last is often a claim.
  for i in [1:parts.length] do
    let rest := parts.drop i
    if tries > 120 || !keepsNeededWords parts rest then break
    tries := tries + 1
    -- A claim starts after a word, and not in the middle of a formula.
    let before := parts[i - 1]!
    -- "Since a, b, and c are even, …" does not say what comes after some of its objects, and "This is odd, which contradicts that P" does not claim P.
    let word := (before.takeWhile Char.isAlpha).toString
    if before.endsWith "," && i > 1 || known word || (isNamed word.toLower && !commonWords.contains word.toLower) || word.toLower.startsWith "contradict" then break
    if beforeAnObject.contains before.toLower || !(before.toList.all fun c => c.isAlpha || c == ',') then continue
    let claim := " ".intercalate rest
    if let .ok read := Parser.runParserCategory env `distill_prop claim then
      let openings := ["Therefore, ", "Suppose that "].filter fun opening => isRead (opening ++ claim)
      return ((openings.map (· ++ claim ++ ".")).toArray, some read)
  return (#[], none)

/-- Offer to write `suggestion` instead of `ref`. Editors show it as a quick fix, called `title`. -/
def offerReading (ref : Syntax) (suggestion : String) (title : String := suggestion) : CoreM Unit := do
  let some range := ref.getRange? | return
  Elab.pushInfoLeaf <| .ofCustomInfo {
    stx := ref
    value := Dynamic.mk {
      edit := { range := (← getFileMap).utf8RangeToLspRange range, newText := suggestion }
      codeActionTitle := title
      suggestion := suggestion : Meta.Tactic.TryThis.TryThisInfo } }

end Distill.English
