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
  "a", "an", "all", "and", "are", "as", "because", "by", "definition", "every", "exists", "exist", "for", "from", "hence",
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
  let words := commonWords ++ (wordingWordsExt.getState env).toList
  let parts := (sentence.split Char.isWhitespace).toStringList.filter (!·.isEmpty)
  let mut found : Array String := #[]
  let mut tries := 0
  -- A word that is almost one of ours.
  let respelled := changeOneWord parts fun word =>
    if known word || words.contains word.toLower then [] else
      let near := (words.filterMap fun w => if w.length < 3 then none else
        (Lean.EditDistance.levenshtein word.toLower w (if word.length > 4 then 2 else 1)).map (·, w)).mergeSort (·.1 ≤ ·.1)
      (near.take 2).map fun (_, w) => some (if word.front.isUpper then w.capitalize else w)
  let near := (similarWords env [.noun, .adjective, .verb, .operation] · |>.toList)
  let renamed := changeOneWord parts fun word =>
    if known word || words.contains word.toLower then [] else ((near word).filter (!·.contains ' ')).take 2 |>.map some
  -- Words that say nothing.
  let shorter := changeOneWord parts fun word => if known word then [] else [none]
  for candidate in respelled ++ renamed ++ shorter.filter (keepsNeededWords parts) do
    if tries > 80 || found.size ≥ limit then break
    tries := tries + 1
    let s := " ".intercalate candidate
    if isRead s && !found.contains (s ++ ".") then found := found.push (s ++ ".")
  if !found.isEmpty then return (found, none)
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
    if beforeAnObject.contains parts[i - 1]!.toLower then continue
    let claim := " ".intercalate rest
    if let .ok read := Parser.runParserCategory env `distill_prop claim then
      let openings := ["Therefore, ", "Suppose that "].filter fun opening => isRead (opening ++ claim)
      return ((openings.map (· ++ claim ++ ".")).toArray, some read)
  return (#[], none)

/-- Offer to write `suggestion` instead of `ref`. Editors show it as a quick fix. -/
def offerReading (ref : Syntax) (suggestion : String) : CoreM Unit := do
  let some range := ref.getRange? | return
  Elab.pushInfoLeaf <| .ofCustomInfo {
    stx := ref
    value := Dynamic.mk {
      edit := { range := (← getFileMap).utf8RangeToLspRange range, newText := suggestion }
      codeActionTitle := suggestion
      suggestion := suggestion : Meta.Tactic.TryThis.TryThisInfo } }

end Distill.English
