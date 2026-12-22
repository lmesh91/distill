import Distill.Core.Document

/-!
# Reading what Distill wrote

What the survey needs to know about a step or a header, from its text as the reader sees it.
-/

open Lean Distill.Core

namespace Survey

/-- A piece of a sentence: prose, or a formula. -/
abbrev Piece := String × Bool

partial def pieces (text : RichText) : Array Piece :=
  text.flatMap fun
    | .text s => #[(s, false)]
    | .math s | .code s => #[(s, true)]
    | .atom _ children => pieces children

def plain (text : RichText) : String :=
  String.join ((pieces text).toList.map (·.1))

/-- Words and symbols that belong to Lean and not to mathematics. -/
def leanTokens : List String :=
  ["fun", "=>", "↦", ":=", "match", "with", "by", "do", "let", "have", "if", "then", "else", "where",
   "forall", "@", "▸", "|>.", "<|", "|>", "_", "Decidable", "decide", "HEq", "Quot.mk", "motive"]

/-- Whether a formula has Lean syntax in it that a mathematician would not read. -/
def hasLeanSyntax (formula : String) : Bool :=
  let words := formula.split (fun (c : Char) => c.isWhitespace || "()[]{}⟨⟩,;".contains c) |>.toStringList
  words.any fun w => leanTokens.contains w || w.startsWith "@" || w.contains '✝' || w.startsWith "?"

/-- Whether everything in the text is prose or mathematics, with no Lean syntax in it. -/
def isMathematics (text : RichText) : Bool :=
  !(pieces text).any fun (s, isFormula) => isFormula && hasLeanSyntax s

partial def allSteps (steps : Array InteractiveStep) : Array InteractiveStep :=
  steps.flatMap fun s => #[s] ++ allSteps s.children

/-- Whether a step is shown as Lean, because Distill cannot explain it. -/
def isUnexplained (s : InteractiveStep) : Bool :=
  s.kind == .opaque || s.kind == .explanationUnavailable

/-- What an unexplained step was: the tactic, or the head of the proof term. -/
def kindOfStep (s : InteractiveStep) : String :=
  let source := ((s.leanSource? <|> s.tactic?).getD "").trimAscii.toString
  let isTactic := ((plain s.text).splitOn "(by term)").length == 1
  let head := (source.dropWhile (fun c => c == '(' || c == '@')).takeWhile fun c =>
    c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?'
  let head := head.toString
  if isTactic then if head.isEmpty then "tactic " ++ (source.take 1).toString else head
  else if source.startsWith "fun" || source.startsWith "@fun" then "term: fun"
  else if source.startsWith "match" then "term: match"
  else if source.startsWith "⟨" then "term: ⟨…⟩"
  else "term"

/-- One line, and not too long. -/
def shorten (s : String) (length : Nat := 110) : String :=
  let s := " ".intercalate ((s.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
  if s.length ≤ length then s else (s.take length).toString ++ "…"

end Survey
