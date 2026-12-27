import Distill.Course

/-!
Every sign of a sentence that Distill understands is in a formula, whoever has declared it, and is typeset. And what is typeset has only what the
author can know. Once, `A ⊊ B` was no formula since its notation is one of Distill's own, and `2^n` was typeset as `(2^n)_{SomeNumber}`, since a trial
reading had left a note.
-/

namespace Distill.Tests.FormulasOnPaper

open Lean Elab Command Distill Distill.Core

/-- Several links of a chain are formulas of their own here, and so are `x` and `y ∈ A` in "x, y ∈ A". The page puts them together. -/
private def documents : List String := ["
def Bar (A B : Set α) : Set α := A ∪ B
infixl:60 \" ⊛ \" => Bar
distill theorem signs of many kinds
  Let A and B be sets. If A ⊊ B, then (A ∪ B)ᶜ ⊆ Aᶜ.
proof
  Suppose that A ⊊ B. Then A ⊆ B and A ≠ B. Let x ∈ (A ∪ B)ᶜ. Then x ∉ A ∪ B. So x ∉ A. Hence x ∈ Aᶜ.
distill theorem a sign of the author
  Let A and B be sets. Then A ⊆ A ⊛ B.
proof
  Proof omitted.
distill theorem words
  Let A and B be sets and let X be Aᶜ. Then X ∩ A = ∅.
proof
  Proof omitted.", "
distill theorem powers
  For every natural number n, n < 2^n.
proof
  Proof omitted.
distill theorem sums
  For every natural number n, 0 + 1 + n = n + 1.
proof
  Proof omitted.
distill theorem numbers
  Let n be an integer. If n^2 - 1 > 3 * 2, then n * n > 1.
proof
  Proof omitted.
distill theorem images
  Let f : A → B and g : B → C be functions and let Z be a subset of C. Then (g ∘ f)⁻¹(Z) = f⁻¹(g⁻¹(Z)).
proof
  Proof omitted."]

private def inspect (source : String) : CommandElabM DocumentInspection := do
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext source "paper.lean") {} cs
  if let some error := s.commandState.messages.toList.find? (·.severity == .error) then throwError "{error.data} in\n{source}"
  inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages

run_cmd
  for document in documents do
    let source := s!"open Distill Distill.Set Distill.English{document}"
    let found ← inspect source
    for m in found.mathSpans do
      for word in ["SomeNumber", "Distill", "sorry", "?"] do
        if (m.latex.splitOn word).length > 1 then logError m!"'{m.raw}' is typeset with '{word}': {m.latex}"
    let lines := (source.splitOn "\n").toArray
    for line in lines, n in [0:lines.size] do
      if line.startsWith "distill" || !line.startsWith " " then continue
      let mut column : Nat := 0
      for c in line.toList do
        let isWord := c.isWhitespace || c.isAlphanum || isLetterLike c || ",.:()".contains c
        unless isWord || found.mathSpans.any fun m => m.startLine == n && m.startCol ≤ column && column < m.endCol do
          logError m!"'{c}' is in no formula of\n{line}"
        column := column + c.utf16Size.toNat

end Distill.Tests.FormulasOnPaper
