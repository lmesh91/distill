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

-- What of a sentence is a formula. The page puts formulas next to each other together.
run_cmd
  for (said, wanted) in [
      -- The `y` was lost here, since Lean has `x ∈ A`.
      ("Let A be a set and let x, y ∈ A. Then x ∈ A.", ["A", "x", "y ∈ A", "x ∈ A"]),
      -- A sentence is no formula, although Lean has made one of it.
      ("Let A and B be sets. Then the union of A and B is A ∪ B.", ["A", "B", "A", "B", "A ∪ B"]),
      ("Let n be an integer. Then the square of (n + 1) is (n + 1)^2.", ["n", "(n + 1)", "(n + 1)^2"]),
      ("Let n be an integer. Then n ∈ {m ∈ ℤ | m is even and m > 0}.", ["n", "n ∈ {m ∈ ℤ | m is even and m > 0}"]),
      ("Let a, b and n be integers. If a ≡ b (mod n), then b ≡ a (mod n).", ["a", "b", "n", "a ≡ b (mod n)", "b ≡ a (mod n)"]),
      -- `2xy` and `max(m, n)` belong to the grammar of sentences, and have no words of it.
      ("Let x and y be integers. Then x^2 + y^2 ≥ 2xy.", ["x", "y", "x^2 + y^2 ≥ 2xy"]),
      ("Let a and b be integers. Then (a + b)^2 = a^2 + 2ab + b^2.", ["a", "b", "(a + b)^2 = a^2 + 2ab + b^2"]),
      ("Let m and n be integers. Then max(m, n) ≥ m.", ["m", "n", "max(m, n) ≥ m"]),
      ("Let n be an integer. If (n is even) and (n > 1), then n = n.", ["n", "n", "(n > 1)", "n = n"]),
      ("Let f : A → B be a function. Then f(x) = f(y) for all x, y ∈ A.", ["f", "A → B", "f(x) = f(y)", "x", "y", "A"])] do
    let found ← inspect s!"open Distill Distill.Set Distill.English\ndistill theorem t\n  {said}\nproof\n  Proof omitted."
    let is := found.mathSpans.toList.map (·.raw)
    unless is == wanted do logError m!"{said}\nhas the formulas {is}\nand not {wanted}"

end Distill.Tests.FormulasOnPaper
