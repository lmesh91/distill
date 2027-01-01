import Distill

/-!
# Words that can be hovered

The words of a concept lead to its meaning, both in English that the author wrote and in English that
Lean wrote. The meaning is a sentence, and not Lean code.
-/

namespace Distill.Tests.HoverableWords

open Lean Elab Command Distill Distill.Core

private def source : String := "\
open Distill Distill.English
/-- Twice another integer. -/
@[distill_adjective \"even\"] def Even (n : Int) : Prop := ∃ k, n = 2 * k
/-- It has an element. -/
distill adjective \"inhabited\" (A : Set α) := ∃ x, x ∈ A
def double (n : Nat) : Nat := n + n
distill theorem words
  Let f be an injective function from Nat to Int, and let n be an even integer.
  Let B be a set, and let A be a subset of B.
  Suppose that A is inhabited and 2 divides n.
  Then n is even.
proof
  We have that n is even.
theorem from_lean : ∀ m n : Int, Even n → Even n := by
  intro m n
  exact fun h => h"

private def expectEqual [BEq α] [ToString α] (what : String) (found expected : α) : CommandElabM Unit :=
  unless found == expected do throwError "{what}:\n{found}\ninstead of\n{expected}"

run_cmd do
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext source "words.lean") {} cs
  let errors ← (s.commandState.messages.toList.filter (·.severity == .error)).mapM (·.data.toString)
  expectEqual "errors" errors []
  let trees := s.commandState.infoState.trees.toArray
  let inspection ← inspectTreesWithMessages trees s.commandState.messages
  -- In English that the author wrote.
  let words := inspection.wordSpans.map fun w => (w.line, w.raw)
  for expected in [(7, "injective"), (7, "function from"), (7, "even"), (7, "integer"), (8, "set"),
      (8, "subset of"), (9, "inhabited"), (9, "divides"), (10, "even"), (12, "even")] do
    unless words.contains expected do throwError "{expected} is not among {words}"
  let lines := (source.splitOn "\n").toArray
  for w in inspection.wordSpans do
    let there := ((lines[w.line]!.drop w.startCol).take (w.endCol - w.startCol)).toString
    expectEqual "the words at a span" there w.raw
  -- In English that Lean wrote. A step has the words of each line that the editor shows.
  let some intro := inspection.declarations.back?.bind (·.steps[0]?) | throwError "no steps"
  let shown := intro.sourceText?.getD intro.text
  expectEqual "the lines of a step" (some (String.join (shown.toList.map TextPart.plain))) intro.englishSource?
  let linked := shown.filterMap fun | .atom info _ => some info.title | _ => none
  expectEqual "the words of a step" linked #["integers"]
  -- What the words mean, on request.
  let explained (raw : String) : CommandElabM (String × Option String) := do
    let some w := inspection.wordSpans.find? (·.raw == raw) | throwError "no '{raw}'"
    let atom := inspection.symbolAtoms[w.atom]!
    let some leanName := atom.leanName? | throwError "'{raw}' has no name to ask for"
    let e ← resolveAtomInTrees trees { kind := atom.kind, leanName, title := atom.title }
    return (String.join ((e.meaning?.getD #[]).toList.map TextPart.plain), e.doc?.map (·.trimAscii.toString))
  expectEqual "even" (← explained "even")
    ("n is even if there exists an integer k such that n = 2 * k.", some "Twice another integer.")
  expectEqual "inhabited" (← explained "inhabited")
    ("A is inhabited if there exists x such that x ∈ A.", some "It has an element.")
  expectEqual "injective" (← explained "injective").1
    "f is injective if for every a₁ and a₂, if f a₁ = f a₂ then a₁ = a₂."
  expectEqual "subset of" (← explained "subset of").1 "A is a subset of B if A ⊆ B."
  let double ← resolveAtomInTrees trees { kind := .definition, leanName := "double", title := "double" }
  expectEqual "a definition without words" (String.join ((double.meaning?.getD #[]).toList.map TextPart.plain))
    "double n = n + n."

run_cmd logInfo "HOVERABLE WORDS SUITE PASSED"

end Distill.Tests.HoverableWords
