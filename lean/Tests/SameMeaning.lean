import Tests.CodeViewLib

/-!
# The Lean that Distill writes says the same as the document

What Lean understood of both is compared (`Core/Meaning.lean`). Lean prints `(0 : Int) = 0` and `(0 : Nat) = 0`
alike, so neither a printed statement nor a green check says that two theorems are the same.
-/

namespace Distill.Tests.SameMeaning

open Lean Elab Command Meta Distill Distill.Core

private def header := "open Distill Distill.Set Distill.English\nset_option linter.unusedVariables false\n"

/-! ## Statements that need their types -/

private def statements : List String := [
  "Let n be an integer.\n  Then n = n and (0 : Int) = 0.",
  "Let n be a natural number.\n  Then n = n and (0 : Int) = 0.",
  "Let n be a natural number.\n  Then n = n and (1 : Int) - 2 ≠ 0.",
  "Then (0 : Int) = 0.", "Then (0 : Int) = 0 and (0 : Int) = 0.",
  "Let n be a natural number.\n  Then (0 : Int) = 0 and n = n.",
  "Let n be an integer.\n  Then (0 : Nat) = 0 and n = 0.",
  "Let n be a natural number.\n  Suppose that (1 : Int) - 2 = -1.\n  Then n = n.",
  "Let n be a natural number.\n  Suppose that n = 0 or (1 : Int) - 2 = -1.\n  Then n = n.",
  "Let n be an integer.\n  Then for every natural number m, m = m and (0 : Int) = 0.",
  "Let n be an integer.\n  Then there exists an integer m such that m = n and (1 : Nat) - 2 = 0.",
  "Let n be a rational number.\n  Then n = n and (1 : Rat) / 2 ≠ 0 and (1 : Int) / 2 = 0 and 1 / 2 = 0.",
  "Let n be an integer.\n  Then (2 : Int) ^ 2 = 4 and (2 : Nat) ^ 2 = 4 and n = n.",
  "Let α be a type.\n  Let A be a set in α.\n  Then A = A and (∅ : Set Int) = ∅ and (∅ : Set Nat) = ∅.",
  "Let n be a natural number.\n  Then n = n and ([] : List Int) = [].",
  -- What is 0 here is for "positive" to say.
  "Let n be a positive integer.\n  Then n ≠ 0.", "Let n be a positive natural number.\n  Then n ≠ 0.", "There are no positive integers a and b with a^3 = 2b^3.",
  "Let n be a nonzero integer.\n  Suppose that n is nonnegative.\n  Then n is positive and n is not negative.",
  "Let n be a natural number.\n  Then (n : Int) - 1 = n - 1 and n - 1 = n - 1."]

run_cmd do
  let mut wrong := #[]
  let above ← above header
  for statement in statements do
    let proof := s!"distill theorem demo\n  {statement}\nproof\n  Proof omitted."
    if let some problem ← meaningProblem? above proof then wrong := wrong.push problem
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

/-! ## What a meaning tells apart -/

private def meaningOf (source : String) : CommandElabM (Option String) := do
  let cs := { Command.mkState (← getEnv) {} (Elab.async.set {} true) with infoState := { enabled := true } }
  let s ← IO.processCommands (Parser.mkInputContext (header ++ source) "meaning.lean") {} cs
  let doc ← inspectTreesWithMessages s.commandState.infoState.trees.toArray s.commandState.messages
  return doc.declarations.back?.bind (·.meaning?)

run_cmd do
  for (a, b, areSame) in [
      ("theorem t : (0 : Int) = 0 := rfl", "theorem t : (0 : Nat) = 0 := rfl", false),
      ("theorem t (n : Nat) : n = n := rfl", "theorem t (m : Nat) : m = m := rfl", true),
      ("theorem t (n : Nat) : n = n := rfl", "theorem t {n : Nat} : n = n := rfl", false),
      ("inductive t | yes | no", "inductive t | no | yes", false),
      ("structure t where\n  a : Nat\n  b : Nat", "structure t where\n  b : Nat\n  a : Nat", false),
      ("structure t where\n  a : Nat := 1", "structure t where\n  a : Nat := 2", false),
      ("theorem t (n : Nat) (e : Empty) : n = n := rfl", "theorem t (n : Nat) : n = n := rfl", false),
      -- The same words about something else that the file defines.
      ("def p (n : Nat) := n = 0\ntheorem t : p 0 := rfl", "def p (n : Nat) := n = n\ntheorem t : p 0 := rfl", false),
      ("def p (n : Nat) := n = 0\ntheorem t : p 0 := rfl", "def p (k : Nat) := k = 0\ntheorem t : p 0 := by rfl", true),
      ("def p (n : Nat) := n = 0", "def p (n : Nat) := n = 1", false),
      ("structure S where\n  a : Nat", "structure S where\n  a : Int", false),
      ("structure S where\n  a : Nat\ntheorem t (s : S) : s = s := rfl",
        "structure S where\n  a : Int\ntheorem t (s : S) : s = s := rfl", false),
      ("theorem t (α : Type u) (β : Type v) (x : α) : x = x := rfl", "theorem t (α : Type a) (β : Type b) (x : α) : x = x := rfl", true),
      ("theorem t (α : Type u) (β : Type v) (x : α) : x = x := rfl", "theorem t (α : Type u) (β : Type u) (x : α) : x = x := rfl", false),
      ("theorem t (n : Int) : @OfNat.ofNat Int 0 (@instOfNat (OfNat.ofNat 0)) ≤ n := sorry", "theorem t (n : Int) : 0 ≤ n := sorry", true),
      ("theorem t (n : Int) : @OfNat.ofNat Int 0 (@instOfNat (OfNat.ofNat 0)) ≤ n := sorry", "theorem t (n : Int) : 1 ≤ n := sorry", false),
      ("theorem t (n : Int) : @OfNat.ofNat Int 0 (@instOfNat (OfNat.ofNat 0)) ≤ n := sorry", "theorem t (n : Int) : @OfNat.ofNat Int 0 ⟨1⟩ ≤ n := sorry", false),
      ("theorem t (n : Nat) : 0 ≤ n := sorry", "theorem t (n : Nat) : @OfNat.ofNat Nat 0 ⟨1⟩ ≤ n := sorry", false),
      ("theorem t (n : Nat) : 0 ≤ n := sorry", "theorem t (n : Int) : 0 ≤ n := sorry", false),
      ("example : 1 = 1 := rfl", "example : 1 = 2 := sorry", false)] do
    let (some x, some y) := (← meaningOf a, ← meaningOf b) | throwError "nothing is known of\n{a}\nor of\n{b}"
    unless (x == y) == areSame do throwError "{a}\nand\n{b}\n{if areSame then "are told apart" else "are taken for the same"}"

end Distill.Tests.SameMeaning
