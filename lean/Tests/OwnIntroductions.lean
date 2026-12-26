import Tests.CodeViewLib

/-!
A goal that says "for all sets A": the author can introduce `A`, by its name or by another one, or can take it for granted.
Neither may depend on what Distill would introduce by itself.
-/

namespace Distill.Tests.OwnIntroductions

open Distill Distill.Set Distill.English

theorem a1 : ∀ A X : Set α, A ⊆ X → A ⊆ X ∪ A := by
  Let A and X be sets. Suppose that A ⊆ X.
  Let x ∈ A. Then x ∈ X ∪ A.
theorem a2 {X : Set α} : ∀ A : Set α, A ∩ X ⊆ X := by
  Let A be a set.
  Let x ∈ A ∩ X. Then x ∈ X.
theorem a3 {X : Set α} : ∀ A : Set α, A ∩ X ⊆ X := by
  Let B be a set.
  Let x ∈ B ∩ X. Then x ∈ X.
theorem a4 (X : Set Nat) : ∀ A : Set Nat, A ∩ X ⊆ X := by
  Let A be a set of natural numbers.
  Let x ∈ A ∩ X. Then x ∈ X.
theorem a5 {X : Set α} : ∀ A : Set α, A ∩ X ⊆ X := by
  intro A
  Let x ∈ A ∩ X. Then x ∈ X.
theorem b1 {X Y : Set α} (h : X ⊆ Y) : ∀ A : Set α, A ⊆ X → A ⊆ Y := by
  Let A be a subset of X.
  Let x ∈ A. Then x ∈ X. Then x ∈ Y.
theorem b2 : ∀ X A : Set α, A ⊆ X → A ∩ X ⊆ X := by
  Let A be a subset of X.
  Let x ∈ A ∩ X. Then x ∈ X.
theorem b3 {X : Set α} : ∀ A : Set α, A ⊆ X → A ∩ X ⊆ X := by
  Suppose that A is a subset of X.
  Let x ∈ A ∩ X. Then x ∈ X.
theorem b4 {X : Set α} : ∀ A : Set α, A ⊆ X → A ∩ X ⊆ X := by
  Let A ⊆ X.
  Let x ∈ A ∩ X. Then x ∈ X.
theorem b5 : ∀ A B : Set α, A ⊆ A ∪ B := by
  Let x ∈ A. Then x ∈ A ∪ B.
theorem b6 : ∀ A B : Set α, A \ B ⊆ A := by
  Let B and A be sets.
  Let x ∈ B \ A. Then x ∈ B.
theorem b7 : ∀ A B : Set α, A ⊆ B → B ⊆ A → A = B := by
  Let A and B be sets. Suppose that A ⊆ B and B ⊆ A.
  Then A = B.
distill theorem b8
  For all sets A and B, if A ⊆ B, then A ∩ B = A.
proof
  Let A and B be sets. Suppose that A ⊆ B.
  We show both inclusions.
  Let x ∈ A ∩ B. Then x ∈ A.
  Let x ∈ A. Then x ∈ B. Then x ∈ A ∩ B.

-- Its Lean introduces the same, in Code view, and not what Distill had tried before.
run_cmd Distill.Tests.below "open Distill Distill.Set Distill.English" do
  for (goal, steps) in [
      ("∀ X A : Set α, A ⊆ X → A ∩ X ⊆ X", ["Let A be a subset of a set X.", "Let x ∈ A ∩ X. Then x ∈ X."]),
      ("∀ X A : Set α, A ⊆ X → A ∩ X ⊆ X", ["Let A be a subset of X.", "Let x ∈ A ∩ X. Then x ∈ X."]),
      ("∀ A X : Set α, A ⊆ X → A ⊆ X ∪ A", ["Let A and X be sets. Suppose that A ⊆ X.", "Let x ∈ A. Then x ∈ X ∪ A."]),
      ("∀ X A B : Set α, A ⊆ X → B ⊆ X → A ∩ B ⊆ X", ["Let X be a set. Let A and B be subsets of X.", "Let x ∈ A ∩ B. Then x ∈ A. Then x ∈ X."])] do
    let source := s!"theorem t : {goal} := by\n  {"\n  ".intercalate steps}\n"
    let said ← (← read).messagesOf source
    unless said.isEmpty do throwError "{source}{said}"
    if let some problem ← codeViewProblem? (← read) source then throwError problem

end Distill.Tests.OwnIntroductions
