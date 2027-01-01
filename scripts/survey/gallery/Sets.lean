import Distill
open Distill Distill.Set Distill.English

/-! Sets: containment, unions and intersections, images. -/

namespace Gallery

@[distill_phrase "{1} and {2} are disjoint"]
def Disjoint (A B : Set α) : Prop := A ∩ B = ∅

@[distill_operation "complement of {A}"]
def compl (A : Set α) : Set α := { x | x ∉ A }

@[distill_operation "image of {A} under {f}"]
def image (f : α → β) (A : Set α) : Set β := { y | ∃ x, x ∈ A ∧ f x = y }

def UpperBound (S : Set Nat) (m : Nat) : Prop := ∀ x, x ∈ S → x ≤ m

@[distill_adjective "bounded"]
def Bounded (S : Set Nat) : Prop := ∃ m, UpperBound S m

theorem subset_trans' {A B C : Set α} (h : A ⊆ B) (k : B ⊆ C) : A ⊆ C := by
  intro x hx
  exact k x (h x hx)

theorem inter_union (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  apply Set.ext
  · intro x hx
    obtain ⟨hA, hB | hC⟩ := hx
    · exact Or.inl ⟨hA, hB⟩
    · exact Or.inr ⟨hA, hC⟩
  · intro x hx
    rcases hx with ⟨hA, hB⟩ | ⟨hA, hC⟩
    · exact ⟨hA, Or.inl hB⟩
    · exact ⟨hA, Or.inr hC⟩

theorem inter_comm' (A B : Set α) : A ∩ B = B ∩ A := by
  ext x hx
  · exact ⟨hx.2, hx.1⟩
  · exact ⟨hx.2, hx.1⟩

theorem disjoint_left {A B : Set α} (h : Disjoint A B) (x : α) (hx : x ∈ A) : ¬ x ∈ B := by
  intro hB
  have hAB : x ∈ A ∩ B := ⟨hx, hB⟩
  rw [h] at hAB
  exact hAB

theorem union_subset {A B C : Set α} : A ∪ B ⊆ C ↔ A ⊆ C ∧ B ⊆ C := by
  constructor
  · intro h
    constructor
    · intro x hx
      exact h x (Or.inl hx)
    · intro x hx
      exact h x (Or.inr hx)
  · rintro ⟨hA, hB⟩ x (hx | hx)
    · exact hA x hx
    · exact hB x hx

theorem compl_subset {A B : Set α} (h : A ⊆ B) : compl B ⊆ compl A := by
  intro x hx hA
  exact hx (h x hA)

theorem image_mono (f : α → β) {A B : Set α} (h : A ⊆ B) : image f A ⊆ image f B := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h x hx, rfl⟩

theorem bounded_union {S T : Set Nat} (hS : Bounded S) (hT : Bounded T) : Bounded (S ∪ T) := by
  obtain ⟨m, hm⟩ := hS
  obtain ⟨n, hn⟩ := hT
  refine ⟨m + n, ?_⟩
  intro x hx
  cases hx with
  | inl h =>
    have := hm x h
    omega
  | inr h =>
    have := hn x h
    omega

theorem empty_subset' (A : Set α) : ∅ ⊆ A := by
  intro x hx
  exact False.elim hx

theorem family (A : Nat → Set α) (h : ∀ n, A n ⊆ A (n + 1)) (x : α) (hx : x ∈ A 0) : ∀ n, x ∈ A n := by
  intro n
  induction n with
  | zero => exact hx
  | succ k ih => exact h k x ih

distill theorem smaller sets
  Let A, B, and C be sets.
  Suppose that A ⊆ B.
  Then A ∩ C ⊆ B ∩ C.
proof
  Let x ∈ A ∩ C.
  Then x ∈ A and x ∈ C by the definition of intersection.
  Since A ⊆ B and x ∈ A, x ∈ B.
  Therefore, x ∈ B ∩ C by the definition of intersection.

end Gallery
