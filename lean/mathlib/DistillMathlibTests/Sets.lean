import DistillMathlib

open Distill.English

/-! ## Written in English -/

distill theorem intersection is a subset
  Let A and B be sets.
  Then A ∩ B ⊆ A.
proof
  Let x ∈ A ∩ B.
  Since x ∈ A ∩ B, x ∈ A by the definition of intersection.

distill theorem intersection commutes
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  We show both inclusions.
  Let x ∈ A ∩ B.
  Since x ∈ A ∩ B, x ∈ B ∩ A by the definition of intersection.
  Let x ∈ B ∩ A.
  Since x ∈ B ∩ A, x ∈ A ∩ B by the definition of intersection.

/-! ## Read from Lean -/

explain in
theorem inter_subset {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.1

explain in
theorem subset_of_both {α : Type*} {A B C : Set α} (h : A ⊆ B) (k : A ⊆ C) : A ⊆ B ∩ C :=
  fun _ hx => ⟨h hx, k hx⟩

explain in
theorem union_subset_of_both {α : Type*} {A B C : Set α} (h : A ⊆ C) (k : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  rcases hx with hx | hx
  · exact h hx
  · exact k hx

explain in
theorem compl_reverses_subset {α : Type*} {A B : Set α} (h : A ⊆ B) : Bᶜ ⊆ Aᶜ := by
  intro x hx hA
  exact hx (h hA)

explain (partial) in
theorem union_subset_comm {α : Type*} (A B : Set α) : A ∪ B ⊆ B ∪ A := by
  rw [Set.union_comm]

explain in
theorem comp_inj {α β γ : Type*} {g : β → γ} {f : α → β} (hg : Function.Injective g)
    (hf : Function.Injective f) : Function.Injective (g ∘ f) := by
  intro x y h
  exact hf (hg h)

explain (partial) in
theorem comp_surj {α β γ : Type*} {g : β → γ} {f : α → β} (hg : Function.Surjective g)
    (hf : Function.Surjective f) : Function.Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, by simp [hx, hy]⟩

explain (partial) in
theorem image_preserves_subset {α β : Type*} {f : α → β} {A B : Set α} (h : A ⊆ B) : f '' A ⊆ f '' B := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩
