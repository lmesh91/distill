import DistillMathlib

/-! # Sets, functions, relations and logic -/

namespace Gallery

open Set Function

variable {α β γ : Type*}

/-! ## Sets -/

theorem union_distrib (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  constructor
  · rintro (hA | ⟨hB, hC⟩)
    · exact ⟨Or.inl hA, Or.inl hA⟩
    · exact ⟨Or.inr hB, Or.inr hC⟩
  · rintro ⟨hA | hB, hA' | hC⟩
    · exact Or.inl hA
    · exact Or.inl hA
    · exact Or.inl hA'
    · exact Or.inr ⟨hB, hC⟩

theorem de_morgan (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  constructor
  · intro h
    exact ⟨fun hA => h (Or.inl hA), fun hB => h (Or.inr hB)⟩
  · rintro ⟨hA, hB⟩ (h | h)
    · exact hA h
    · exact hB h

theorem subset_iff_inter (A B : Set α) : A ⊆ B ↔ A ∩ B = A := by
  constructor
  · intro h
    apply Subset.antisymm
    · exact inter_subset_left
    · intro x hx
      exact ⟨hx, h hx⟩
  · intro h x hx
    rw [← h] at hx
    exact hx.2

theorem subset_union_of_subset {A B C : Set α} (h : A ⊆ B) : A ⊆ B ∪ C := by
  intro x hx
  left
  exact h hx

theorem union_subset' {A B C : Set α} (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C := by
  rintro x (hx | hx)
  · exact hA hx
  · exact hB hx

theorem diff_as_inter (A B : Set α) : A \ B = A ∩ Bᶜ := by
  ext x
  constructor
  · intro h
    exact ⟨h.1, h.2⟩
  · intro h
    exact ⟨h.1, h.2⟩

theorem diff_diff' (A B C : Set α) : (A \ B) \ C ⊆ A \ C := by
  rintro x ⟨⟨hA, hB⟩, hC⟩
  exact ⟨hA, hC⟩

theorem compl_subset {A B : Set α} (h : A ⊆ B) : Bᶜ ⊆ Aᶜ := by
  intro x hx hA
  exact hx (h hA)

theorem powerset_mono {A B : Set α} (h : A ⊆ B) : 𝒫 A ⊆ 𝒫 B := by
  intro C hC x hx
  exact h (hC hx)

theorem inter_iUnion' (A : Set α) (B : ℕ → Set α) : A ∩ ⋃ n, B n = ⋃ n, A ∩ B n := by
  ext x
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hB
    exact mem_iUnion.mpr ⟨n, hA, hn⟩
  · intro h
    obtain ⟨n, hA, hn⟩ := mem_iUnion.mp h
    exact ⟨hA, mem_iUnion.mpr ⟨n, hn⟩⟩

theorem product_subset {A B : Set α} {C D : Set β} (h : A ⊆ B) (k : C ⊆ D) : A ×ˢ C ⊆ B ×ˢ D := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨h hx, k hy⟩

theorem empty_of_subset_compl {A : Set α} (h : A ⊆ Aᶜ) : A = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  exact h hx hx

/-! ## Functions -/

theorem injective_of_comp {f : α → β} {g : β → γ} (h : Injective (g ∘ f)) : Injective f := by
  intro x y hxy
  apply h
  rw [comp_apply, comp_apply, hxy]

theorem surjective_of_comp {f : α → β} {g : β → γ} (h : Surjective (g ∘ f)) : Surjective g := by
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨f x, hx⟩

theorem linear_injective {a b : ℝ} (ha : a ≠ 0) : Injective fun x => a * x + b := by
  intro x y h
  have h₁ : a * x = a * y := by
    have h₂ : a * x + b = a * y + b := h
    linarith
  exact mul_left_cancel₀ ha h₁

theorem linear_surjective {a b : ℝ} (ha : a ≠ 0) : Surjective fun x => a * x + b := by
  intro y
  use (y - b) / a
  field_simp
  ring

theorem square_not_injective : ¬ Injective fun x : ℝ => x ^ 2 := by
  intro h
  have h₁ : (1 : ℝ) = -1 := by
    apply h
    norm_num
  norm_num at h₁

theorem image_inter_subset' (f : α → β) (A B : Set α) : f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
  rintro y ⟨x, ⟨hA, hB⟩, rfl⟩
  exact ⟨⟨x, hA, rfl⟩, ⟨x, hB, rfl⟩⟩

theorem image_inter_of_injective {f : α → β} (hf : Injective f) (A B : Set α) :
    f '' A ∩ f '' B ⊆ f '' (A ∩ B) := by
  rintro y ⟨⟨a, ha, rfl⟩, ⟨b, hb, h⟩⟩
  have : b = a := hf h
  rw [this] at hb
  exact ⟨a, ⟨ha, hb⟩, rfl⟩

theorem preimage_inter' (f : α → β) (A B : Set β) : f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B := by
  ext x
  constructor
  · intro h
    exact ⟨h.1, h.2⟩
  · intro h
    exact ⟨h.1, h.2⟩

theorem image_preimage_of_surjective {f : α → β} (hf : Surjective f) (B : Set β) : f '' (f ⁻¹' B) = B := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hx
  · intro y hy
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, hy, rfl⟩

theorem inverse_of_bijective {f : α → β} (hf : Bijective f) : ∃ g : β → α, (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y := by
  choose g hg using hf.2
  refine ⟨g, ?_, hg⟩
  intro x
  apply hf.1
  rw [hg]

theorem left_inverse_injective {f : α → β} {g : β → α} (h : ∀ x, g (f x) = x) : Injective f := by
  intro x y hxy
  calc x = g (f x) := (h x).symm
    _ = g (f y) := by rw [hxy]
    _ = y := h y

/-! ## Relations -/

theorem same_image_equivalence (f : α → β) : Equivalence fun x y => f x = f y := by
  constructor
  · intro x
    rfl
  · intro x y h
    exact h.symm
  · intro x y z h k
    exact h.trans k

theorem congruence_equivalence (n : ℤ) : Equivalence fun a b => n ∣ a - b := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp
  · intro a b h
    rw [← neg_sub]
    exact (dvd_neg.mpr h)
  · intro a b c h k
    have := dvd_add h k
    rwa [sub_add_sub_cancel] at this

theorem classes_equal {R : α → α → Prop} (hR : Equivalence R) {a b : α} (h : R a b) :
    {x | R a x} = {x | R b x} := by
  ext x
  constructor
  · intro hx
    exact hR.trans (hR.symm h) hx
  · intro hx
    exact hR.trans h hx

/-! ## Logic -/

theorem contrapositive' (P Q : Prop) (h : ¬ Q → ¬ P) : P → Q := by
  intro hP
  by_contra hQ
  exact h hQ hP

theorem implication_as_or (P Q : Prop) : (P → Q) ↔ ¬ P ∨ Q := by
  constructor
  · intro h
    by_cases hP : P
    · right
      exact h hP
    · left
      exact hP
  · rintro (h | h) hP
    · exact absurd hP h
    · exact h

theorem exists_or' (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ ∃ x, Q x := by
  constructor
  · rintro ⟨x, hP | hQ⟩
    · exact Or.inl ⟨x, hP⟩
    · exact Or.inr ⟨x, hQ⟩
  · rintro (⟨x, hP⟩ | ⟨x, hQ⟩)
    · exact ⟨x, Or.inl hP⟩
    · exact ⟨x, Or.inr hQ⟩

theorem forall_and' (P Q : α → Prop) : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ ∀ x, Q x := by
  constructor
  · intro h
    exact ⟨fun x => (h x).1, fun x => (h x).2⟩
  · intro h x
    exact ⟨h.1 x, h.2 x⟩

/-! ## Finite sets -/

theorem finite_union {A B : Set α} (hA : A.Finite) (hB : B.Finite) : (A ∪ B).Finite := by
  exact hA.union hB

theorem infinite_of_superset {A B : Set α} (h : A ⊆ B) (hA : A.Infinite) : B.Infinite := by
  intro hB
  exact hA (hB.subset h)

theorem card_two_subsets (A B : Finset α) [DecidableEq α] : (A ∪ B).card ≤ A.card + B.card := by
  have h := Finset.card_union_add_card_inter A B
  omega

theorem pigeonhole {n : ℕ} (f : Fin (n + 1) → Fin n) : ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra h
  push_neg at h
  have hf : Injective f := by
    intro i j hij
    by_contra hne
    exact h i j hne hij
  have := Fintype.card_le_of_injective f hf
  simp at this

end Gallery
