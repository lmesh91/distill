import Distill
open Distill

/-!
# Untitled Document

Write your mathematical exposition, definitions, lemmas, and theorems below.
-/

/-!
Chapter 1: Elementary Set Theory. Section 1: Introduction and Notation. In elementary mathematics, a set is a collection of objects drawn from a fixed universe of discourse $\alpha$. We characterize each set $A$ over $\alpha$ by its membership predicate $x\in A$, with negation $x\notin A$ standing for $\neg(x\in A)$. Given a predicate $P(x)$, set-builder notation forms $\{x\mid P(x)\}.Frommembershipalonewebuildinclusion\$$B$A \subseteq$ ($\forall x,x\in A\to x\in B$), equality $A=B$ by extensionality, union $A\cup B$, and intersection $A\cap B$. Throughout this chapter, $A,B,C,D$ denote sets over $\alpha$.
-/

/-!
Section 2: Definitions and Basic Properties of Inclusion. Using set-builder notation and basic logic, we introduce four useful concepts that will recur throughout the chapter.
-/

def empty_set {α : Type} : Set α :=
  {x | False}

def universal_set {α : Type} : Set α :=
  {x | True}

theorem mid_document_corollary {α : Type} (A B : Set α) : A ∩ B ⊆ A ∪ B := by
  intro x hx
  have h : x ∈ A := hx.left
  exact Or.inl h
distill_citation mid_document_corollary "Mid Document Corollary"

def set_difference {α : Type} (A B : Set α) : Set α :=
  {x | x ∈ A ∧ x ∉ B}

def Disjoint {α : Type} (A B : Set α) : Prop :=
  ∀ x, x ∈ A → x ∈ B → False

theorem empty_set_is_a_subset_of_every_set {α : Type} (A : Set α) : {x | False} ⊆ A := by
  intro x hx
  have h : a contradiction (False) := False.elim hx
  exact False.elim hx
distill_citation empty_set_is_a_subset_of_every_set "Empty Set Is a Subset of Every Set"

theorem every_set_is_a_subset_of_the_universe {α : Type} (A : Set α) : A ⊆ universal_set := by
  intro x hx
  sorry
distill_citation every_set_is_a_subset_of_the_universe "Every Set Is a Subset of the Universe"

theorem set_difference_inclusion {α : Type} (A B : Set α) : {x | x ∈ A ∧ x ∉ B} ⊆ A := by
  intro x hx
  have h : x ∈ A ∧ x ∉ B := hx
  have h1 : x ∈ A := hx.left
  exact h1
distill_citation set_difference_inclusion "Set Difference Inclusion"

theorem symmetry_of_disjointness {α : Type} (A B : Set α) (h1 : Disjoint A B) : Disjoint B A := by

  intro x h11 h2
  exact h1 x h2 h11
distill_citation symmetry_of_disjointness "Symmetry of Disjointness"

/-!
Section 3: Reflexivity and Transitivity of Inclusion. The inclusion relation $\subseteq$ behaves like a partial order on sets. We begin with its two most basic order properties: reflexivity and transitivity.
-/

theorem reflexivity_of_inclusion {α : Type} (A : Set α) : A ⊆ A := by
  intro x
  intro hx
  have h : x ∈ A := hx
  exact hx
distill_citation reflexivity_of_inclusion "Reflexivity of Inclusion"

theorem transitivity_of_inclusion {α : Type} (A B C : Set α) (h1 : A ⊆ B) (h2 : B ⊆ C) : A ⊆ C := by
  intro x hx
  have h : x ∈ B := h1 x hx
  have h3 : x ∈ C := h2 x h
  exact h3
distill_citation transitivity_of_inclusion "Transitivity of Inclusion"

/-!
Section 4: Equality by Mutual Inclusion. Inclusion is also antisymmetric: two sets that are subsets of one another must be equal. This is precisely the content of the Principle of Extensionality.
-/

theorem antisymmetry_of_inclusion {α : Type} (A B : Set α) (h1 : A ⊆ B) (h2 : B ⊆ A) : A=B := by
  exact Set.ext h1 h2
distill_citation antisymmetry_of_inclusion "Antisymmetry of Inclusion"

theorem characterization_of_set_equality {α : Type} (A B : Set α) : A=B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  · sorry
  · sorry
distill_citation characterization_of_set_equality "Characterization of Set Equality"

theorem characterization_of_the_empty_set {α : Type} (A : Set α) : A={x | False} ↔ A ⊆ {x | False} := by
  constructor
  · intro h
    have h1 : A ⊆ {x | False} := fun _ hx => h ▸ hx
    sorry
    exact h1
  · sorry
distill_citation characterization_of_the_empty_set "Characterization of the Empty Set"

/-!
Section 5: Properties of Intersections. The intersection $A\cap B$ is the largest set contained in both $A$ and $B$. We formalize this via the left/right inclusion laws and the universal property of intersection, and deduce idempotence and monotonicity.
-/

theorem inter_incl_left {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  have h : x ∈ A ∧ x ∈ B := hx
  have h1 : x ∈ A := hx.left
  exact h1
distill_citation inter_incl_left "Left Intersection Inclusion"

theorem right_intersection_inclusion {α : Type} (A B : Set α) : A ∩ B ⊆ B := by
  intro x hx
  have h : x ∈ A ∧ x ∈ B := hx
  have h1 : x ∈ B := hx.right
  exact h1
distill_citation right_intersection_inclusion "Right Intersection Inclusion"

theorem universal_property_of_intersection {α : Type} (A B C : Set α) (h1 : C ⊆ A) (h2 : C ⊆ B) : C ⊆ A ∩ B := by
  intro x hx
  have h : x ∈ A := h1 x hx
  have h3 : x ∈ B := h2 x hx
  have h4 : x ∈ A ∩ B := (⟨h, h3⟩)
  exact h4
distill_citation universal_property_of_intersection "Universal Property of Intersection"

theorem idempotence_of_intersection {α : Type} (A : Set α) : A ∩ A=A := by
  sorry
distill_citation idempotence_of_intersection "Idempotence of Intersection"

theorem monotonicity_of_intersection {α : Type} (A B C D : Set α) (h1 : A ⊆ C) (h2 : B ⊆ D) : A ∩ B ⊆ C ∩ D := by

  intro x hx
  have h : x ∈ A ∧ x ∈ B := hx
  have h3 : x ∈ C := h1 x hx.left
  have h4 : x ∈ D := h2 x hx.right
  have h5 : x ∈ C ∩ D := ⟨h3, h4⟩
  exact h5
distill_citation monotonicity_of_intersection "Monotonicity of Intersection"

/-!
Section 6: Properties of Unions. Dually to intersection, the union $A\cup B$ is the smallest set containing both $A$ and $B$. Because membership in a union is a disjunction, proofs involving $A\cup B$ on the left of an inclusion naturally proceed by case analysis.
-/

theorem left_union_inclusion {α : Type} (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  have h : x ∈ A ∨ x ∈ B := Or.inl hx
  exact h
distill_citation left_union_inclusion "Left Union Inclusion"

theorem right_union_inclusion {α : Type} (A B : Set α) : B ⊆ A ∪ B := by
  intro x hx
  have h : x ∈ A ∨ x ∈ B := Or.inr hx
  exact h
distill_citation right_union_inclusion "Right Union Inclusion"

theorem universal_property_of_union {α : Type} (A B C : Set α) (h1 : A ⊆ C) (h2 : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  have h : x ∈ A ∨ x ∈ B := hx
  cases hx with
  | inl h11 => exact h1 x h11
  | inr h21 => exact h2 x h21
distill_citation universal_property_of_union "Universal Property of Union"

theorem idempotence_of_union {α : Type} (A : Set α) : A ∪ A=A := by
  sorry
distill_citation idempotence_of_union "Idempotence of Union"

theorem monotonicity_of_union {α : Type} (A B C D : Set α) (h1 : A ⊆ C) (h2 : B ⊆ D) : A ∪ B ⊆ C ∪ D := by
  intro x hx
  cases hx with
  | inl h11 =>
    have h : x ∈ C := h1 x h11
    exact Or.inl h
  | inr h21 =>
    have h : x ∈ D := h2 x h21
    exact Or.inr h
distill_citation monotonicity_of_union "Monotonicity of Union"

/-!
Section 7: Commutativity and Associativity. Both intersection and union are commutative and associative. We illustrate a mix of lemma-based proofs and direct element-chasing proofs.
-/

theorem commutativity_of_intersection {α : Type} (A B : Set α) : A ∩ B=B ∩ A := by
  sorry
distill_citation commutativity_of_intersection "Commutativity of Intersection"

theorem commutativity_of_union {α : Type} (A B : Set α) : A ∪ B=B ∪ A := by
  sorry
distill_citation commutativity_of_union "Commutativity of Union"

theorem associativity_of_intersection {α : Type} (A B C : Set α) : (A ∩ B) ∩ C=A ∩ (B ∩ C) := by
  ext
  · intro x hx
    have h : x ∈ A ∩ B ∧ x ∈ C := hx
    have h1 : x ∈ A ∧ x ∈ B := hx.left
    have h2 : x ∈ B ∩ C := (⟨hx.left.right, hx.right⟩)
    exact (⟨hx.left.left, h2⟩)
  · intro x hx
    have h : x ∈ A ∩ B := (⟨hx.left, hx.right.left⟩)
    exact ⟨h, hx.right.right⟩
distill_citation associativity_of_intersection "Associativity of Intersection"

theorem associativity_of_union {α : Type} (A B C : Set α) : (A ∪ B) ∪ C=A ∪ (B ∪ C) := by
  ext
  · intro x hx
    have h : x ∈ A ∪ B ∨ x ∈ C := hx
    cases hx with
    | inl h1 => sorry
    | inr h2 =>
      have h1 : x ∈ B ∪ C := Or.inr h2
      exact Or.inr h1
  · sorry
distill_citation associativity_of_union "Associativity of Union"

/-!
Section 8: Absorption Laws. The absorption laws express how union and intersection interact when applied successively with a shared set $A$.
-/

theorem intersection_absorption {α : Type} (A B : Set α) : A ∩ (A ∪ B)=A := by
  sorry
distill_citation intersection_absorption "Intersection Absorption"

theorem union_absorption {α : Type} (A B : Set α) : A ∪ (A ∩ B)=A := by
  sorry
distill_citation union_absorption "Union Absorption"

/-!
Section 9: Distributive Laws. Intersection distributes over union, and remarkably union also distributes over intersection.
-/

theorem intersection_distributes_over_union {α : Type} (A B C : Set α) : A ∩ (B ∪ C)=(A ∩ B) ∪ (A ∩ C) := by
  ext
  · intro x hx
    have h : x ∈ A ∧ x ∈ B ∪ C := hx
    cases hx.right with
    | inl h1 =>
      have h2 : x ∈ A ∩ B := ⟨hx.left, h1⟩
      exact Or.inl h2
    | inr h2 =>
      have h1 : x ∈ A ∩ C := ⟨hx.left, h2⟩
      exact Or.inr h1
  · sorry
distill_citation intersection_distributes_over_union "Intersection Distributes over Union"

theorem union_distributes_over_intersection {α : Type} (A B C : Set α) : A ∪ (B ∩ C)=(A ∪ B) ∩ (A ∪ C) := by
  ext
  · intro x hx
    cases hx with
    | inl h1 =>
      exact ⟨Or.inl h1, Or.inl h1⟩
    | inr h2 =>
      have h : x ∈ B ∧ x ∈ C := h2
      exact ⟨Or.inr h2.left, Or.inr h2.right⟩
  · intro x hx
    have h : x ∈ A ∪ B ∧ x ∈ A ∪ C := hx
    cases hx.left with
    | inl h1 =>
      exact Or.inl h1
    | inr h2 =>
      cases hx.left with
      | inl h1 =>
        exact Or.inl h1
      | inr h21 =>
        cases hx.right with
        | inl h1 => sorry
        | inr h22 =>
          have h1 : x ∈ B ∧ x ∈ C := ⟨h2, h22⟩
          exact Or.inr h1
distill_citation union_distributes_over_intersection "Union Distributes over Intersection"

/-!
Section 10: Characterizations of Inclusion and Applications. We now combine the tools developed in Sections 2 to 9 to prove algebraic characterizations of set inclusion and results connecting disjointness, set difference, and the empty set.
-/

theorem intersection_characterization_of_inclusion {α : Type} (A B : Set α) : A ⊆ B ↔ A ∩ B=A := by
  sorry
distill_citation intersection_characterization_of_inclusion "Intersection Characterization of Inclusion"

theorem union_characterization_of_inclusion {α : Type} (A B : Set α) : A ⊆ B ↔ A ∪ B=B := by
  sorry
distill_citation union_characterization_of_inclusion "Union Characterization of Inclusion"

theorem disjointness_characterized_by_empty_intersection {α : Type} (A B : Set α) : Disjoint A B ↔ A ∩ B={x | False} := by
  sorry
distill_citation disjointness_characterized_by_empty_intersection "Disjointness Characterized by Empty Intersection"

theorem set_difference_disjointness {α : Type} (A B : Set α) : Disjoint {x | x ∈ A ∧ x ∉ B} B := by
  intro x h1 h2
  exact h1.right h2
distill_citation set_difference_disjointness "Set Difference Disjointness"

theorem set_difference_empty_when_subset {α : Type} (A B : Set α) (h1 : A ⊆ B) : {x | x ∈ A ∧ x ∉ B}={x | False} := by

  sorry
distill_citation set_difference_empty_when_subset "Set Difference Empty When Subset"

theorem hereditary_property_of_disjointness {α : Type} (A B A' B' : Set α) (h1 : Disjoint A B) (h2 : A' ⊆ A) (h3 : B' ⊆ B) : Disjoint A' B' := by
  sorry
distill_citation hereditary_property_of_disjointness "Hereditary Property of Disjointness"
