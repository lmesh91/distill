import Distill.Definitions.Sets

/-!
# Distill Standard Set Laws (`Distill.Library.Sets`)

Named mathematical laws for `Distill.Set` (commutativity, associativity, idempotence,
absorption, distributivity, union/intersection inclusions, and universal properties).

**Level Gating:** This module is intentionally NOT imported by `Distill.lean` or
`Distill.Levels.Demo`, so level submissions (which only `import Distill`) cannot bypass
introductory proofs by citing these laws before unlocking them. General documents and
held-out evaluations may opt in via `import Distill.Library.Sets`.
-/

namespace Distill.Library.Sets

open Distill

@[distill_name reflexivity of subset, distill_law reflexivity]
theorem subset_refl {α : Type u} {A : Set α} : A ⊆ A :=
  fun _ hx => hx

@[distill_name transitivity of subset, distill_law transitivity]
theorem subset_trans {α : Type u} {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C :=
  fun x hx => hBC x (hAB x hx)

@[distill_name left union inclusion, distill_law inclusion into a union, distill_law union inclusion]
theorem subset_union_left {α : Type u} {A B : Set α} : A ⊆ A ∪ B :=
  fun _ hx => Or.inl hx

@[distill_name right union inclusion, distill_law inclusion into a union, distill_law union inclusion]
theorem subset_union_right {α : Type u} {A B : Set α} : B ⊆ A ∪ B :=
  fun _ hx => Or.inr hx

@[distill_name universal property of union, distill_law universal property of union]
theorem union_subset {α : Type u} {A B C : Set α} (hAC : A ⊆ C) (hBC : B ⊆ C) : A ∪ B ⊆ C :=
  fun x hx => Or.elim hx (hAC x) (hBC x)

@[distill_name left intersection inclusion, distill_law intersection is a subset of each factor, distill_law intersection inclusion]
theorem inter_subset_left {α : Type u} {A B : Set α} : A ∩ B ⊆ A :=
  fun _ hx => hx.1

@[distill_name right intersection inclusion, distill_law intersection is a subset of each factor, distill_law intersection inclusion]
theorem inter_subset_right {α : Type u} {A B : Set α} : A ∩ B ⊆ B :=
  fun _ hx => hx.2

@[distill_name universal property of intersection, distill_law universal property of intersection]
theorem subset_inter {α : Type u} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B :=
  fun x hx => ⟨hCA x hx, hCB x hx⟩

@[distill_name commutativity of union, distill_law commutativity, distill_law union commutativity]
theorem union_comm {α : Type u} (A B : Set α) : A ∪ B = B ∪ A :=
  Set.ext
    (fun _ h => Or.elim h Or.inr Or.inl)
    (fun _ h => Or.elim h Or.inr Or.inl)

@[distill_name commutativity of intersection, distill_law commutativity, distill_law intersection commutativity]
theorem inter_comm {α : Type u} (A B : Set α) : A ∩ B = B ∩ A :=
  Set.ext
    (fun _ h => ⟨h.2, h.1⟩)
    (fun _ h => ⟨h.2, h.1⟩)

@[distill_name associativity of union, distill_law associativity, distill_law union associativity]
theorem union_assoc {α : Type u} (A B C : Set α) : (A ∪ B) ∪ C = A ∪ (B ∪ C) :=
  Set.ext
    (fun _ h => Or.elim h (fun h1 => Or.elim h1 Or.inl (fun hb => Or.inr (Or.inl hb))) (fun hc => Or.inr (Or.inr hc)))
    (fun _ h => Or.elim h (fun ha => Or.inl (Or.inl ha)) (fun h1 => Or.elim h1 (fun hb => Or.inl (Or.inr hb)) Or.inr))

@[distill_name associativity of intersection, distill_law associativity, distill_law intersection associativity]
theorem inter_assoc {α : Type u} (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) :=
  Set.ext
    (fun _ h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩)
    (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

@[distill_name idempotence of union, distill_law idempotence, distill_law union idempotence]
theorem union_self {α : Type u} (A : Set α) : A ∪ A = A :=
  Set.ext (fun _ h => Or.elim h id id) (fun _ h => Or.inl h)

@[distill_name idempotence of intersection, distill_law idempotence, distill_law intersection idempotence]
theorem inter_self {α : Type u} (A : Set α) : A ∩ A = A :=
  Set.ext (fun _ h => h.1) (fun _ h => ⟨h, h⟩)

@[distill_name absorption of union over intersection, distill_law absorption, distill_law union absorption]
theorem union_inter_absorb {α : Type u} (A B : Set α) : A ∪ (A ∩ B) = A :=
  Set.ext (fun _ h => Or.elim h id (fun hab => hab.1)) (fun _ h => Or.inl h)

@[distill_name absorption of intersection over union, distill_law absorption, distill_law intersection absorption]
theorem inter_union_absorb {α : Type u} (A B : Set α) : A ∩ (A ∪ B) = A :=
  Set.ext (fun _ h => h.1) (fun _ h => ⟨h, Or.inl h⟩)

@[distill_name distributivity of intersection over union, distill_law distributivity]
theorem inter_union_distrib_left {α : Type u} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) :=
  Set.ext
    (fun _ h => Or.elim h.2 (fun hb => Or.inl ⟨h.1, hb⟩) (fun hc => Or.inr ⟨h.1, hc⟩))
    (fun _ h => Or.elim h (fun hab => ⟨hab.1, Or.inl hab.2⟩) (fun hac => ⟨hac.1, Or.inr hac.2⟩))

@[distill_name distributivity of union over intersection, distill_law distributivity]
theorem union_inter_distrib_left {α : Type u} (A B C : Set α) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) :=
  Set.ext
    (fun _ h => Or.elim h (fun ha => ⟨Or.inl ha, Or.inl ha⟩) (fun hbc => ⟨Or.inr hbc.1, Or.inr hbc.2⟩))
    (fun _ h => Or.elim h.1 Or.inl (fun hb => Or.elim h.2 Or.inl (fun hc => Or.inr ⟨hb, hc⟩)))

@[distill_law distributivity]
theorem inter_union_distrib_right {α : Type u} (A B C : Set α) :
    (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) :=
  Set.ext
    (fun _ h => Or.elim h.1 (fun ha => Or.inl ⟨ha, h.2⟩) (fun hb => Or.inr ⟨hb, h.2⟩))
    (fun _ h => Or.elim h (fun hac => ⟨Or.inl hac.1, hac.2⟩) (fun hbc => ⟨Or.inr hbc.1, hbc.2⟩))

@[distill_law distributivity]
theorem union_inter_distrib_right {α : Type u} (A B C : Set α) :
    (A ∩ B) ∪ C = (A ∪ C) ∩ (B ∪ C) :=
  Set.ext
    (fun _ h => Or.elim h (fun hab => ⟨Or.inl hab.1, Or.inl hab.2⟩) (fun hc => ⟨Or.inr hc, Or.inr hc⟩))
    (fun _ h => Or.elim h.1 (fun ha => Or.elim h.2 (fun hb => Or.inl ⟨ha, hb⟩) Or.inr) Or.inr)

@[distill_name empty set is a subset of every set]
theorem empty_subset {α : Type u} (A : Set α) : ∅ ⊆ A :=
  fun _ h => False.elim h

end Distill.Library.Sets
