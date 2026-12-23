import DistillMathlib

/-! # Proofs that leave goals, and proof terms that are put together from others -/

open Distill.English Filter Topology

-- `suffices` whose reason is a proof of its own.
/-- info: distill theorem subsingleton of le
  Let α be a partially ordered set.
  Suppose that for every a : α and every b : α, ¬b < a.
  Suppose that for every a : α and every b : α, b ≤ a or b < a.
  Then for every a : α and every b : α, a = b.
proof
  We show that if for every a : α and every b : α, b ≤ a, then for every a : α and every b : α, a = b.
    Suppose that for every y : α and every z : α, z ≤ y.
    Let a and b be elements of α.
    We show that a = b.
      Because z ≤ y for every y : α and every z : α, we have that a ≤ b.
      Because z ≤ y for every y : α and every z : α, we have that b ≤ a.
      Since a ≤ b and b ≤ a, a = b by antisymmetry.
  It suffices to show that for every a : α and every b : α, b ≤ a.
  Let a and b be elements of α.
  We show that b ≤ a.
    Because for every y : α and every z : α, z ≤ y or z < y, we have that b ≤ a or b < a.
    Because ¬z < y for every y : α and every z : α, we have that ¬b < a.
    Since ¬b < a, and b ≤ a or b < a, b ≤ a. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem subsingleton_of_le {α : Type*} [PartialOrder α] (h : ∀ a b : α, ¬ b < a) (k : ∀ a b : α, b ≤ a ∨ b < a) :
    ∀ a b : α, a = b := by
  suffices this : ∀ a b : α, b ≤ a from fun a b => le_antisymm (this b a) (this a b)
  intro a b
  exact (k a b).resolve_right (h a b)

-- `convert` says what is known, and what is left.
/-- info: distill theorem open of eq
  Let A and B be sets of real numbers.
  Suppose that for every x, x ∈ A if and only if x ∈ B.
  Suppose that B is open.
  Then A ∩ Set.univ is open.
proof
  Because B is open, we have that B ∩ Set.univ is open by IsOpen.inter.
  It suffices to show that A ∩ Set.univ = B ∩ Set.univ.
  By extensionality, it suffices to show that for every x, x ∈ A ∩ Set.univ if and only if x ∈ B ∩ Set.univ.
  Let x be a real number.
  Since for every y, y ∈ A if and only if y ∈ B, x ∈ A ∩ Set.univ if and only if x ∈ B ∩ Set.univ by simplification. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem open_of_eq {A B : Set ℝ} (h : ∀ x, x ∈ A ↔ x ∈ B) (hB : IsOpen B) : IsOpen (A ∩ Set.univ) := by
  convert hB.inter isOpen_univ using 1
  ext x
  simp [h]

-- Several goals below different theorems.
/-- info: distill theorem union eq
  Let A, B, and C be sets of real numbers.
  Suppose that A ⊆ C and B ⊆ C.
  Suppose that for every x ∈ C, x ∈ A.
  Then A ∪ B = C.
proof
  By extensionality and Set.subset_union_of_subset_left, since A ⊆ C and B ⊆ C, it suffices to show that for every x ∈ C, x ∈ A.
  Let x ∈ C.
  Since x ∈ C, and for every y ∈ C, y ∈ A, x ∈ A. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem union_eq {A B C : Set ℝ} (h : A ⊆ C) (k : B ⊆ C) (l : ∀ x ∈ C, x ∈ A) : A ∪ B = C := by
  refine Set.Subset.antisymm (Set.union_subset h k) (Set.subset_union_of_subset_left (fun x hx => ?_) B)
  exact l x hx

-- A pattern after `fun`.
/-- info: distill theorem exists pos
  Let p be a predicate on ℝ.
  Suppose that there exists a real number x such that 0 < x and p x.
  Then there exists a real number x such that p x and x ≠ 0.
proof
  Let x be such that 0 < x and p x.
  Since 0 < x, x ≠ 0. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem exists_pos {p : ℝ → Prop} (h : ∃ x, 0 < x ∧ p x) : ∃ x, p x ∧ x ≠ 0 := by
  refine h.elim fun x ⟨hx, px⟩ => ⟨x, px, ?_⟩
  exact ne_of_gt hx

-- A contradiction and a rewritten goal in a term.
/-- info: distill theorem le of forall
  Let a and b be real numbers.
  Suppose that for every c, if b < c then c ≠ a.
  Then a ≤ b.
proof
  Suppose, for contradiction, that ¬a ≤ b.
  Because ¬a ≤ b, we have that b < a.
  This contradicts the fact that for every c, if b < c then c ≠ a. -/
#guard_msgs (info, drop warning) in
explain in
theorem le_of_forall {a b : ℝ} (h : ∀ c, b < c → c ≠ a) : a ≤ b :=
  Classical.byContradiction fun k => h a (lt_of_not_ge k) rfl

-- `h ▸ …` in a term, with a proof of its own below it.
/-- info: distill theorem rewrite term
  Let A and B be sets of real numbers.
  Suppose that for every x, x ∈ A if and only if x ∈ B.
  Suppose that there exists x ∈ B such that 0 < x.
  Then A = B and there exists x ∈ A such that 0 < x.
proof
  Because for every x, x ∈ A if and only if x ∈ B, we have that A = B by Set.ext.
  We show that A = B and there exists x ∈ A such that 0 < x.
    We show that there exists x ∈ A such that 0 < x.
      Since A = B, it suffices to show that there exists x ∈ B such that 0 < x.
      Let x be such that x ∈ B and 0 < x.
      Take x = x.
      Therefore, x ∈ B and 0 < x.
    Therefore, A = B and there exists x ∈ A such that 0 < x. -/
#guard_msgs (info, drop warning) in
explain in
theorem rewrite_term {A B : Set ℝ} (h : ∀ x, x ∈ A ↔ x ∈ B) (hB : ∃ x ∈ B, 0 < x) : A = B ∧ ∃ x ∈ A, 0 < x :=
  have e : A = B := Set.ext h
  ⟨e, e ▸ hB.elim fun x ⟨hx, k⟩ => ⟨x, hx, k⟩⟩
