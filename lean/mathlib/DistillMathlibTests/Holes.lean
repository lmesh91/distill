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

-- `congr` leaves the parts that differ.
/-- info: distill theorem congr parts
  Let a, b, c, and d be real numbers.
  Suppose that d = c and b + 0 = a.
  Then (a - 1) * c + 3 = (b - 1) * d + 3.
proof
  It suffices to show that (a - 1) * c = (b - 1) * d.
  We prove both parts.
  First, we show that a - 1 = b - 1.
    We have a - 1 = b + 0 - 1 (since b + 0 = a) = b - 1.
  Next, we show that c = d.
    Since d = c, c = d. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem congr_parts {a b c d : ℝ} (h : d = c) (k : b + 0 = a) : (a - 1) * c + 3 = (b - 1) * d + 3 := by
  congr 2
  · rw [← k, add_zero]
  · exact h.symm

-- `swap` says nothing, and `rintro rfl` says which assumption it uses.
/-- info: distill theorem swap rfl
  Let n be a natural number.
  Then (n = 3 → n < 5) ∧ (n = 4 → 2 < n).
proof
  We prove both parts.
  First, we show that if n = 4 then 2 < n.
    Suppose that n = 4.
    Since n = 4, it suffices to show that 2 < 4.
    By numerical computation, 2 < 4.
  Next, we show that if n = 3 then n < 5.
    Suppose that n = 3.
    Since n = 3, it suffices to show that 3 < 5.
    By numerical computation, 3 < 5. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem swap_rfl {n : ℕ} : (n = 3 → n < 5) ∧ (n = 4 → 2 < n) := by
  constructor
  swap
  · rintro rfl
    norm_num
  · rintro rfl
    norm_num

-- `fin_cases` goes through the values of a finite type, one by one or all at once.
/-- info: distill theorem fin two
  Let p be a predicate on Fin 2.
  Suppose that p 0 and p 1.
  Then for every i, p i.
proof
  Let i be an element of Fin 2.
  We consider two cases.
  In the case where i = 0:
    Therefore, p 0.
  In the case where i = 1:
    Therefore, p 1. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem fin_two {p : Fin 2 → Prop} (h₀ : p 0) (h₁ : p 1) : ∀ i, p i := by
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-- info: distill theorem fin pairs
  Let p be a relation on Fin 2.
  Suppose that for every i and j, p j i.
  Then for every i and j, p i j.
proof
  Let i and j be elements of Fin 2.
  Since p z y for every y and z, p i j by checking every case. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem fin_pairs {p : Fin 2 → Fin 2 → Prop} (h : ∀ i j, p j i) : ∀ i j, p i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h]

-- Different steps before each goal.
/-- info: distill theorem swap quantifiers
  Let A and B be relations on ℝ.
  Then ((∀ v, A v v) ∧ ∀ w x, B w x) ↔ (∀ v, A v v) ∧ ∀ x w, B w x.
proof
  We show both directions.
  First, we show that if (∀ v, A v v) ∧ ∀ w x, B w x, then (∀ v, A v v) ∧ ∀ x w, B w x.
    Suppose that (∀ v, A v v) ∧ ∀ w x, B w x.
    It suffices to show that for every x and w, B w x.
    Let x and w be real numbers.
    In particular, B w x.
  Next, we show that if (∀ v, A v v) ∧ ∀ x w, B w x, then (∀ v, A v v) ∧ ∀ w x, B w x.
    Suppose that (∀ v, A v v) ∧ ∀ x w, B w x.
    It suffices to show that for every w and x, B w x.
    Let w and x be real numbers.
    In particular, B w x. -/
#guard_msgs (info, drop warning) in
explain in
theorem swap_quantifiers {A B : ℝ → ℝ → Prop} :
    (∀ v, A v v) ∧ (∀ w x, B w x) ↔ (∀ v, A v v) ∧ (∀ x w, B w x) := by
  refine ⟨fun h => ⟨h.1, fun x w => ?_⟩, fun h => ⟨h.1, fun w x => ?_⟩⟩
  · exact h.2 w x
  · exact h.2 x w

-- Goals without a block of their own.
/-- info: distill theorem eq of forall
  Let s and t be sets of real numbers.
  Suppose that for every x, x ∈ s if and only if x ∈ t.
  Then s = t.
proof
  We prove both parts.
  Let x be a real number.
  Suppose that x ∈ s.
  We show that x ∈ t.
    Because for every y, y ∈ s if and only if y ∈ t, we have that x ∈ s if and only if x ∈ t.
    Since x ∈ s, and x ∈ s if and only if x ∈ t, x ∈ t.
  Let y be a real number.
  Suppose that y ∈ t.
  We show that y ∈ s.
    Because for every x, x ∈ s if and only if x ∈ t, we have that y ∈ s if and only if y ∈ t.
    Since y ∈ t, and y ∈ s if and only if y ∈ t, y ∈ s. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem eq_of_forall {s t : Set ℝ} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun y hy => ?_
  exact (h x).1 hx
  exact (h y).2 hy

-- A structure with two fields, as a term.
/-- info: distill theorem equivalence same
  Let f be a function from ℝ to ℝ.
  Then fun a b => f a = f b is an equivalence relation.
proof
  We show that fun a b => f a = f b is an equivalence relation.
    We have that for every x, f x = f x.
    We have that for every x and x2, if f x = f x2 then f x2 = f x.
    We have that for every x, x2, and x3, if f x = f x2, then if f x2 = f x3 then f x = f x3.
    Since for every x, f x = f x, and for every x and x2, if f x = f x2 then f x2 = f x, and for every x, x2, and x3, if f x = f x2, then if f x2 = f x3 then f x = f x3, fun a b => f a = f b is an equivalence relation. -/
#guard_msgs (info, drop warning) in
explain in
theorem equivalence_same (f : ℝ → ℝ) : Equivalence fun a b => f a = f b :=
  { refl := fun _ => rfl, symm := fun h => h.symm, trans := fun h k => h.trans k }

-- The new assumption of `contrapose! h` does not follow from the old one.
/-- info: distill theorem contraposed
  Let n be a natural number.
  Let f be a function from ℕ to ℕ.
  Suppose that for every y, f y < f (y + 1).
  Then ¬f (n + 1) ≤ f n.
proof
  Suppose, for contradiction, that f (n + 1) ≤ f n.
  It suffices to show that there exists a natural number y such that f (y + 1) ≤ f y.
  Take n = n.
  Therefore, f (n + 1) ≤ f n. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem contraposed (n : ℕ) (f : ℕ → ℕ) (h : ∀ n, f n < f (n + 1)) : ¬ f (n + 1) ≤ f n := by
  contrapose! h
  exact ⟨n, h⟩

/-- info: distill theorem contraposed implication
  Let n be a natural number.
  Then if n ^ 2 < 9 then n < 3.
proof
  We prove the contrapositive: if 3 ≤ n then 9 ≤ n ^ 2.
  Suppose that 3 ≤ n.
  Since 3 ≤ n, 9 ≤ n ^ 2 by nonlinear arithmetic. -/
#guard_msgs (info, drop warning) in
explain in
theorem contraposed_implication (n : ℕ) : n ^ 2 < 9 → n < 3 := by
  contrapose!
  intro h
  nlinarith

/-- info: distill theorem pushed
  Let f be a function from ℕ to ℝ.
  Let a be a real number.
  Suppose that there exists a natural number n such that a ≤ f n.
  Then it is not the case that for every n, f n < a.
proof
  Since there exists a natural number n such that a ≤ f n, it is not the case that for every n, f n < a. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem pushed (f : ℕ → ℝ) (a : ℝ) (h : ∃ n, a ≤ f n) : ¬ ∀ n, f n < a := by
  push Not
  exact h

-- `t <;> s` is `t`, and then `s` for each goal.
/-- info: distill theorem combined
  Let p be a proposition.
  Let inst : Decidable p.
  Let f be a function from ℕ to ℕ.
  Suppose that for every n, f n = n.
  Then (if p then f 1 else 0) ≤ 1.
proof
  We consider two cases.
  In the case where p:
    Since f n = n for every n, f 1 ≤ 1 by simplification.
  In the case where p is false:
    By simplification, 0 ≤ 1. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem combined (p : Prop) [Decidable p] (f : ℕ → ℕ) (h : ∀ n, f n = n) :
    (if p then f 1 else 0) ≤ 1 := by
  split_ifs <;> simp_all

/-- info: distill theorem coefficients
  Let V be a vector space over ℝ.
  Let inst : AddCommGroup V.
  Let x and y be elements of V.
  Let a and b be real numbers.
  Suppose that a + b = 1.
  Then a • (x + y) + b • (x + y) = x + y.
proof
  We prove both parts.
  First, we show that a + b = 1.
    Since a + b = 1, a + b = 1 by simplification.
  Next, we show that a + b = 1.
    Since a + b = 1, a + b = 1 by simplification. -/
#guard_msgs (info, drop warning) in
explain (one_way) in
theorem coefficients {V : Type} [AddCommGroup V] [Module ℝ V] (x y : V) (a b : ℝ) (h : a + b = 1) :
    a • (x + y) + b • (x + y) = x + y := by
  match_scalars <;> simp [h]

/-- info: distill theorem multiples
  Let a, b, c, and d be real numbers.
  Suppose that a = b and c = d.
  Then a * d + c = b * c + d.
proof
  Since a = b and c = d, a * d + c = b * c + d by algebra. -/
#guard_msgs (info, drop warning) in
explain in
theorem multiples {a b c d : ℝ} (h : a = b) (h' : c = d) : a * d + c = b * c + d := by
  linear_combination d * h - b * h' + h'

-- A name for an instance that nobody chose is not news.
/-- info: distill theorem unnamed instance
  Let A be a square matrix of size 2 over ℝ.
  Let inst : Invertible A.
  Then if A = 1 then 1 = A.
proof
  Suppose that A = 1.
  Since A = 1, 1 = A. -/
#guard_msgs (info, drop warning) in
explain in
theorem unnamed_instance (A : Matrix (Fin 2) (Fin 2) ℝ) [Invertible A] : A = 1 → 1 = A := by
  letI := Matrix.invertibleTranspose A
  intro h
  rw [h]
