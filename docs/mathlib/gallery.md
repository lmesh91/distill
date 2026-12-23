# A gallery of ordinary proofs

Written by `lean/mathlib/gallery.py` from `DistillMathlib/Gallery.lean`; do not edit. The Lean is what a
person wrote, and the English is what Distill makes of it. 27 of 30 are explained in full.

## Numbers

### even_square

```lean
theorem even_square {n : ℤ} (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k ^ 2, by rw [hk]; ring⟩
```

```text
distill theorem even square
  Let n be an integer.
  Suppose that n is even.
  Then n ^ 2 is even.
proof
  Since n is even, we can choose k such that n = k + k.
  We show that n ^ 2 is even.
    This step is proved in Lean (by term); no English explanation is available. Goal before: n ^ 2 = 2 * k ^ 2 + 2 * k ^ 2 (closed).
    Since n ^ 2 = 2 * k ^ 2 + 2 * k ^ 2, n ^ 2 is even by the definition of even.
```

### odd_add_odd

```lean
theorem odd_add_odd {m n : ℤ} (hm : Odd m) (hn : Odd n) : Even (m + n) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  use a + b + 1
  ring
```

```text
distill theorem odd add odd
  Let m and n be integers.
  Suppose that m is odd and n is odd.
  Then m + n is even.
proof
  Since m is odd, we can choose a such that m = 2 * a + 1.
  Since n is odd, we can choose b such that n = 2 * b + 1.
  Take r = a + b + 1.
  By algebra, 2 * a + 1 + (2 * b + 1) = a + b + 1 + (a + b + 1).
```

### dvd_transitive

```lean
theorem dvd_transitive {a b c : ℕ} (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  rcases h with ⟨m, rfl⟩
  rcases k with ⟨n, rfl⟩
  exact ⟨m * n, by ring⟩
```

```text
distill theorem dvd transitive
  Let a, b, and c be natural numbers.
  Suppose that a ∣ b and b ∣ c.
  Then a ∣ c.
proof
  Since a ∣ b, we can choose m such that b = a * m.
  Since a * m ∣ c, we can choose n such that c = a * m * n.
  We show that a ∣ a * m * n.
    We have that a * m * n = a * (m * n) by algebra.
    Since a * m * n = a * (m * n), a ∣ a * m * n by the definition of divisibility.
```

### even_or_odd'

```lean
theorem even_or_odd' (n : ℕ) : (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1 := by
  induction n with
  | zero => left; exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
    · right
      exact ⟨k, by omega⟩
    · left
      exact ⟨k + 1, by omega⟩
```

```text
distill theorem even or odd'
  Let n be a natural number.
  Then (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1.
proof
  We proceed by induction on n.
  Base case:
    It suffices to show that there exists k such that 0 = 2 * k.
    We show that there exists k such that 0 = 2 * k.
      We have that 0 = 0.
      Since 0 = 0, there exists k such that 0 = 2 * k.
  Inductive step:
    Suppose that the claim holds for n.
    Since (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1, we consider two cases.
    Case n = 2 * k holds for some k.
      It suffices to show that there exists y such that n + 1 = 2 * y + 1.
      We show that there exists y such that n + 1 = 2 * y + 1.
        Because n = 2 * k, we have that n + 1 = 2 * k + 1 by arithmetic.
        Since n + 1 = 2 * k + 1, there exists y such that n + 1 = 2 * y + 1.
    Case n = 2 * k + 1 holds for some k.
      It suffices to show that there exists y such that n + 1 = 2 * y.
      We show that there exists y such that n + 1 = 2 * y.
        Because n = 2 * k + 1, we have that n + 1 = 2 * (k + 1) by arithmetic.
        Since n + 1 = 2 * (k + 1), there exists y such that n + 1 = 2 * y.
```

### sum_first

```lean
theorem sum_first (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring
```

```text
distill theorem sum first
  Let n be a natural number.
  Then 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1).
proof
  We proceed by induction on n.
  Base case:
    By simplification, 2 * ∑ i ∈ Finset.range (0 + 1), i = 0 * (0 + 1).
  Inductive step:
    Suppose that the claim holds for n.
    By Finset.sum_range_succ and left distributivity, since 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1), it suffices to show that n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 1 + 1).
    By algebra, n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 1 + 1).
```

### two_pow_gt

```lean
theorem two_pow_gt (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 < 2 ^ k + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by gcongr; exact Nat.one_le_two_pow
      _ = 2 ^ (k + 1) := by ring
```

```text
distill theorem two pow gt
  Let n be a natural number.
  Then n < 2 ^ n.
proof
  We proceed by induction on n.
  Base case:
    By numerical computation, 0 < 2 ^ 0.
  Inductive step:
    Suppose that the claim holds for k.
    We have k + 1 < 2 ^ k + 1 (by arithmetic, since k < 2 ^ k) ≤ 2 ^ k + 2 ^ k (by add_le_add, reflexivity of the order, and Nat.one_le_two_pow) = 2 ^ (k + 1) (by algebra).
```

### even_of_even_square

```lean
theorem even_of_even_square {n : ℕ} (h : Even (n ^ 2)) : Even n := by
  by_contra hn
  rw [Nat.not_even_iff_odd] at hn
  have : Odd (n ^ 2) := hn.pow
  exact absurd h (Nat.not_even_iff_odd.mpr this)
```

```text
distill theorem even of even square
  Let n be a natural number.
  Suppose that n ^ 2 is even.
  Then n is even.
proof
  Suppose, for contradiction, that n is not even.
  Because ¬Even n ↔ Odd n and n is not even, we have that n is odd.
  Because n is odd, we have that n ^ 2 is odd by Odd.pow.
  We show that False.
    Because ¬Even (n ^ 2) ↔ Odd (n ^ 2) and n ^ 2 is odd, we have that n ^ 2 is not even.
    This contradicts the fact that n ^ 2 is even and n ^ 2 is not even.
```

### no_largest

```lean
theorem no_largest : ¬ ∃ N : ℕ, ∀ n, n ≤ N := by
  rintro ⟨N, hN⟩
  have := hN (N + 1)
  omega
```

```text
distill theorem no largest
  ¬∃ N, ∀ (n : ℕ), n ≤ N.
proof
  Suppose, for contradiction, that there exists a natural number N such that for every natural number n, n ≤ N.
  Let N be such that ∀ (n : ℕ), n ≤ N.
  Because for every n, n ≤ N, we have that N + 1 ≤ N.
  This contradicts the fact that N + 1 ≤ N by arithmetic.
```

### square_mod_three

```lean
theorem square_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · left; simp [pow_two, Int.mul_emod, h]
  · right; simp [pow_two, Int.mul_emod, h]
  · right; simp [pow_two, Int.mul_emod, h]
```

```text
distill theorem square mod three
  Let n be an integer.
  Then n ^ 2 % 3 = 0 or n ^ 2 % 3 = 1.
proof
  We have that n % 3 = 0 or n % 3 = 1 or n % 3 = 2 by arithmetic.
  Since n % 3 = 0 or n % 3 = 1 or n % 3 = 2, we consider three cases.
  Case n % 3 = 0 holds.
    It suffices to show that n ^ 2 % 3 = 0.
    Since n % 3 = 0, n ^ 2 % 3 = 0 by simplification.
  Case n % 3 = 1 holds.
    It suffices to show that n ^ 2 % 3 = 1.
    Since n % 3 = 1, n ^ 2 % 3 = 1 by simplification.
  Case n % 3 = 2 holds.
    It suffices to show that n ^ 2 % 3 = 1.
    Since n % 3 = 2, n ^ 2 % 3 = 1 by simplification.
```

## Sets and functions

### inter_distrib

```lean
theorem inter_distrib {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  constructor
  · rintro ⟨hA, hB | hC⟩
    · left; exact ⟨hA, hB⟩
    · right; exact ⟨hA, hC⟩
  · rintro (⟨hA, hB⟩ | ⟨hA, hC⟩)
    · exact ⟨hA, Or.inl hB⟩
    · exact ⟨hA, Or.inr hC⟩
```

```text
distill theorem inter distrib
  Let A, B, and C be sets.
  Then A ∩ (B ∪ C) = A ∩ B ∪ A ∩ C.
proof
  By extensionality, it suffices to show that for every x, x ∈ A ∩ (B ∪ C) if and only if x ∈ A ∩ B ∪ A ∩ C.
  Let x.
  We show both directions.
  First, we show that if x ∈ A ∩ (B ∪ C) then x ∈ A ∩ B ∪ A ∩ C.
    Suppose that x ∈ A ∩ (B ∪ C).
    Since x ∈ A ∩ (B ∪ C), we consider two cases.
    Case x ∈ A and x ∈ B hold.
      It suffices to show that x ∈ A ∩ B.
      Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.
    Case x ∈ A and x ∈ C hold.
      It suffices to show that x ∈ A ∩ C.
      Since x ∈ A and x ∈ C, x ∈ A ∩ C by the definition of intersection.
  Next, we show that if x ∈ A ∩ B ∪ A ∩ C then x ∈ A ∩ (B ∪ C).
    Suppose that x ∈ A ∩ B ∪ A ∩ C.
    Since x ∈ A ∩ B ∪ A ∩ C, we consider two cases.
    Case x ∈ A and x ∈ B hold.
      We show that x ∈ A ∩ (B ∪ C).
        Because x ∈ B, we have that x ∈ B ∪ C by the definition of union.
        Since x ∈ A and x ∈ B ∪ C, x ∈ A ∩ (B ∪ C) by the definition of intersection.
    Case x ∈ A and x ∈ C hold.
      We show that x ∈ A ∩ (B ∪ C).
        Because x ∈ C, we have that x ∈ B ∪ C by the definition of union.
        Since x ∈ A and x ∈ B ∪ C, x ∈ A ∩ (B ∪ C) by the definition of intersection.
```

### comp_injective

```lean
theorem comp_injective {α β γ : Type*} {f : α → β} {g : β → γ} (hg : Injective g) (hf : Injective f) :
    Injective (g ∘ f) := by
  intro x y h
  apply hf
  apply hg
  exact h
```

```text
distill theorem comp injective
  Let f be a function from α to β.
  Let g be a function from β to γ.
  Suppose that g is injective and f is injective.
  Then g ∘ f is injective.
proof
  Let x.
  Let y.
  Suppose that (g ∘ f) x = (g ∘ f) y.
  By the definition of injective, it suffices to show that f x = f y.
  By the definition of injective, it suffices to show that g (f x) = g (f y).
  Therefore, g (f x) = g (f y).
```

### comp_surjective

```lean
theorem comp_surjective {α β γ : Type*} {f : α → β} {g : β → γ} (hg : Surjective g)
    (hf : Surjective f) : Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  use x
  rw [comp_apply, hx, hy]
```

```text
distill theorem comp surjective
  Let f be a function from α to β.
  Let g be a function from β to γ.
  Suppose that g is surjective and f is surjective.
  Then g ∘ f is surjective.
proof
  Let z.
  By the definition of surjective, since g is surjective, we can choose y such that g y = z.
  By the definition of surjective, since f is surjective, we can choose x such that f x = y.
  Take a = x.
  We have (g ∘ f) x = g (f x) (by Function.comp_apply) = g y (since f x = y) = z (by assumption).
```

### image_of_union

```lean
theorem image_of_union {α β : Type*} (f : α → β) (A B : Set α) : f '' (A ∪ B) = f '' A ∪ f '' B := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩
```

```text
distill theorem image of union
  Let f be a function from α to β.
  Let A and B be sets.
  Then f '' (A ∪ B) = f '' A ∪ f '' B.
proof
  By extensionality, it suffices to show that for every y, y ∈ f '' (A ∪ B) if and only if y ∈ f '' A ∪ f '' B.
  Let y.
  We show both directions.
  First, we show that if y ∈ f '' (A ∪ B) then y ∈ f '' A ∪ f '' B.
    Suppose that y ∈ f '' (A ∪ B).
    Since y ∈ f '' (A ∪ B), we consider two cases.
    Case x ∈ A holds for some x.
      We show that f x ∈ f '' A ∪ f '' B.
        We show that f x ∈ f '' A.
          We show that x ∈ A and f x = f x.
            We have that f x = f x.
            Therefore, x ∈ A and f x = f x.
          Since x ∈ A and f x = f x, f x ∈ f '' A by the definition of image.
        Since f x ∈ f '' A, f x ∈ f '' A ∪ f '' B by the definition of union.
    Case x ∈ B holds for some x.
      We show that f x ∈ f '' A ∪ f '' B.
        We show that f x ∈ f '' B.
          We show that x ∈ B and f x = f x.
            We have that f x = f x.
            Therefore, x ∈ B and f x = f x.
          Since x ∈ B and f x = f x, f x ∈ f '' B by the definition of image.
        Since f x ∈ f '' B, f x ∈ f '' A ∪ f '' B by the definition of union.
  Next, we show that if y ∈ f '' A ∪ f '' B then y ∈ f '' (A ∪ B).
    Suppose that y ∈ f '' A ∪ f '' B.
    Since y ∈ f '' A ∪ f '' B, we consider two cases.
    Case x ∈ A and f x = y hold for some x.
      We show that f x ∈ f '' (A ∪ B).
        We show that x ∈ A ∪ B and f x = f x.
          Because x ∈ A, we have that x ∈ A ∪ B by the definition of union.
          We have that f x = f x.
          Therefore, x ∈ A ∪ B and f x = f x.
        Since x ∈ A ∪ B and f x = f x, f x ∈ f '' (A ∪ B) by the definition of image.
    Case x ∈ B and f x = y hold for some x.
      We show that f x ∈ f '' (A ∪ B).
        We show that x ∈ A ∪ B and f x = f x.
          Because x ∈ B, we have that x ∈ A ∪ B by the definition of union.
          We have that f x = f x.
          Therefore, x ∈ A ∪ B and f x = f x.
        Since x ∈ A ∪ B and f x = f x, f x ∈ f '' (A ∪ B) by the definition of image.
```

### subset_preimage_image

```lean
theorem subset_preimage_image {α β : Type*} (f : α → β) (A : Set α) : A ⊆ f ⁻¹' (f '' A) := by
  intro x hx
  exact ⟨x, hx, rfl⟩
```

```text
distill theorem subset preimage image
  Let f be a function from α to β.
  Let A be a set.
  Then A ⊆ f ⁻¹' f '' A.
proof
  Let x ∈ A.
  We show that x ∈ f ⁻¹' f '' A.
    We show that x ∈ A and f x = f x.
      We have that f x = f x.
      Therefore, x ∈ A and f x = f x.
    Since x ∈ A and f x = f x, x ∈ f ⁻¹' f '' A by the definition of preimage.
```

### cantor

```lean
theorem cantor {α : Type*} (f : α → Set α) : ¬ Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  have h : a ∈ f a ↔ a ∉ f a := by
    constructor
    · intro h
      rw [ha] at h
      exact h
    · intro h
      rw [ha]
      exact h
  tauto
```

```text
distill theorem cantor
  Let f be a function from α to Set α.
  Then f is not surjective.
proof
  Suppose, for contradiction, that f is surjective.
  By the definition of surjective, since f is surjective, we can choose a such that f a = {x | x ∉ f x}.
  We show both directions.
  First, we show that if a ∈ f a then a ∉ f a.
    Suppose that a ∈ f a.
    Because f a = {x | x ∉ f x} and a ∈ f a, we have that a ∈ {x | x ∉ f x}.
  Next, we show that if a ∉ f a then a ∈ f a.
    Suppose that a ∉ f a.
    Since f a = {x | x ∉ f x}, it suffices to show that a ∈ {x | x ∉ f x}.
    Therefore, a ∈ {x | x ∉ f x}.
  This contradicts the fact that a ∈ f a if and only if a ∉ f a by logic.
```

### disjoint_of_subset

```lean
theorem disjoint_of_subset {α : Type*} {A B C : Set α} (h : A ⊆ B) (hBC : B ∩ C = ∅) : A ∩ C = ∅ := by
  by_contra hne
  obtain ⟨x, hxA, hxC⟩ := nonempty_iff_ne_empty.mpr hne
  have hx : x ∈ B ∩ C := ⟨h hxA, hxC⟩
  rw [hBC] at hx
  exact hx
```

```text
distill theorem disjoint of subset
  Let A, B, and C be sets.
  Suppose that A ⊆ B and B ∩ C = ∅.
  Then A ∩ C = ∅.
proof
  Suppose, for contradiction, that ¬A ∩ C = ∅.
  By Set.nonempty_iff_ne_empty, since ¬A ∩ C = ∅, we can choose x ∈ A such that x ∈ C.
  Because A ⊆ B, x ∈ A, and x ∈ C, we have that x ∈ B ∩ C by the definition of intersection.
  Because B ∩ C = ∅ and x ∈ B ∩ C, we have that x ∈ ∅ by the definition of intersection.
```

## Analysis

### limit_unique

```lean
theorem limit_unique {a : ℕ → ℝ} {L M : ℝ} (hL : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε)
    (hM : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - M| < ε) : L = M := by
  by_contra h
  have hpos : 0 < |L - M| / 2 := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    linarith
  obtain ⟨N₁, h₁⟩ := hL _ hpos
  obtain ⟨N₂, h₂⟩ := hM _ hpos
  have h₃ := h₁ (max N₁ N₂) (le_max_left _ _)
  have h₄ := h₂ (max N₁ N₂) (le_max_right _ _)
  have h₅ : |L - M| ≤ |a (max N₁ N₂) - L| + |a (max N₁ N₂) - M| := by
    rw [abs_sub_comm (a _) L]
    exact abs_sub_le _ _ _
  linarith
```

```text
distill theorem limit unique
  Let a be a function from ℕ to ℝ.
  Let L and M be real numbers.
  Suppose that for every ε, if ε > 0 then there exists N such that for every n, if n ≥ N then |a n - L| < ε.
  Suppose that for every ε, if ε > 0 then there exists N such that for every n, if n ≥ N then |a n - M| < ε.
  Then L = M.
proof
  Suppose, for contradiction, that ¬L = M.
  Observe that 0 < |L - M| / 2 : Because 0 < |L - M| ↔ L - M ≠ 0, L - M ≠ 0 ↔ L ≠ M, and ¬L = M, we have that 0 < |L - M|; Since 0 < |L - M|, 0 < |L - M| / 2 by linear arithmetic.
  Since 0 < |L - M| / 2, and for every ε, if ε > 0 then there exists N such that for every n, if n ≥ N then |a n - L| < ε, we can choose N₁ such that ∀ n ≥ N₁, |a n - L| < |L - M| / 2.
  Since 0 < |L - M| / 2, and for every ε, if ε > 0 then there exists N such that for every n, if n ≥ N then |a n - M| < ε, we can choose N₂ such that ∀ n ≥ N₂, |a n - M| < |L - M| / 2.
  Because for every n, if n ≥ N₁ then |a n - L| < |L - M| / 2, we have that |a (max N₁ N₂) - L| < |L - M| / 2 by le_max_left.
  Because for every n, if n ≥ N₂ then |a n - M| < |L - M| / 2, we have that |a (max N₁ N₂) - M| < |L - M| / 2 by le_max_right.
  We have that |L - M| ≤ |a (max N₁ N₂) - L| + |a (max N₁ N₂) - M| by abs_sub_comm and abs_sub_le.
  This contradicts the fact that |a (max N₁ N₂) - L| < |L - M| / 2, |a (max N₁ N₂) - M| < |L - M| / 2, and |L - M| ≤ |a (max N₁ N₂) - L| + |a (max N₁ N₂) - M| by linear arithmetic.
```

### limit_add

```lean
theorem limit_add {a b : ℕ → ℝ} {L M : ℝ} (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε)
    (hb : ∀ ε > 0, ∃ N, ∀ n ≥ N, |b n - M| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n + b n - (L + M)| < ε := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h₃ := h₁ n (le_trans (le_max_left _ _) hn)
  have h₄ := h₂ n (le_trans (le_max_right _ _) hn)
  calc |a n + b n - (L + M)| = |(a n - L) + (b n - M)| := by ring_nf
    _ ≤ |a n - L| + |b n - M| := abs_add_le _ _
    _ < ε := by linarith
```

```text
distill theorem limit add
  Let a and b be functions from ℕ to ℝ.
  Let L and M be real numbers.
  Suppose that for every ε, if ε > 0 then there exists N such that for every n, if n ≥ N then |a n - L| < ε.
  Suppose that for every ε, if ε > 0 then there exists N such that for every n, if n ≥ N then |b n - M| < ε.
  Then for every ε, if ε > 0 then there exists N such that for every n, if n ≥ N then |a n + b n - (L + M)| < ε.
proof
  Let ε.
  Suppose that ε > 0.
  Since ε > 0, and for every y, if y > 0 then there exists N such that for every n, if n ≥ N then |a n - L| < y, we can choose N₁ such that ∀ n ≥ N₁, |a n - L| < ε / 2.
  Since ε > 0, and for every y, if y > 0 then there exists N such that for every n, if n ≥ N then |b n - M| < y, we can choose N₂ such that ∀ n ≥ N₂, |b n - M| < ε / 2.
  Take N = max N₁ N₂.
  Let n.
  Suppose that n ≥ max N₁ N₂.
  Because n ≥ max N₁ N₂, and for every y, if y ≥ N₁ then |a y - L| < ε / 2, we have that |a n - L| < ε / 2 by transitivity of the order and le_max_left.
  Because n ≥ max N₁ N₂, and for every y, if y ≥ N₂ then |b y - M| < ε / 2, we have that |b n - M| < ε / 2 by transitivity of the order and le_max_right.
  We have |a n + b n - (L + M)| = |a n - L + (b n - M)| (by algebra) ≤ |a n - L| + |b n - M| (by triangle inequality) < ε (by linear arithmetic, since |a n - L| < ε / 2 and |b n - M| < ε / 2).
```

### zero_of_small

```lean
theorem zero_of_small {x : ℝ} (h : ∀ ε > 0, |x| < ε) : x = 0 := by
  by_contra hx
  have := h |x| (abs_pos.mpr hx)
  exact lt_irrefl _ this
```

```text
distill theorem zero of small
  Let x be a real number.
  Suppose that for every ε, if ε > 0 then |x| < ε.
  Then x = 0.
proof
  Suppose, for contradiction, that ¬x = 0.
  Because 0 < |x| ↔ x ≠ 0 and ¬x = 0, and for every ε, if ε > 0 then |x| < ε, we have that |x| < |x|.
  This contradicts the fact that |x| < |x| by lt_irrefl.
```

### am_gm

```lean
theorem am_gm (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  linarith [sub_sq x y]
```

```text
distill theorem am gm
  Let x and y be real numbers.
  Then 2 * x * y ≤ x ^ 2 + y ^ 2.
proof
  We have that 0 ≤ (x - y) ^ 2 by sq_nonneg.
  Since 0 ≤ (x - y) ^ 2, 2 * x * y ≤ x ^ 2 + y ^ 2 by linear arithmetic.
```

### bernoulli

```lean
theorem bernoulli {x : ℝ} (hx : -1 ≤ x) (n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ 1 + x := by linarith
    have : (1 + n * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih h
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]
```

```text
distill theorem bernoulli
  Let x be a real number.
  Suppose that -1 ≤ x.
  Then for every natural number n, 1 + ↑n * x ≤ (1 + x) ^ n.
proof
  We proceed by induction on n.
  Base case:
    By simplification, 1 + ↑0 * x ≤ (1 + x) ^ 0.
  Inductive step:
    Suppose that the claim holds for n.
    Because -1 ≤ x, we have that 0 ≤ 1 + x by linear arithmetic.
    Because 1 + ↑n * x ≤ (1 + x) ^ n and 0 ≤ 1 + x, we have that (1 + ↑n * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) by mul_le_mul_of_nonneg_right.
    This step is proved in Lean (by push_cast); no English explanation is available. Goal before: 1 + ↑(n + 1) * x ≤ (1 + x) ^ (n + 1). Goal after: 1 + (↑n + 1) * x ≤ (1 + x) ^ (n + 1).
    Since (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x), it suffices to show that 1 + (↑n + 1) * x ≤ (1 + x) ^ n * (1 + x).
    Since (1 + ↑n * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x), 1 + (↑n + 1) * x ≤ (1 + x) ^ n * (1 + x) by nonlinear arithmetic.
```

### exists_root

```lean
theorem exists_root : ∃ x : ℝ, 0 ≤ x ∧ x ^ 2 = 2 := by
  refine ⟨√2, Real.sqrt_nonneg 2, ?_⟩
  exact Real.sq_sqrt (by norm_num)
```

```text
distill theorem exists root
  there exists a real number x such that 0 ≤ x and x ^ 2 = 2.
proof
  Take x = √2.
  We have that 0 ≤ √2 by Real.sqrt_nonneg.
  It suffices to show that √2 ^ 2 = 2.
  We show that √2 ^ 2 = 2.
    We have that (0 : ℝ) ≤ 2 by numerical computation.
    By Real.sq_sqrt, since (0 : ℝ) ≤ 2, √2 ^ 2 = 2.
```

### abs_cases'

```lean
theorem abs_cases' (x : ℝ) : |x| = x ∨ |x| = -x := by
  by_cases h : 0 ≤ x
  · left
    exact abs_of_nonneg h
  · right
    push_neg at h
    exact abs_of_neg h
```

```text
distill theorem abs cases'
  Let x be a real number.
  Then |x| = x or |x| = -x.
proof
  We consider two cases.
  Case 0 ≤ x holds.
    It suffices to show that |x| = x.
    By abs_of_nonneg, since 0 ≤ x, |x| = x.
  Case ¬0 ≤ x holds.
    It suffices to show that |x| = -x.
    Because ¬0 ≤ x ↔ x < 0 and ¬0 ≤ x, we have that x < 0.
    By abs_of_neg, since x < 0, |x| = -x.
```

## Algebra

### inverse_unique

```lean
theorem inverse_unique {G : Type*} [Group G] {a b : G} (h : a * b = 1) : b = a⁻¹ := by
  calc b = 1 * b := (one_mul b).symm
    _ = a⁻¹ * a * b := by rw [inv_mul_cancel]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ := by rw [h, mul_one]
```

```text
distill theorem inverse unique
  Let G be a group.
  Let a and b : G.
  Suppose that a * b = 1.
  Then b = a⁻¹.
proof
  We have b = 1 * b (by one_mul) = a⁻¹ * a * b (by inv_mul_cancel) = a⁻¹ * (a * b) (by associativity) = a⁻¹ (by mul_one, since a * b = 1).
```

### commutes_of_squares

```lean
theorem commutes_of_squares {G : Type*} [Group G] (h : ∀ g : G, g * g = 1) (a b : G) : a * b = b * a := by
  have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (h g)
  rw [← inv (a * b), mul_inv_rev, inv a, inv b]
```

```text
distill theorem commutes of squares
  Let G be a group.
  Suppose that for every g : G, g * g = 1.
  Then for every a : G and b : G, a * b = b * a.
proof
  Because for every g : G, g * g = 1, we have that for every g : G, g⁻¹ = g by inv_eq_of_mul_eq_one_left.
  Since (a * b)⁻¹ = b⁻¹ * a⁻¹, and for every g : G, g⁻¹ = g, a * b = b * a.
```

### ker_trivial

```lean
theorem ker_trivial {G H : Type*} [Group G] [Group H] (f : G →* H) (h : f.ker = ⊥) : Injective f := by
  intro x y hxy
  have : x * y⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  rw [h, Subgroup.mem_bot] at this
  exact mul_inv_eq_one.mp this
```

```text
distill theorem ker trivial
  Let G and H be groups.
  Let f be a homomorphism from G to H.
  Suppose that f.ker = ⊥.
  Then ⇑f is injective.
proof
  Let x.
  Let y.
  Suppose that f x = f y.
  Because f x = f y, we have that x * y⁻¹ ∈ f.ker by MonoidHom.mem_ker, map_mul, map_inv, and mul_inv_cancel.
  Because f.ker = ⊥ and x * y⁻¹ ∈ f.ker, we have that x * y⁻¹ = 1 by Subgroup.mem_bot.
  Since x * y⁻¹ = 1 ↔ x = y and x * y⁻¹ = 1, x = y.
```

### inter_subgroup

```lean
theorem inter_subgroup {G : Type*} [Group G] (H K : Subgroup G) {x y : G} (hx : x ∈ H ∧ x ∈ K)
    (hy : y ∈ H ∧ y ∈ K) : x * y⁻¹ ∈ H ∧ x * y⁻¹ ∈ K := by
  obtain ⟨hxH, hxK⟩ := hx
  obtain ⟨hyH, hyK⟩ := hy
  constructor
  · exact H.mul_mem hxH (H.inv_mem hyH)
  · exact K.mul_mem hxK (K.inv_mem hyK)
```

```text
distill theorem inter subgroup
  Let G be a group.
  Let H and K : Subgroup G.
  Let x and y : G.
  Suppose that x ∈ H and x ∈ K and y ∈ H and y ∈ K.
  Then x * y⁻¹ ∈ H and x * y⁻¹ ∈ K.
proof
  We prove both parts.
  First, we show that x * y⁻¹ ∈ H.
    We show that x * y⁻¹ ∈ H.
      Because y ∈ H, we have that y⁻¹ ∈ H by Subgroup.inv_mem.
      By Subgroup.mul_mem, since x ∈ H and y⁻¹ ∈ H, x * y⁻¹ ∈ H.
  Next, we show that x * y⁻¹ ∈ K.
    We show that x * y⁻¹ ∈ K.
      Because y ∈ K, we have that y⁻¹ ∈ K by Subgroup.inv_mem.
      By Subgroup.mul_mem, since x ∈ K and y⁻¹ ∈ K, x * y⁻¹ ∈ K.
```

## Topology and logic

### closed_inter

```lean
theorem closed_inter {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (A ∩ B) := by
  rw [← isOpen_compl_iff, compl_inter]
  exact hA.isOpen_compl.union hB.isOpen_compl
```

```text
distill theorem closed inter
  Let X be a topological space.
  Let A and B be sets.
  Let hA and hB be closeds.
  Then A ∩ B is closed.
proof
  By isOpen_compl_iff and De Morgan's law for intersections, it suffices to show that Aᶜ ∪ Bᶜ is open.
  We show that Aᶜ ∪ Bᶜ is open.
    Because A is closed, we have that Aᶜ is open by IsClosed.isOpen_compl.
    Similarly, because B is closed, we have that Bᶜ is open by IsClosed.isOpen_compl.
    By IsOpen.union, since Aᶜ is open and Bᶜ is open, Aᶜ ∪ Bᶜ is open.
```

### continuous_comp

```lean
theorem continuous_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} (hg : Continuous g) (hf : Continuous f) : Continuous (g ∘ f) := by
  constructor
  intro U hU
  exact (hU.preimage hg).preimage hf
```

```text
distill theorem continuous comp
  Let X, Y, and Z be topological spaces.
  Let f be a function from X to Y.
  Let g be a function from Y to Z.
  Suppose that g is continuous and f is continuous.
  Then g ∘ f is continuous.
proof
  This step is proved in Lean (by constructor); no English explanation is available. Goal before: g ∘ f is continuous. Goal after: ∀ (s : Set Z), IsOpen s → IsOpen (g ∘ f ⁻¹' s).
  Let U.
  Suppose that U is open.
  We show that g ∘ f ⁻¹' U is open.
    Because g is continuous and U is open, we have that g ⁻¹' U is open by IsOpen.preimage.
    Since IsOpen (f ⁻¹' g ⁻¹' U), f is continuous, and g ⁻¹' U is open, g ∘ f ⁻¹' U is open.
```

### not_forall'

```lean
theorem not_forall' {α : Type*} (P : α → Prop) (h : ¬ ∀ x, P x) : ∃ x, ¬ P x := by
  by_contra hne
  apply h
  intro x
  by_contra hx
  exact hne ⟨x, hx⟩
```

```text
distill theorem not forall'
  Let P be a predicate on α.
  Suppose that ¬∀ (x : α), P x.
  Then there exists x such that ¬P x.
proof
  Suppose, for contradiction, that ¬∃ x, ¬P x.
  It suffices to show that for every x, P x.
  Let x.
  Suppose, for contradiction, that ¬P x.
  We show that False.
    Because ¬P x, we have that there exists y such that ¬P y.
    This contradicts the fact that ∃ x, ¬P x, and ¬∃ x, ¬P x.
```
