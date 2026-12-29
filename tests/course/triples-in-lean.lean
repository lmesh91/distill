import Distill.Course
set_option distill.stepSize "small"
open Distill Distill.English

@[distill_name Lemma 1]
theorem lemma_1 : ∀ (n : Int), Odd n → Odd (n ^ 2) := by
  intro n hn_odd
  have ⟨k, hn_eq⟩ : ∃ k, n = 2 * k + 1 := hn_odd
  have hn2_eq : n ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := calc
    n ^ 2 = (2 * k + 1) ^ 2 := by rw [hn_eq]
    _ = 4 * k ^ 2 + 4 * k + 1 := by grobner
    _ = 2 * (2 * k ^ 2 + 2 * k) + 1 := by omega
  exact ⟨2 * k ^ 2 + 2 * k, hn2_eq⟩

@[distill_name Lemma 2]
theorem lemma_2 : ∀ (n : Int), Odd (n ^ 2) → Odd n := by
  intro n
  suffices h1 : ¬Odd n → ¬Odd (n ^ 2) from of_contrapositive h1
  intro hn_not_odd
  have hn_even : Even n := even_of_not_odd hn_not_odd
  have ⟨k, hn_eq⟩ : ∃ k, n = 2 * k := hn_even
  have hn2_eq : n ^ 2 = 2 * (2 * k ^ 2) := calc
    n ^ 2 = (2 * k) ^ 2 := by rw [hn_eq]
    _ = 4 * k ^ 2 := by grobner
    _ = 2 * (2 * k ^ 2) := by omega
  have hn2_even : Even (n ^ 2) := ⟨2 * k ^ 2, hn2_eq⟩
  exact not_odd_of_even hn2_even

@[distill_name Corollary to Lemma 2]
theorem corollary_to_lemma_2 : ∀ (n : Int), Even n → Even (n ^ 2) := by
  intro n
  suffices h1 : ¬Even (n ^ 2) → ¬Even n from of_contrapositive h1
  intro hn2_not_even
  have hn2_odd : Odd (n ^ 2) := odd_of_not_even hn2_not_even
  have hn_odd : Odd n := lemma_2 n hn2_odd
  exact not_even_of_odd hn_odd

@[distill_name Corollary to Lemma 1]
theorem corollary_to_lemma_1 : ∀ (n : Int), Even (n ^ 2) → Even n := by
  intro n
  suffices h1 : ¬Even n → ¬Even (n ^ 2) from of_contrapositive h1
  intro hn_not_even
  have hn_odd : Odd n := odd_of_not_even hn_not_even
  have hn2_odd : Odd (n ^ 2) := lemma_1 n hn_odd
  exact not_even_of_odd hn2_odd

@[distill_name Lemma 3]
theorem lemma_3 : ∀ (n : Int), n ^ 2 ≡ 0 (mod 4) ∨ n ^ 2 ≡ 1 (mod 4) := by
  intro n
  have h1 : Even n ∨ Odd n := even_or_odd n
  rcases h1 with hn_even | hn_odd
  · have ⟨k, hn_eq⟩ : ∃ k, n = 2 * k := hn_even
    have hn2_eq : n ^ 2 = 4 * k ^ 2 := by grobner
    have h_congruent : n ^ 2 ≡ 0 (mod 4) := ⟨(n ^ 2 - 0) / 4, by omega⟩
    exact (.inl h_congruent)
  · have ⟨k, hn_eq⟩ : ∃ k, n = 2 * k + 1 := hn_odd
    have hn2_eq : n ^ 2 = 4 * (k ^ 2 + k) + 1 := by grobner
    have h_congruent : n ^ 2 ≡ 1 (mod 4) := by
      obtain ⟨_, h⟩ := hn_odd
      exact ⟨(n ^ 2 - 1) / 4, by omega⟩
    exact (.inr h_congruent)

@[distill_name Corollary to Lemma 3]
theorem corollary_to_lemma_3 : ∀ (n : Int), Odd n → n ^ 2 ≡ 1 (mod 4) := by
  intro n hn_odd
  have h1 : n ^ 2 ≡ 0 (mod 4) ∨ n ^ 2 ≡ 1 (mod 4) := lemma_3 n
  rcases h1 with h_congruent | h_congruent2
  · have h2 : ∃ k, n ^ 2 = 4 * k := by
      have ⟨_, h2⟩ := h_congruent
      exact ⟨n ^ 2 / 4, by omega⟩
    have ⟨k, hn2_eq⟩ := h2
    have hn2_eq2 : n ^ 2 = 2 * (2 * k) := by omega
    have hn2_even : Even (n ^ 2) := ⟨2 * k, hn2_eq2⟩
    have hn2_odd : Odd (n ^ 2) := lemma_1 n hn_odd
    exfalso
    exact not_odd_of_even hn2_even hn2_odd
  · exact h_congruent2

@[distill_name Pythagorean triple, distill_phrase "{x} {y} and {z} form a Pythagorean triple"]
def pythagorean_triple (x : Int) (y : Int) (z : Int) : Prop :=
  x ^ 2 + y ^ 2 = z ^ 2

@[distill_name Lemma 4]
theorem lemma_4 {a b c : Int} (h1 : pythagorean_triple a b c) : ¬(Odd a ∧ Odd b) := by
  intro h2
  have h3 : a ^ 2 ≡ 1 (mod 4) ∧ b ^ 2 ≡ 1 (mod 4) := ⟨corollary_to_lemma_3 a h2.left, corollary_to_lemma_3 b h2.right⟩
  have h4 : ∃ j k, a ^ 2 = 4 * j + 1 ∧ b ^ 2 = 4 * k + 1 := by
    obtain ⟨h5, h6⟩ := h3
    have ⟨c1, h9⟩ := h5
    have ⟨c2, h10⟩ := h6
    exact ⟨c1, c2, by omega, by omega⟩
  have ⟨j, k, h5⟩ := h4
  have h6 : a ^ 2 + b ^ 2 = c ^ 2 := h1
  have hc2_eq : c ^ 2 = 4 * (j + k) + 2 := calc
    c ^ 2 = a ^ 2 + b ^ 2 := by rw [h6]
    _ = 4 * j + 1 + 4 * k + 1 := by omega
    _ = 4 * (j + k) + 2 := by omega
  have h_congruent : c ^ 2 ≡ 2 (mod 4) := ⟨(c ^ 2 - 2) / 4, by omega⟩
  have h7 : c ^ 2 ≡ 0 (mod 4) ∨ c ^ 2 ≡ 1 (mod 4) := lemma_3 c
  dsimp only [Distill.Congruent] at h_congruent h7
  have ⟨_, h⟩ := h_congruent
  omega

@[distill_name primitive Pythagorean triple, distill_phrase "{x} {y} and {z} form a primitive Pythagorean triple"]
def primitive_pythagorean_triple (x : Int) (y : Int) (z : Int) : Prop :=
  pythagorean_triple x y z ∧ ¬∃ w, w > 1 ∧ w ∣ x ∧ w ∣ y ∧ w ∣ z

@[distill_name Theorem of Primitive Pythagorean Triples]
theorem theorem_of_primitive_pythagorean_triples {a b c : Int} (h1 : primitive_pythagorean_triple a b c) : (Odd a ∧ Even b ∨ Even a ∧ Odd b) ∧ Odd c := by
  have h2 : Odd a ∧ Even b ∨ Even a ∧ Odd b := by
    suffices h2 : ¬(Odd a ∧ Odd b ∨ Even a ∧ Even b) by
      simp only [Distill.Odd, Distill.Even] at *
      simp only [exists_or, Distill.exists_eq_mul, Distill.exists_eq_mul_add] at h2 ⊢
      omega
    intro h2
    rcases h2 with h3 | h4
    · have h4 : ¬(Odd a ∧ Odd b) := lemma_4 h1.left
      exact h4 h3
    · have h5 : Even (a ^ 2) ∧ Even (b ^ 2) := ⟨corollary_to_lemma_2 a h4.left, corollary_to_lemma_2 b h4.right⟩
      have h6 : ∃ j k, a ^ 2 = 2 * j ∧ b ^ 2 = 2 * k := by
        obtain ⟨⟨k2, h10⟩, k3, h11⟩ := h5
        exact ⟨k2, k3, h10, h11⟩
      have ⟨j, k, h7⟩ := h6
      have h8 : a ^ 2 + b ^ 2 = c ^ 2 := h1.left
      have hc2_eq : c ^ 2 = 2 * (j + k) := calc
        c ^ 2 = a ^ 2 + b ^ 2 := Eq.symm h8
        _ = 2 * j + 2 * k := by omega
        _ = 2 * (j + k) := by omega
      have hc2_even : Even (c ^ 2) := ⟨j + k, hc2_eq⟩
      have hc_even : Even c := corollary_to_lemma_1 c hc2_even
      have h9 : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := ⟨h4.left, ⟨h4.right, hc_even⟩⟩
      have h_not_triple : ¬primitive_pythagorean_triple a b c := by
        have h3 : ∃ d, d > 1 ∧ d ∣ a ∧ d ∣ b ∧ d ∣ c := ⟨2, by omega, h9.left, h9.right.left, h9.right.right⟩
        exact fun h => h.right h3
      exact h_not_triple (h1)
  have hc_odd : Odd c := by
    -- Remark: We use "without loss of generality" here, and explicitly show that it holds for both cases.
    have h3 : ∀ (x y z : Int), primitive_pythagorean_triple x y z ∧ Even x ∧ Odd y → Odd z := by
      intro x y z h3
      have hx2_even : Even (x ^ 2) := corollary_to_lemma_2 x h3.right.left
      have hy2_odd : Odd (y ^ 2) := lemma_1 y h3.right.right
      have h4 : ∃ j k, x ^ 2 = 2 * j ∧ y ^ 2 = 2 * k + 1 := by
        obtain ⟨k, h⟩ := hx2_even
        obtain ⟨k1, h4⟩ := hy2_odd
        exact ⟨k, k1, h, h4⟩
      have ⟨j, k, hx2_eq, hy2_eq⟩ := h4
      have h5 : x ^ 2 + y ^ 2 = z ^ 2 := h3.left.left
      have hz2_eq : z ^ 2 = 2 * (j + k) + 1 := calc
        z ^ 2 = x ^ 2 + y ^ 2 := Eq.symm h5
        _ = 2 * j + 2 * k + 1 := by omega
        _ = 2 * (j + k) + 1 := by omega
      have hz2_odd : Odd (z ^ 2) := ⟨j + k, hz2_eq⟩
      exact lemma_2 z hz2_odd
    have h4 : Even a ∧ Odd b → Odd c := by
      intro h4
      have h_triple : primitive_pythagorean_triple a b c := h1
      exact h3 a b c ⟨h_triple, ⟨h4.left, h4.right⟩⟩
    have h5 : Odd a ∧ Even b → Odd c := by
      intro h5
      have h_triple : primitive_pythagorean_triple b a c := ⟨by change b ^ 2 + a ^ 2 = c ^ 2; have : a ^ 2 + b ^ 2 = c ^ 2 := h1.left; omega, fun ⟨w, h⟩ => h1.right ⟨w, h.left, h.right.right.left, h.right.left, h.right.right.right⟩⟩
      exact h3 b a c ⟨h_triple, ⟨h5.right, h5.left⟩⟩
    exact (h2).elim (fun h => h5 h) (fun h => h4 h)
  exact ⟨h2, hc_odd⟩
