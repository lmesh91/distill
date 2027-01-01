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

@[distill_name Corollary 1]
theorem corollary_1 : ∀ (n : Int), Even n → Even (n ^ 2) := by
  intro n
  suffices h1 : ¬Even (n ^ 2) → ¬Even n from of_contrapositive h1
  intro hn2_not_even
  have hn2_odd : Odd (n ^ 2) := odd_of_not_even hn2_not_even
  have hn_odd : Odd n := lemma_2 n hn2_odd
  exact not_even_of_odd hn_odd

@[distill_name Corollary 2]
theorem corollary_2 : ∀ (n : Int), Even (n ^ 2) → Even n := by
  intro n
  suffices h1 : ¬Even n → ¬Even (n ^ 2) from of_contrapositive h1
  intro hn_not_even
  have hn_odd : Odd n := odd_of_not_even hn_not_even
  have hn2_odd : Odd (n ^ 2) := lemma_1 n hn_odd
  exact not_even_of_odd hn2_odd

@[distill_adjective "congruent to {r} modulo {b}"]
def congruence (n : Int) (r : Int) (b : Int) (h1 : 0 < b := by grind) : Prop :=
  ∃ k, n = b * k + r

@[distill_name Lemma 3]
theorem lemma_3 : ∀ (n : Int), congruence (n ^ 2) 0 4 ∨ congruence (n ^ 2) 1 4 := by
  intro n
  have h1 : Even n ∨ Odd n := even_or_odd n
  rcases h1 with hn_even | hn_odd
  · have ⟨k, hn_eq⟩ : ∃ k, n = 2 * k := hn_even
    have hn2_eq : n ^ 2 = 4 * k ^ 2 + 0 := calc
      n ^ 2 = (2 * k) ^ 2 := by rw [hn_eq]
      _ = 4 * k ^ 2 := by grobner
      _ = 4 * k ^ 2 + 0 := by omega
    have h_congruent : congruence (n ^ 2) 0 4 := ⟨k ^ 2, hn2_eq⟩
    exact (.inl h_congruent)
  · have ⟨k, hn_eq⟩ : ∃ k, n = 2 * k + 1 := hn_odd
    have hn2_eq : n ^ 2 = 4 * (k ^ 2 + k) + 1 := calc
      n ^ 2 = (2 * k + 1) ^ 2 := by rw [hn_eq]
      _ = 4 * k ^ 2 + 4 * k + 1 := by grobner
      _ = 4 * (k ^ 2 + k) + 1 := by omega
    have h_congruent : congruence (n ^ 2) 1 4 := ⟨k ^ 2 + k, hn2_eq⟩
    exact (.inr h_congruent)

@[distill_name Corollary 3]
theorem corollary_3 : ∀ (n : Int), Odd n → congruence (n ^ 2) 1 4 := by
  intro n hn_odd
  have ⟨k, hn_eq⟩ : ∃ k, n = 2 * k + 1 := hn_odd
  have hn2_eq : n ^ 2 = 4 * (k ^ 2 + k) + 1 := calc
    n ^ 2 = (2 * k + 1) ^ 2 := by rw [hn_eq]
    _ = 4 * (k ^ 2 + k) + 1 := by grobner
  exact ⟨k ^ 2 + k, hn2_eq⟩

@[distill_name Pythagorean triple, distill_phrase "{a} {b} and {c} form a Pythagorean triple"]
def pythagorean_triple (a : Int) (b : Int) (c : Int) (h1 : 0 < a := by grind) (h2 : 0 < b := by grind)
    (h3 : 0 < c := by grind) : Prop :=
  a ^ 2 + b ^ 2 = c ^ 2

@[distill_name Lemma 4]
theorem lemma_4 (a b c : Int) (h1 : 0 < a) (h2 : 0 < b) (h3 : 0 < c) (h4 : pythagorean_triple a b c) : ¬(Odd a ∧ Odd b) := by
  intro h5
  have h6 : congruence (a ^ 2) 1 4 ∧ congruence (b ^ 2) 1 4 := ⟨corollary_3 a h5.left, corollary_3 b h5.right⟩
  have h7 : ∃ j k, a ^ 2 = 4 * j + 1 ∧ b ^ 2 = 4 * k + 1 := by
    obtain ⟨⟨k2, h12⟩, k3, h13⟩ := h6
    exact ⟨k2, k3, h12, h13⟩
  have ⟨j, k, h8⟩ := h7
  have h9 : a ^ 2 + b ^ 2 = c ^ 2 := h4
  have hc2_eq : c ^ 2 = 4 * (j + k) + 2 := calc
    c ^ 2 = a ^ 2 + b ^ 2 := Eq.symm h9
    _ = 4 * j + 1 + 4 * k + 1 := by omega
    _ = 4 * (j + k) + 2 := by omega
  have h_congruent : congruence (c ^ 2) 2 4 := ⟨j + k, hc2_eq⟩
  have h10 : congruence (c ^ 2) 0 4 ∨ congruence (c ^ 2) 1 4 := lemma_3 c
  dsimp only [congruence] at h_congruent h10
  obtain ⟨_, h⟩ := h_congruent
  omega

@[distill_name Lemma 5]
theorem lemma_5 (m n : Int) (h1 : Odd m) (h2 : Odd n) : Odd (m * n) := by
  have h3 : ∃ i j, m = 2 * i + 1 ∧ n = 2 * j + 1 := by
    obtain ⟨k, h⟩ := h1
    obtain ⟨k1, h3⟩ := h2
    exact ⟨k, k1, h, h3⟩
  have ⟨i, j, h4⟩ := h3
  have h5 : m * n = 2 * (2 * (i * j) + i + j) + 1 := calc
    m * n = (2 * i + 1) * (2 * j + 1) := by grobner
    _ = 4 * (i * j) + 2 * i + 2 * j + 1 := by grobner
    _ = 2 * (2 * (i * j) + i + j) + 1 := by omega
  exact ⟨2 * (i * j) + i + j, h5⟩
