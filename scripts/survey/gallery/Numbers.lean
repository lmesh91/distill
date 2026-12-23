import Distill
open Distill Distill.English

/-! Whole numbers: divisibility, parity, inequalities and equations. -/

namespace Gallery

@[distill_adjective "even"]
def Even (n : Int) : Prop := ∃ k, n = 2 * k

@[distill_adjective "odd"]
def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1

@[distill_operation "square of {n}"]
def square (n : Int) : Int := n * n

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

@[distill_adjective "prime"]
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

@[distill_phrase "{a} and {b} are coprime"]
def Coprime (a b : Nat) : Prop := ∀ d, d ∣ a → d ∣ b → d = 1

theorem even_mul (n m : Int) (h : Even n) : Even (n * m) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k * m, by rw [hk, Int.mul_assoc]⟩

theorem even_add (n m : Int) (h : Even n) (h' : Even m) : Even (n + m) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  exact ⟨a + b, by omega⟩

theorem odd_add_odd (n m : Int) (h : Odd n) (h' : Odd m) : Even (n + m) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b + 1, by omega⟩

theorem even_or_odd (n : Int) : Even n ∨ Odd n := by
  by_cases h : n % 2 = 0
  · left
    exact ⟨n / 2, by omega⟩
  · right
    exact ⟨n / 2, by omega⟩

theorem even_or_odd_nat (n : Nat) : (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1 := by
  induction n with
  | zero => left; exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
    · right
      exact ⟨k, by omega⟩
    · left
      exact ⟨k + 1, by omega⟩

theorem not_even_and_odd (n : Int) (h : Even n) : ¬ Odd n := by
  intro ho
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := ho
  omega

theorem square_nonneg (n : Int) : 0 ≤ square n := by
  unfold square
  rcases Int.le_total 0 n with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem bigger : ∀ n : Int, ∃ m : Int, m > n ∧ Even m := by
  intro n
  refine ⟨2 * n + 2 * n.natAbs + 2, by omega, n + n.natAbs + 1, by omega⟩

theorem dvd_trans' (a b c : Nat) (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, rfl⟩ := k
  exact ⟨m * n, Nat.mul_assoc a m n⟩

theorem dvd_add' (a b c : Nat) (h : a ∣ b) (k : a ∣ c) : a ∣ b + c := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := k
  exact ⟨m + n, by rw [hm, hn, Nat.mul_add]⟩

theorem mul_le (a b : Int) (h : a ≤ b) (h0 : 0 ≤ a) : a * a ≤ b * b := by
  calc a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left h h0
    _ ≤ b * b := Int.mul_le_mul_of_nonneg_right h (by omega)

theorem sum_formula (s : Nat → Nat) (h0 : s 0 = 0) (h : ∀ n, s (n + 1) = s n + (n + 1)) (n : Nat) :
    2 * s n = n * (n + 1) := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [h, Nat.mul_add, ih, ← Nat.add_mul, Nat.mul_comm]

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem product_order (a b c : Nat) : a * b * c = c * b * a := by
  rw [Nat.mul_comm (a * b) c, Nat.mul_comm a b, Nat.mul_assoc]

theorem between (x y : Nat) (h : x < y) (h' : y < x + 2) : y = x + 1 := by omega

theorem cancel (a b c : Int) (h : a + c = b + c) : a = b := by
  have h' : a + c - c = b + c - c := by rw [h]
  simpa using h'

distill theorem even squares
  Let n be an integer.
  Suppose that n is even.
  Then the square of n is even.
proof
  Choose k such that n = 2 * k.
  It suffices to show that n * n is even.
  Because n = 2 * k, we have that n * n = 2 * k * n.
  Then n * n = 2 * (k * n) by associativity of multiplication.
  Therefore, n * n is even by the definition of even.

/-- From steps of two to all numbers. -/
theorem from_steps_of_two (P : Nat → Prop) (h : ∀ n, n < 2 → P n) (hs : ∀ n, P n → P (n + 2)) (n : Nat) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 2
    · exact h n hn
    · have h' : P (n - 2) := ih (n - 2) (by omega)
      have e : n = n - 2 + 2 := by omega
      rw [e]
      exact hs (n - 2) h'

end Gallery
