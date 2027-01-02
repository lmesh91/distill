import Lean

/-!
# Divisibility of powers

`omega` takes `b ^ n` for a number that it knows nothing about. What everybody knows is that a prime that divides `b ^ n` divides `b`, that `4` divides
`b ^ n` if `b` is even and `n ≥ 2`, and that a number that divides `a`, `b` and `c` cannot do so if their greatest common divisor is 1. With these facts for
the powers and the divisors that a step is about, `omega` finds the rest.

For powers with a number as exponent, such as "only 0 and 1 are squares modulo 3", all remainders are tried.
-/

namespace Distill

/-- `p` is a prime number, in a form that Lean can compute. -/
abbrev IsSmallPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ≤ p → d ∣ p → d = 1 ∨ d = p

theorem dvd_or_dvd_of_dvd_mul {p : Nat} (hp : IsSmallPrime p) {a b : Int} (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left]
  have hd := Nat.gcd_dvd_left p a.natAbs
  rcases hp.2 _ (Nat.le_of_dvd (by omega) hd) hd with h1 | h1
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left h1 h)
  · exact .inl (h1 ▸ Nat.gcd_dvd_right p a.natAbs)

theorem dvd_of_dvd_pow (p : Nat) (hp : IsSmallPrime p) (b : Int) (n : Nat) (h : (p : Int) ∣ b ^ n) : (p : Int) ∣ b := by
  induction n with
  | zero =>
    have := Int.le_of_dvd (by simp) h
    have := hp.1
    simp at *
    omega
  | succ n ih =>
    rw [Int.pow_succ] at h
    exact (dvd_or_dvd_of_dvd_mul hp h).elim ih id

theorem pow_dvd_pow (p : Int) (b : Int) (k n : Nat) (hk : k ≤ n) (h : p ∣ b) : p ^ k ∣ b ^ n := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨m, rfl⟩ := Nat.le.dest hk
  exact ⟨p ^ m * c ^ (k + m), by rw [Int.mul_pow, Int.pow_add]; grobner⟩

theorem pow_add_eq (b : Int) (k m n : Nat) (h : n = m + k) : b ^ n = b ^ k * b ^ m := by rw [h, Int.pow_add, Int.mul_comm]

theorem pow_add_eq_nat (b k m n : Nat) (h : n = m + k) : b ^ n = b ^ k * b ^ m := by rw [h, Nat.pow_add, Nat.mul_comm]

theorem not_dvd_both {a b : Int} (h : Int.gcd a b = 1) (p : Nat) (hp : 2 ≤ p) : ¬((p : Int) ∣ a ∧ (p : Int) ∣ b) := fun ⟨ha, hb⟩ => by
  have := Int.le_of_dvd (by rw [h]; decide) (Int.dvd_coe_gcd ha hb)
  rw [h] at this; omega

theorem not_dvd_all {a b c : Int} (h : Int.gcd (Int.gcd a b) c = 1) (p : Nat) (hp : 2 ≤ p) : ¬((p : Int) ∣ a ∧ (p : Int) ∣ b ∧ (p : Int) ∣ c) :=
  fun ⟨ha, hb, hc⟩ => not_dvd_both h p hp ⟨Int.dvd_coe_gcd ha hb, hc⟩

/-! The same for natural numbers -/

theorem dvd_or_dvd_of_dvd_mul_nat {p : Nat} (hp : IsSmallPrime p) {a b : Nat} (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have := dvd_or_dvd_of_dvd_mul hp (a := a) (b := b) (by rw [← Int.natCast_mul]; exact Int.ofNat_dvd.2 h)
  omega

theorem dvd_of_dvd_pow_nat (p : Nat) (hp : IsSmallPrime p) (b n : Nat) (h : p ∣ b ^ n) : p ∣ b :=
  Int.ofNat_dvd.1 (dvd_of_dvd_pow p hp b n (by rw [← Int.natCast_pow]; exact Int.ofNat_dvd.2 h))

theorem pow_dvd_pow_nat (p b k n : Nat) (hk : k ≤ n) (h : p ∣ b) : p ^ k ∣ b ^ n :=
  Int.ofNat_dvd.1 (by rw [Int.natCast_pow, Int.natCast_pow]; exact pow_dvd_pow p b k n hk (Int.ofNat_dvd.2 h))

theorem not_dvd_both_nat {a b : Nat} (h : Nat.gcd a b = 1) (p : Nat) (hp : 2 ≤ p) : ¬(p ∣ a ∧ p ∣ b) := fun ⟨ha, hb⟩ => by
  have := Nat.le_of_dvd (by rw [h]; decide) (Nat.dvd_gcd ha hb)
  rw [h] at this; omega

theorem not_dvd_all_nat {a b c : Nat} (h : Nat.gcd (Nat.gcd a b) c = 1) (p : Nat) (hp : 2 ≤ p) : ¬(p ∣ a ∧ p ∣ b ∧ p ∣ c) :=
  fun ⟨ha, hb, hc⟩ => not_dvd_both_nat h p hp ⟨Nat.dvd_gcd ha hb, hc⟩

end Distill
