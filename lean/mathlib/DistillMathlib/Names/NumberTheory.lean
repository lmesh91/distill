import Distill.Engine
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Wilson

/-!
# Names for number theory

Hammack, *Book of Proof*, chapters 3 to 7 and 10, and a first course on number theory. Mathlib has
many notions twice, for ℕ and for ℤ or a ring. They share a name, and what a sentence is about says
which one is meant.
-/

/-! ## Divisibility -/

attribute [distill_name even] Even
attribute [distill_name odd] Odd
attribute [distill_name divisibility] Dvd.dvd
attribute [distill_name greatest common divisor, distill_name gcd,
  distill_latex "\\gcd(#1, #2)"] Nat.gcd Int.gcd
attribute [distill_name least common multiple, distill_name lcm,
  distill_latex "\\operatorname{lcm}(#1, #2)"] Nat.lcm Int.lcm
attribute [distill_name coprime, distill_name relatively prime] Nat.Coprime IsCoprime
attribute [distill_name congruence] Nat.ModEq Int.ModEq

/-! ## Primes and special numbers -/

attribute [distill_name prime] Nat.Prime Prime
attribute [distill_name irreducible] Irreducible
attribute [distill_name perfect square] IsSquare
attribute [distill_name squarefree] Squarefree
attribute [distill_name perfect number] Nat.Perfect
attribute [distill_name irrational] Irrational

/-! ## Functions -/

attribute [distill_name factorial] Nat.factorial
attribute [distill_name binomial coefficient, distill_latex "\\binom{#1}{#2}"] Nat.choose
attribute [distill_name totient, distill_name Euler's totient function,
  distill_latex "\\varphi(#1)"] Nat.totient

/-! ## Theorems -/

attribute [distill_name transitivity of divisibility] dvd_trans
attribute [distill_name division algorithm] Nat.div_add_mod Int.mul_ediv_add_emod
attribute [distill_name Bézout's identity] Nat.gcd_eq_gcd_ab Int.gcd_eq_gcd_ab
attribute [distill_name Euclid's lemma] Nat.Prime.dvd_mul Prime.dvd_or_dvd
attribute [distill_name infinitude of primes] Nat.exists_infinite_primes
attribute [distill_name uniqueness of prime factorization] Nat.primeFactorsList_unique
attribute [distill_name Fermat's little theorem]
  Int.ModEq.pow_card_sub_one_eq_one Nat.ModEq.pow_card_sub_one_eq_one ZMod.pow_card_sub_one_eq_one
attribute [distill_name Euler's theorem] Nat.ModEq.pow_totient ZMod.pow_totient
attribute [distill_name Wilson's theorem] ZMod.wilsons_lemma
attribute [distill_name strong induction] Nat.strong_induction_on
attribute [distill_name binomial theorem] add_pow
attribute [distill_name Pascal's rule] Nat.choose_succ_succ
attribute [distill_name symmetry of binomial coefficients] Nat.choose_symm
attribute [distill_name Vandermonde's identity] Nat.add_choose_eq
attribute [distill_name irrationality of the square root of 2] irrational_sqrt_two
