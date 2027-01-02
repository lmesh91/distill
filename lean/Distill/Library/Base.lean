import Distill.Core.Citations
import Distill.Core.Concepts
import Distill.Core.Methods

/-!
# Names for the mathematics that comes with Lean

Nothing here is defined by Distill, so it can be used with any other library.
-/

namespace Distill

/-! ## Kinds of objects -/

/-- One of the things that a set or a type is made of. -/
distill noun "element" (α : Type u) := α
/-- Anything that mathematics is about. -/
distill noun "object" (α : Type u) := α
/-- A statement, which is true or false. -/
distill noun "proposition" := Prop
/-- A proposition, which is true or false. -/
distill noun "statement" := Prop
/-- 0, 1, 2, 3, …: a natural number is 0, or it is one more than another natural number. -/
distill noun Nat "natural number"
/-- …, -2, -1, 0, 1, 2, …: an integer is a natural number `n`, or `-(n + 1)` for a natural number `n`. -/
distill noun Int "integer"
/-- A quotient `p / q` of an integer `p` and a natural number `q` that is not 0. Quotients such as `1 / 2` and `2 / 4` are one number. -/
distill noun Rat "rational number"
-- Before "function", which these are too.
/-- Something that two objects can have to do with each other, such as being equal. -/
distill noun "relation[ on {α}]" (α : Sort u) := α → α → Prop
/-- Something that can be said of an object, such as that it is even. -/
distill noun "predicate[ on {α}]" (α : Sort u) := α → Prop
/-- It gives one object of the second kind for each object of the first kind. -/
distill noun "function[ from {α} to {β}]" (α : Sort u) (β : Sort v) := α → β
/-- It gives one object of the second kind for each object of the first kind. -/
distill noun "mapping[ from {α} to {β}]" (α : Sort u) (β : Sort v) := α → β
/-- It gives one object of the second kind for each object of the first kind. -/
distill noun "map[ from {α} to {β}]" (α : Sort u) (β : Sort v) := α → β
distill noun List "list[ of {1}]"
/-- A kind of object, such as the natural numbers. -/
distill noun "type" := Type
/-- One of the things that a type is made of. -/
distill noun "element of {α}" (α : Sort u) := α

/-! ## Membership and containment -/

distill noun "element of {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
distill noun "member of {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
/-- Every element of the first set is an element of the second. -/
distill noun "subset of {B}" [HasSubset γ] (A B : γ) := A ⊆ B
distill adjective "in {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
distill adjective "contained in {B}" [HasSubset γ] (A B : γ) := A ⊆ B
distill phrase "{x} belongs to {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
distill phrase "{x} lies in {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
distill adjective "included in {B}" [HasSubset γ] (A B : γ) := A ⊆ B
distill phrase "{B} contains {A}" [HasSubset γ] (A B : γ) := A ⊆ B
distill phrase "{A} contains {x}" [Membership α γ] (A : γ) (x : α) := x ∈ A

/-! ## Equality and order -/

distill adjective "equal to {y}" (x y : α) := x = y
distill phrase "{x} equals {y}" (x y : α) := x = y
distill phrase "{x} and {y} are equal" (x y : α) := x = y
distill adjective "less than {y}" [LT α] (x y : α) := x < y
distill adjective "greater than {y}" [LT α] (x y : α) := x > y
distill adjective "at most {y}" [LE α] (x y : α) := x ≤ y
distill adjective "at least {y}" [LE α] (x y : α) := x ≥ y
distill adjective "less than or equal to {y}" [LE α] (x y : α) := x ≤ y
distill adjective "greater than or equal to {y}" [LE α] (x y : α) := x ≥ y

distill adjective "positive" [LT α] [OfNat α 0] (x : α) := 0 < x
distill adjective "negative" [LT α] [OfNat α 0] (x : α) := x < 0
distill adjective "nonnegative" [LE α] [OfNat α 0] (x : α) := 0 ≤ x
distill adjective "zero" [OfNat α 0] (x : α) := x = 0
distill adjective "nonzero" [OfNat α 0] (x : α) := x ≠ 0

/-! ## Divisibility -/

/-- The second number is a multiple of the first: it is `a * c` for some `c`. -/
distill phrase "{a} divides {b}" [Dvd α] (a b : α) := a ∣ b
distill adjective "divisible by {a}" [Dvd α] (b a : α) := a ∣ b
distill noun "multiple of {a}" [Dvd α] (b a : α) := a ∣ b
distill noun "divisor of {b}" [Dvd α] (a b : α) := a ∣ b
/-- No number greater than 1 divides both. -/
distill phrase "{a} and {b} are coprime" (a b : Nat) := Nat.Coprime a b
/-- No number greater than 1 divides both. -/
distill phrase "{a} and {b} are relatively prime" (a b : Nat) := Nat.Coprime a b
distill noun "factor of {b}" [Dvd α] (a b : α) := a ∣ b

/-! ## Operations -/

distill operation "union of {A} and {B}" [Union α] (A B : α) := A ∪ B
distill operation "intersection of {A} and {B}" [Inter α] (A B : α) := A ∩ B
distill operation "sum of {a} and {b}" [Add α] (a b : α) := a + b
distill operation "product of {a} and {b}" [Mul α] (a b : α) := a * b
distill operation "difference of {a} and {b}" [Sub α] (a b : α) := a - b
-- "The composition of f and g" is the one that makes sense, and the sentence has to say more if both do.
distill operation "composition of {f} and {g}" (f : α → β) (g : β → γ) := g ∘ f
distill operation "composition of {f} and {g}" (f : β → γ) (g : α → β) := f ∘ g
distill operation "square of {n}" [HMul α α α] (n : α) := n * n
distill operation "greatest common divisor of {a} and {b}" (a b : Nat) := Nat.gcd a b
distill operation "length of {l}" (l : List α) := l.length

/-! ## Functions and propositions -/

distill adjective Function.Injective "injective"
distill adjective Function.Injective "one-to-one"
distill adjective Function.Surjective "surjective"
distill noun Equivalence "equivalence relation"
distill noun "equivalence relation on {α}" (α : Type u) (R : α → α → Prop) := Equivalence R
distill phrase "{p} is equivalent to {q}" (p q : Prop) := p ↔ q
distill phrase "{p} and {q} are equivalent" (p q : Prop) := p ↔ q

/-- It does not matter how three objects are bracketed. -/
distill adjective "associative" (f : α → α → α) := Std.Associative f
/-- It does not matter which of two objects comes first. -/
distill adjective "commutative" (f : α → α → α) := Std.Commutative f

/-! ## Laws

Lean's name for a law says which numbers it is about, and a reader sees that from the formula. -/

attribute [distill_name associativity of addition] Nat.add_assoc Int.add_assoc Rat.add_assoc
attribute [distill_name distributivity] Nat.mul_add Nat.add_mul Int.mul_add Int.add_mul
attribute [distill_name monotonicity of multiplication]
  Int.mul_le_mul_of_nonneg_left Int.mul_le_mul_of_nonneg_right Nat.mul_le_mul_left Nat.mul_le_mul_right Nat.mul_le_mul
attribute [distill_name properties of zero and one]
  Nat.zero_add Nat.add_zero Nat.zero_mul Nat.mul_zero Nat.one_mul Nat.mul_one
  Int.zero_add Int.add_zero Int.zero_mul Int.mul_zero Int.one_mul Int.mul_one
attribute [distill_name positivity] Nat.succ_pos Nat.zero_lt_succ Nat.pos_of_ne_zero
attribute [distill_name trichotomy] Nat.lt_trichotomy Int.lt_trichotomy
attribute [distill_name totality of the order] Nat.le_total Int.le_total
attribute [distill_name transitivity of the order] Nat.le_trans Nat.lt_trans Nat.lt_of_lt_of_le Nat.lt_of_le_of_lt
  Int.le_trans Int.lt_trans Int.lt_of_lt_of_le Int.lt_of_le_of_lt
attribute [distill_name rule of signs] Nat.mul_pos Int.mul_nonneg Int.mul_nonneg_of_nonpos_of_nonpos Int.mul_pos
  Int.mul_nonpos_of_nonneg_of_nonpos Int.mul_nonpos_of_nonpos_of_nonneg
attribute [distill_name commutativity of addition] Nat.add_comm Int.add_comm Rat.add_comm
attribute [distill_name associativity of multiplication] Nat.mul_assoc Int.mul_assoc Rat.mul_assoc
attribute [distill_name commutativity of multiplication] Nat.mul_comm Int.mul_comm Rat.mul_comm

/-- Any integer can be divided by a positive one, with a remainder. -/
@[distill_name division algorithm]
theorem division_algorithm (a b : Int) (h : 0 < b) : ∃ q r, a = b * q + r ∧ 0 ≤ r ∧ r < b :=
  ⟨a / b, a % b, (Int.mul_ediv_add_emod a b).symm, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h⟩

/-! ## Theorems that have no name -/

distill obvious Nat.zero_add Nat.add_zero Nat.mul_one Nat.one_mul Nat.mul_zero Nat.zero_mul Nat.succ_pos
  Nat.zero_lt_succ Nat.le_refl Nat.le_of_lt Nat.lt_irrefl Nat.succ_le_of_lt Nat.lt_of_lt_of_le Nat.lt_of_le_of_lt
  Nat.le_trans Nat.lt_trans Nat.not_lt Nat.not_le Int.zero_add Int.add_zero Int.mul_one Int.one_mul Int.mul_zero
  Int.zero_mul Int.le_refl Int.le_of_lt Int.lt_irrefl id trivial rfl
distill fact Nat.lt_trichotomy Int.lt_trichotomy "of two numbers, one is less than the other or they are equal"
distill fact Nat.le_total Int.le_total "of two numbers, one is at most the other"
distill fact Nat.mul_pos "a product of positive numbers is positive"

/-! ## Notation

`2k`, but `2 ⋅ 2` and `n ⋅ n`. -/

distill latex Int.natAbs "|#1|"
distill latex HMul.hMul "#1 #2"
distill latex HMul.hMul "#1 \\, #2" when the right side starts with a word
distill latex HMul.hMul "#1 \\cdot #2" when the right side starts with a digit or both sides are the same or
  the left side ends with a word or the left side is a quotient

end Distill

namespace Distill.Library

/-! ## Methods

Their names have to be honest: "by arithmetic" says how a fact is proved, and "clearly" would not.
`Distill.Core.Methods` explains the options. -/

proof_method "arithmetic"
  for (_ : Nat) = _, (_ : Nat) ≠ _, (_ : Nat) < _, (_ : Nat) ≤ _, (_ : Nat) ∣ _,
    ¬ (_ : Nat) < _, ¬ (_ : Nat) ≤ _, ¬ (_ : Nat) ∣ _,
    (_ : Int) = _, (_ : Int) ≠ _, (_ : Int) < _, (_ : Int) ≤ _, (_ : Int) ∣ _,
    ¬ (_ : Int) < _, ¬ (_ : Int) ≤ _, ¬ (_ : Int) ∣ _
  := omega

/-- Both sides are the same once definitions are unfolded. -/
proof_method (cite_only) (unfolds)
  (explains := rfl Eq.refl Iff.rfl Iff.refl HEq.rfl HEq.refl Lean.Parser.Tactic.dsimp
    Lean.Parser.Tactic.unfold)
  "definition" := rfl

/-- Lean evaluates a procedure that decides the statement, such as comparing two numbers. -/
proof_method (cite_only) (priority := 900) (explains := of_decide_eq_true) "computation" := decide | rfl

proof_method (cite_only) "associativity and commutativity" := ac_rfl

/-- "Therefore n^2 = (2k)^2 = 4k^2 by arithmetic": a claim that is not linear, for an author who says so. -/
proof_method (cite_only) (priority := 950) "arithmetic" := grobner

proof_method (priority := 900) "arithmetic" for (_ : Rat) < _, (_ : Rat) ≤ _, (_ : Rat) ≥ _, (_ : Rat) > _ := grind

/-- Multiplying out and collecting terms, and putting equal things in place of each other. -/
proof_method "algebra" for (_ : Int) = _, (_ : Nat) = _, (_ : Rat) = _ := grobner

/-- Unfold definitions, name what the facts say exists, and say which object shows that something does. -/
proof_method (cite_only) "routine steps" := distill_routine

proof_method (cite_only) (explains := of_eq_true Lean.Parser.Tactic.pushCast) "simplification" :=
  simp | simp [facts] | simpa using facts | simp at facts | simp_all

/-- Lean's general search. It combines cases, equalities and arithmetic, so it has no better name. -/
proof_method (cite_only) (priority := 100) "automation" := grind

end Distill.Library

tactic_internals Lean.Omega Lean.Grind Int.Linear Nat.Linear Int.emod_pos_of_not_dvd Nat.emod_pos_of_not_dvd
