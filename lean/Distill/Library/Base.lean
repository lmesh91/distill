import Distill.Core.Concepts

/-!
# Names for the mathematics that comes with Lean

Nothing here is defined by Distill, so it can be used with any other library.
-/

namespace Distill

/-! ## Kinds of objects -/

distill noun "element" (α : Type u) := α
distill noun "object" (α : Type u) := α
distill noun "proposition" := Prop
distill noun "statement" := Prop
distill noun Nat "natural number"
distill noun Int "integer"
distill noun Rat "rational number"
distill noun "function[ from {α} to {β}]" (α : Type u) (β : Type v) := α → β
distill noun "relation[ on {α}]" (α : Type u) := α → α → Prop
distill noun List "list[ of {1}]"
distill noun "type" := Type

/-! ## Membership and containment -/

distill noun "element of {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
distill noun "member of {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
distill noun "subset of {B}" [HasSubset γ] (A B : γ) := A ⊆ B
distill adjective "in {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
distill adjective "contained in {B}" [HasSubset γ] (A B : γ) := A ⊆ B
distill phrase "{x} belongs to {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
distill phrase "{x} lies in {A}" [Membership α γ] (A : γ) (x : α) := x ∈ A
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

/-! ## Divisibility -/

distill phrase "{a} divides {b}" [Dvd α] (a b : α) := a ∣ b
distill adjective "divisible by {a}" [Dvd α] (b a : α) := a ∣ b
distill noun "multiple of {a}" [Dvd α] (b a : α) := a ∣ b
distill noun "divisor of {b}" [Dvd α] (a b : α) := a ∣ b
distill noun "factor of {b}" [Dvd α] (a b : α) := a ∣ b

/-! ## Functions and propositions -/

distill adjective Function.Injective "injective"
distill adjective Function.Injective "one-to-one"
distill adjective Function.Surjective "surjective"
distill adjective "true" (p : Prop) := p
distill adjective "false" (p : Prop) := ¬ p

end Distill
