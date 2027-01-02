import Distill

/-!
# The words of a first course on proofs

What such a course defines before its first homework: "even", "prime", "reflexive", "bijection". They are not part of `import Distill`, since a
course can define them in its own way, and a word means one thing in a document. `import Distill.Course` brings all of them.
-/

namespace Distill

open Distill.English

/-! ## Numbers -/

/-- `n` is twice an integer. -/
@[distill_name even] def Even (n : Int) : Prop := ∃ k, n = 2 * k
distill adjective Even "even"
distill noun Even "even number"

/-- `n` is one more than twice an integer. -/
@[distill_name odd] def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1
distill adjective Odd "odd"
distill noun Odd "odd number"

distill phrase "{m} and {n} have the same parity" (m n : Int) := Even m ↔ Even n

/-- `n` is `k ^ 2` for an integer `k`. -/
@[distill_name square] protected def Square (n : Int) : Prop := ∃ k, n = k ^ 2
distill noun Distill.Square "square"
distill noun Distill.Square "perfect square"

/-- `p` is at least 2, and only 1 and `p` divide it. -/
@[distill_name prime] def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
distill adjective Prime "prime"
distill noun Prime "prime[ number]"

/-- `a` and `b` leave the same remainder on division by `n`. -/
@[distill_name congruent] def Congruent (n a b : Int) : Prop := n ∣ a - b
@[inherit_doc] scoped notation:50 a " ≡ " b " (mod " n ")" => Congruent n a b
distill latex (Congruent n a b) "#a \\equiv #b \\pmod{#n}"
distill adjective "congruent to {b} modulo {n}" (n a b : Int) := Congruent n a b
distill phrase "{a} and {b} are congruent modulo {n}" (n a b : Int) := Congruent n a b

/-! What everybody knows about them, so that a proof can use it without a reason -/

@[distill_fact] theorem even_or_odd (n : Int) : Even n ∨ Odd n :=
  (Int.emod_two_eq n).imp (fun h => ⟨n / 2, by omega⟩) (fun h => ⟨n / 2, by omega⟩)
@[distill_fact] theorem odd_or_even (n : Int) : Odd n ∨ Even n := (even_or_odd n).symm
@[distill_fact] theorem not_odd_of_even {n : Int} : Even n → ¬Odd n := fun ⟨_, _⟩ ⟨_, _⟩ => by omega
@[distill_fact] theorem not_even_of_odd {n : Int} : Odd n → ¬Even n := fun h h' => not_odd_of_even h' h
@[distill_fact] theorem even_of_not_odd {n : Int} : ¬Odd n → Even n := (even_or_odd n).resolve_right
@[distill_fact] theorem odd_of_not_even {n : Int} : ¬Even n → Odd n := (even_or_odd n).resolve_left

distill fact even_or_odd odd_or_even "every integer is even or odd"
distill fact not_odd_of_even not_even_of_odd "no integer is both even and odd"
distill fact even_of_not_odd odd_of_not_even "every integer is even or odd"

/-! ## Sets and functions -/

/-- The set of all subsets of `A` -/
@[distill_name power set] def PowerSet (A : Set α) : Set (Set α) := { X | X ⊆ A }
@[inherit_doc] scoped notation:max "𝒫" A:max => PowerSet A
distill latex (PowerSet A) "\\mathcal{P}(#A)"
distill operation PowerSet "power set of {A}"

/-- The pairs of an element of `A` and an element of `B` -/
@[distill_name Cartesian product] def Product (A : Set α) (B : Set β) : Set (α × β) := { p | p.1 ∈ A ∧ p.2 ∈ B }
distill latex (Product A B) "#A \\times #B"
distill operation "Cartesian product of {A} and {B}" (A : Set α) (B : Set β) := Product A B
distill operation "product of {A} and {B}" (A : Set α) (B : Set β) := Product A B

/-- What `f` gives for the elements of `A` -/
@[distill_name image] def Image (f : α → β) (A : Set α) : Set β := { y | ∃ x, x ∈ A ∧ f x = y }
distill latex (Image f A) "#f(#A)"
distill operation "image of {A}[ under {f}]" (f : α → β) (A : Set α) := Image f A

/-- All values of `f` -/
@[distill_name range] def Range (f : α → β) : Set β := { y | ∃ x, f x = y }
distill operation Range "range of {f}"
distill operation "image of {f}" (f : α → β) := Range f

/-- What `f` takes into `B` -/
@[distill_name preimage] def Preimage (f : α → β) (B : Set β) : Set α := { x | f x ∈ B }
distill latex (Preimage f B) "#f^{-1}(#B)"
distill operation "preimage of {B}[ under {f}]" (f : α → β) (B : Set β) := Preimage f B

distill noun Function.Injective "injection"
distill noun Function.Surjective "surjection"

/-- `f` is injective and surjective. -/
@[distill_name bijective] def Bijective (f : α → β) : Prop := Function.Injective f ∧ Function.Surjective f
distill adjective Bijective "bijective"
distill noun Bijective "bijection"

/-- What is not in `A` -/
@[distill_name complement] def Compl (A : Set α) : Set α := { x | x ∉ A }
@[inherit_doc] scoped notation:max A:max "ᶜ" => Compl A
distill latex (Compl A) "#A^{c}"
distill operation Compl "complement of {A}"

/-- `A` and `B` have no element in common. -/
@[distill_name disjoint] def Disjoint (A B : Set α) : Prop := A ∩ B = ∅
distill phrase "{A} and {B} are disjoint" (A B : Set α) := Disjoint A B
distill adjective "disjoint from {B}" (A B : Set α) := Disjoint A B

distill adjective "empty" (A : Set α) := A = ∅
distill adjective "nonempty" (A : Set α) := ∃ x, x ∈ A

/-! ## Relations -/

/-- `x R x` for all `x` -/
@[distill_name reflexive] def Reflexive (R : α → α → Prop) : Prop := ∀ x, R x x
distill adjective Reflexive "reflexive"

/-- If `x R y`, then `y R x`. -/
@[distill_name symmetric] def Symmetric (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x
distill adjective Symmetric "symmetric"

/-- If `x R y` and `y R z`, then `x R z`. -/
@[distill_name transitive] def Transitive (R : α → α → Prop) : Prop := ∀ x y z, R x y → R y z → R x z
distill adjective Transitive "transitive"

/-- If `x R y` and `y R x`, then `x = y`. -/
@[distill_name antisymmetric] def Antisymmetric (R : α → α → Prop) : Prop := ∀ x y, R x y → R y x → x = y
distill adjective Antisymmetric "antisymmetric"

end Distill
