import Distill.Core.SameTheorem

/-!
# When two theorems say the same

Each pair is compared in both directions. What makes a theorem say less, or nothing, has to be found: that is
what the survey of the corpus and the tests for Mathlib rest on.
-/

open Lean Meta Elab Command Distill.Core

set_option linter.unusedVariables false

def compare (a b : Term) (expected : Bool) : CommandElabM Unit := liftTermElabM do
  let read (t : Term) : TermElabM Expr := do
    let e ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let (a, b) := (← read a, ← read b)
  for (x, y) in [(a, b), (b, a)] do
    unless (← withNewMCtxDepth <| sameTheorem x y) == expected do
      throwError "{x}\nand\n{y}\nare {if expected then "not " else ""}the same"

elab "#same " a:term " | " b:term : command => compare a b true
elab "#different " a:term " | " b:term : command => compare a b false

/-! ## The same -/

#same ∀ n : Nat, 0 ≤ n | ∀ m : Nat, 0 ≤ m
#same ∀ m n : Nat, m < n → m ≤ n | ∀ n m : Nat, m < n → m ≤ n
-- The names change places.
#same ∀ m n : Nat, m < n → m ≤ n | ∀ m n : Nat, n < m → n ≤ m
#same ∀ (P Q : Prop), P ∧ Q → Q | ∀ (P Q : Prop), P → Q → Q
#same ∀ (P Q R : Prop), P → Q → R → P | ∀ (P Q R : Prop), R → P ∧ Q → P
#same ∀ {α : Type} (A B : α → Prop) (x : α), A x → B x → A x | ∀ {β : Type} (x : β) (B A : β → Prop), B x ∧ A x → A x
#same ∀ n : Nat, ∀ h : 0 < n, ∀ i : Fin n, i.val < n | ∀ (k : Nat) (_ : 0 < k) (j : Fin k), j.val < k
#same ∀ (α : Type) [Inhabited α] (x : α), x = x | ∀ (β : Type) [Inhabited β] (y : β), y = y
#different ∀ (α : Type) [Inhabited α] (x : α), x = x | ∀ (β : Type) (y : β), y = y
-- Something that nothing is said of is an object, too, on both sides.
#same ∀ (n _k : Nat), n = n | ∀ (_k n : Nat), n = n

/-! ## Not the same -/

-- An object of a type without any: the second theorem says nothing.
#different ∀ n : Nat, n = n → False | ∀ (n : Nat) (_ : Empty), n = n → False
#different ∀ _n : Nat, False | ∀ (_n : Nat) (_e : Empty), False
#different ∀ n : Nat, False | ∀ (n : Nat) (_ : Fin 0), False
#different ∀ n : Nat, False | ∀ (n : Nat) (_ : { m : Nat // m < m }), False
-- An assumption more, which can be false, and one that is not needed.
#different ∀ n : Nat, 0 < n | ∀ n : Nat, n < 0 → 0 < n
#different ∀ n : Nat, 0 ≤ n | ∀ n : Nat, 0 < n → 0 ≤ n
#different ∀ P : Prop, P → P | ∀ P : Prop, P → P → P
-- An object more that nothing is said of, and one less.
#different ∀ n : Nat, n = n | ∀ n _m : Nat, n = n
#different ∀ a b : Nat, a = b → b = a | ∀ a : Nat, a = a → a = a
-- Two objects are not one.
#different ∀ a b : Nat, a + b = b + a | ∀ a : Nat, a + a = a + a
-- Another type.
#different ∀ n : Nat, n = n | ∀ n : Int, n = n
#different ∀ (α : Type) (A : α → Prop) (x : α), A x → A x | ∀ (α β : Type) (A : α → Prop) (x : α), A x → A x
#different ∀ n : Nat, ∀ _i : Fin n, 0 < n | ∀ n : Nat, ∀ _i : Fin (n + 1), 0 < n
-- Another assumption or conclusion about the same objects.
#different ∀ m n : Nat, m < n → m ≤ n | ∀ m n : Nat, m < n → n ≤ m
#different ∀ (P Q : Prop), P ∨ Q → Q | ∀ (P Q : Prop), P → Q → Q
-- One of two objects of the same name is hidden by the other.
#different ∀ n : Nat, n = 0 → ∀ n : Nat, n = n | ∀ n : Nat, ∀ m : Nat, m = 0 → m = m
#same ∀ n : Nat, n = 0 → ∀ n : Nat, n = n | ∀ m : Nat, ∀ n : Nat, m = 0 → n = n
-- An assumption that a type depends on.
#different ∀ n : Nat, ∀ h : 0 < n, (⟨0, h⟩ : Fin n).val = 0 | ∀ n : Nat, ∀ h : 1 < n, (⟨0, Nat.lt_of_succ_lt h⟩ : Fin n).val = 0
