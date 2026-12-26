import Distill
import DistillMathlib

/-! Both libraries have sets. In a file that means Mathlib's, braces in a sentence are Mathlib's sets, too. -/

open Set Function
open scoped Distill Distill.English
variable {α : Type*}

distill theorem of a relation
  Let R be a relation on α.
  Let a and b be elements of α.
  Then {x | R a x} = {x | R b x}.
proof
  Proof omitted.
example : ∀ {α : Type _} (R : α → α → Prop) (a b : α), Set.ofPred (fun x => R a x) = Set.ofPred (fun x => R b x) := @of_a_relation

distill theorem of numbers
  Let n be an integer.
  Then {x ∈ ℤ | x > n} = {x | x > n}.
proof
  Proof omitted.
example : ∀ n : ℤ, Set.ofPred (fun x : ℤ => x > n) = Set.ofPred (fun x : ℤ => x > n) := of_numbers

distill theorem of values
  Then {2k | k ∈ ℤ} = {2k | k ∈ ℤ}.
proof
  Proof omitted.
example : Set.ofPred (fun y : ℤ => ∃ k : ℤ, y = 2 * k) = Set.ofPred (fun y : ℤ => ∃ k : ℤ, y = 2 * k) := of_values
