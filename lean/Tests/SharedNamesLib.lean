import Distill

/-! A library that uses a name twice: here for a property of sets. See `Tests.SharedNames`. -/

namespace Distill.Tests.SharedNames

/-- A set of numbers is bounded if some number is at least all of its elements. -/
@[distill_name bounded]
def BoundedSet (A : Set Nat) : Prop := ∃ b, ∀ x, x ∈ A → x ≤ b

@[distill_name collection]
def SetCollection (α : Type) : Type := Set (Set α)

end Distill.Tests.SharedNames
