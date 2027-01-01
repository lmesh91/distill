import Distill

/-! Another library, which uses the same names for a property of functions, and for lists. -/

namespace Distill.Tests.SharedNames

/-- A function is bounded if some number is at least all of its values. -/
@[distill_name bounded]
def BoundedFunction (f : Nat → Nat) : Prop := ∃ b, ∀ n, f n ≤ b

@[distill_name collection]
def ListCollection (α : Type) : Type := List α

end Distill.Tests.SharedNames
