import Lean

/-!
# A number of no kind

When nothing says what kind of number `x` is, as in "Then x ≥ 0", Lean takes a natural number. The theorem is
another one if `x` was meant to be an integer, so the author has to know. To find out which objects this
happened to, a statement is read once more with this type in the place of that choice. Whatever has it then was
not determined by anything that the author wrote. It is not used anywhere else, and nothing is proved about it.
-/

namespace Distill.Core

/-- What a number is when nothing says what kind it is. -/
structure SomeNumber where
  private value : Int
  deriving Inhabited, DecidableEq

namespace SomeNumber

instance ofNat (n : Nat) : OfNat SomeNumber n := ⟨⟨n⟩⟩
instance : Add SomeNumber := ⟨fun a b => ⟨a.value + b.value⟩⟩
instance : Sub SomeNumber := ⟨fun a b => ⟨a.value - b.value⟩⟩
instance : Mul SomeNumber := ⟨fun a b => ⟨a.value * b.value⟩⟩
instance : Div SomeNumber := ⟨fun a b => ⟨a.value / b.value⟩⟩
instance : Mod SomeNumber := ⟨fun a b => ⟨a.value % b.value⟩⟩
instance : Neg SomeNumber := ⟨fun a => ⟨-a.value⟩⟩
instance : Pow SomeNumber Nat := ⟨fun a n => ⟨a.value ^ n⟩⟩
instance : LE SomeNumber := ⟨fun a b => a.value ≤ b.value⟩
instance : LT SomeNumber := ⟨fun a b => a.value < b.value⟩
instance : Dvd SomeNumber := ⟨fun a b => a.value ∣ b.value⟩
instance : Max SomeNumber := ⟨fun a _ => a⟩
instance : Min SomeNumber := ⟨fun a _ => a⟩

end SomeNumber

open Lean Meta in
/-- Do something with `SomeNumber` wherever Lean would choose a kind of number by itself. -/
def withSomeNumber [Monad m] [MonadEnv m] [MonadFinally m] (act : m α) : m α := withoutModifyingEnv do
  modifyEnv (defaultInstanceExtension.addEntry ·
    { className := ``OfNat, instanceName := ``SomeNumber.ofNat, priority := 100000 })
  act

end Distill.Core
