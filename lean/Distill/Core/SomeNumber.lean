import Lean

/-!
# A number of no kind

When nothing says what kind of number `x` is, as in "Then x ≥ 0", Lean takes a natural number, for `-x` an integer,
and for `x = 0.5` a number with limited precision. The theorem is another one if `x` was meant to be something else, so the author has to know. To find out which objects this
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
instance neg : Neg SomeNumber := ⟨fun a => ⟨-a.value⟩⟩
instance : Inv SomeNumber := ⟨fun a => a⟩
instance : Pow SomeNumber Nat := ⟨fun a n => ⟨a.value ^ n⟩⟩
instance : LE SomeNumber := ⟨fun a b => a.value ≤ b.value⟩
instance : LT SomeNumber := ⟨fun a b => a.value < b.value⟩
instance : Dvd SomeNumber := ⟨fun a b => a.value ∣ b.value⟩
instance : Max SomeNumber := ⟨fun a _ => a⟩
instance : Min SomeNumber := ⟨fun a _ => a⟩

/-- Nobody has to say that the 2 in `x ^ 2` is a natural number. -/
instance [Pow α Nat] : Pow α SomeNumber := ⟨fun a n => a ^ n.value.toNat⟩
instance ofScientific : OfScientific SomeNumber := ⟨fun m _ _ => ⟨m⟩⟩

end SomeNumber

/-- What Lean takes if it has to choose a kind of number, and what that is called. -/
def guessedNumbers : List (Lean.Name × String) :=
  [(``Nat, "natural numbers"), (``Int, "integers"), (``Float, "floating-point numbers")]

/-- Whether the choice could have been made somewhere in `e`. -/
def mentionsGuessed (e : Lean.Expr) : Bool :=
  (e.find? fun | .const c _ => guessedNumbers.any (·.1 == c) | _ => false).isSome

open Lean Meta in
/-- Do something with `SomeNumber` wherever Lean would choose a kind of number by itself. It is chosen exactly when Lean would do that, and
not earlier: in `{n, 1}` with an integer `n`, that these are elements of one set comes first, and then the 1 is an integer.

What is read here is not what the author has said, so nothing of it is recorded for an editor. -/
def withSomeNumber [Monad m] [MonadEnv m] [MonadFinally m] [Elab.MonadInfoTree m] (act : m α) : m α :=
    withoutModifyingEnv <| Elab.withEnableInfoTree false do
  for (className, instanceName) in [(``OfNat, ``SomeNumber.ofNat), (``Neg, ``SomeNumber.neg),
      (``OfScientific, ``SomeNumber.ofScientific)] do
    modifyEnv fun env =>
      let known := (defaultInstanceExtension.getState env).defaultInstances.getD className []
      let priority := known.foldl (init := 0) fun most (_, p) => max most p
      defaultInstanceExtension.addEntry env { className, instanceName, priority := priority + 1 }
  act

end Distill.Core
