import Distill.Core.Determined

/-!
# What a class says, and what follows from it

Each class here has a part that looks as if the rest determined it. In all but the first few that is wrong, and a reader who is not told
of the part would be told of another class. Everything that `Core/Determined.lean` asks has a class here for which the answer would be wrong
without the question.
-/

namespace Distill.Tests.Determined

open Lean Elab Command Distill.Core

universe u

/-! ## Something is determined -/

class Semi (M : Type u) extends Mul M where
  assoc : ∀ a b c : M, (a * b) * c = a * (b * c)
class Unital (M : Type u) extends Mul M, One M where
  one_mul : ∀ a : M, 1 * a = a
class Mon (M : Type u) extends Semi M, Unital M where
  npow : Nat → M → M := fun n a => Nat.rec 1 (fun _ b => b * a) n
  npow_zero : ∀ a : M, npow 0 a = 1 := by intros; rfl
  npow_succ : ∀ (n : Nat) (a : M), npow (n + 1) a = npow n a * a := by intros; rfl
class Grp (G : Type u) extends Mon G, Inv G, Div G where
  inv_mul : ∀ a : G, a⁻¹ * a = 1
  div := fun a b => a * b⁻¹
  div_eq : ∀ a b : G, a / b = a * b⁻¹ := by intros; rfl
  zpow : Int → G → G := fun n a => match n with | .ofNat n => npow n a | .negSucc n => (npow (n + 1) a)⁻¹
  zpow_nat : ∀ (n : Nat) (a : G), zpow (Int.ofNat n) a = npow n a := by intros; rfl
  zpow_neg : ∀ (n : Nat) (a : G), zpow (Int.negSucc n) a = (npow (n + 1) a)⁻¹ := by intros; rfl

/-- One of two laws is enough, but the other one is said, and it is about the powers. So they are said, too. -/
class TwoPowers (M : Type u) extends Unital M where
  npow : Nat → M → M := fun n a => Nat.rec 1 (fun _ b => b * a) n
  npow_zero : ∀ a : M, npow 0 a = 1 := by intros; rfl
  npow_succ : ∀ (n : Nat) (a : M), npow (n + 1) a = npow n a * a := by intros; rfl
  also : ∀ (n : Nat) (a : M), npow (n + 1) a = npow n a * a := by intros; rfl
/-- It can be decided in only one way. -/
class Decided (M : Type u) extends LE M where
  refl : ∀ a : M, a ≤ a
  dec : ∀ a b : M, Decidable (a ≤ b)
  least : M → M → M := fun a b => if a ≤ b then a else b
  least_eq : ∀ a b : M, least a b = if a ≤ b then a else b := by intros; rfl
/-- By something that is determined itself, and stands below it -/
class InTwoSteps (M : Type u) extends Unital M where
  g : M → M := fun a => a * a * a
  f : M → M := fun a => a * a
  g_eq : ∀ a : M, g a = f a * a := by intros; rfl
  f_eq : ∀ a : M, f a = a * a := by intros; rfl
/-- The integers in three steps -/
class ByInt (M : Type u) extends Unital M where
  f : Int → M
  f_zero : f 0 = 1 := by intros; rfl
  f_succ : ∀ n : Nat, f (Int.ofNat (n + 1)) = f (Int.ofNat n) * 1 := by intros; rfl
  f_neg : ∀ n : Nat, f (Int.negSucc n) = f (Int.ofNat (n + 1)) := by intros; rfl

/-- A property -/
class ByIff (M : Type u) extends Unital M where
  P : M → Prop := fun a => a * a = a
  P_iff : ∀ a : M, P a ↔ a * a = a := by intros; rfl

/-! ## Classes in which something is not determined, although it looks so -/

/-- Nothing says what `f` is of a successor. -/
class OnlyZero (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  f : Nat → M → M
  f_zero : ∀ a : M, f 0 a = 1 := by intros; rfl
/-- `f` by itself -/
class Circular (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  f : Nat → M → M
  f_zero : ∀ a : M, f 0 a = 1 := by intros; rfl
  f_succ : ∀ (n : Nat) (a : M), f (n + 1) a = f (n + 1) a := by intros; rfl
/-- Each by the other -/
class Mutual (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : M → M
  g : M → M
  f_eq : ∀ a : M, f a = g a := by intros; rfl
  g_eq : ∀ a : M, g a = f a := by intros; rfl
/-- Only for some -/
class Conditional (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  f : M → M
  f_eq : ∀ a : M, a ≠ 1 → f a = a := by intros; rfl
/-- Only on the diagonal -/
class Diagonal (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : M → M → M
  f_eq : ∀ a : M, f a a = a := by intros; rfl
/-- An author has to prove the law, so it says something. -/
class Said (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : M → M
  f_eq : ∀ a : M, f a = a * a
/-- An integer below zero -/
class NoNegative (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  f : Int → M
  f_nat : ∀ n : Nat, f (Int.ofNat n) = 1 := by intros; rfl
/-- The element is said, although it is only one. -/
class Marked (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  mark : M


/-- `f` on both sides, but by a name that hides it -/
def apply {M : Type u} (f : M → M) (a : M) : M := f a
class ByName (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : M → M
  f_eq : ∀ a : M, f a = apply f a := by intros; rfl
class HasNeg (M : Type u) extends Add M, Neg M where
  c : ∀ a b : M, a + b = b + a
/-- The definition is about the structure, and nobody can see that it is about the negation. -/
def opposite {M : Type u} [HasNeg M] (a : M) : M := -a
class ByDefinition (M : Type u) extends HasNeg M where
  neg := fun a => a
  neg_eq : ∀ a : M, -a = opposite a := by intros; rfl
/-- Another law about `f` says that everything is a square root of 1. -/
class AnotherLaw (M : Type u) extends Unital M where
  f : M → M := fun a => a * a
  f_eq : ∀ a : M, f a = a * a := by intros; rfl
  f_one : ∀ a : M, f a = 1 := by intros; rfl
/-- The same with a power: one of the laws says that a * (a * a) = (a * a) * a. -/
class FromBothSides (M : Type u) extends Unital M where
  npow : Nat → M → M := fun n a => Nat.rec 1 (fun _ b => b * a) n
  npow_zero : ∀ a : M, npow 0 a = 1 := by intros; rfl
  npow_succ : ∀ (n : Nat) (a : M), npow (n + 1) a = npow n a * a := by intros; rfl
  npow_succ' : ∀ (n : Nat) (a : M), npow (n + 1) a = a * npow n a := by intros; rfl
/-- What is left out is used by a law that is said. -/
class Used (M : Type u) extends Unital M where
  f : M → M := fun a => a * a
  f_eq : ∀ a : M, f a = a * a := by intros; rfl
  law : ∀ a : M, f a = a → a = 1
/-- What is left out is used by something that is not a law. -/
class UsedByData (M : Type u) extends Unital M where
  f : M → M := fun a => a * a
  f_eq : ∀ a : M, f a = a * a := by intros; rfl
  root : { a : M // f a = 1 }
/-- There is at most one, but whether there is one says something. -/
class OnlyOne (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  h : PLift (∀ a : M, a * a = a)
/-- The value at 0 by the value at 1, and that one by the value at 0 -/
class ZeroByOne (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : Nat → M
  f_zero : f 0 = f 1 := by intros; rfl
  f_succ : ∀ n : Nat, f (n + 1) = f n * f n := by intros; rfl
/-- The other argument is not just anything. -/
class OnlyAtZero (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  f : Nat → Nat → M
  f_zero : f 0 0 = 1 := by intros; rfl
  f_succ : ∀ n : Nat, f (n + 1) 0 = f n 0 := by intros; rfl
/-- The recursion goes up. -/
class GoesUp (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  f : Nat → M
  f_zero : f 0 = 1 := by intros; rfl
  f_succ : ∀ n : Nat, f (n + 1) = f (n + 1 + 1) := by intros; rfl
/-- A smaller argument, but only in the function that is applied to it -/
class Nested (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : Nat → Nat → Nat
  f_zero : ∀ m : Nat, f 0 m = m := by intros; rfl
  f_succ : ∀ n m : Nat, f (n + 1) m = f n (f (n + 1) m) := by intros; rfl
/-- For every number at once -/
class AllAtOnce (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  P : Nat → Prop
  P_zero : P 0 ↔ True := by intros; rfl
  P_succ : ∀ n : Nat, P (n + 1) ↔ ∀ m : Nat, P m := by intros; rfl
/-- The integers without 0 -/
class WithoutZero (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : Int → M
  f_succ : ∀ n : Nat, f (Int.ofNat (n + 1)) = f (Int.ofNat n) := by intros; rfl
  f_neg : ∀ n : Nat, f (Int.negSucc n) = f (Int.ofNat (n + 1)) := by intros; rfl
/-- Each natural number by itself, and only the others by these -/
class NaturalByItself (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : Int → M
  f_nat : ∀ n : Nat, f (Int.ofNat n) = f (Int.ofNat n) := by intros; rfl
  f_neg : ∀ n : Nat, f (Int.negSucc n) = f (Int.ofNat (n + 1)) := by intros; rfl
/-- A negative number by a negative one -/
class NegativeByNegative (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  f : Int → M
  f_nat : ∀ n : Nat, f (Int.ofNat n) = 1 := by intros; rfl
  f_neg : ∀ n : Nat, f (Int.negSucc n) = f (Int.negSucc (n + 1)) := by intros; rfl
/-- Only at the elements that have a square root -/
class AtSquares (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : M → M
  f_eq : ∀ a : M, f (a * a) = a := by intros; rfl
/-- The law has an assumption that it does not name. -/
class WithAssumption (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : M → M
  f_eq : ∀ a : M, (∀ b : M, a = b) → f a = a := by intros; rfl
/-- Nothing is said about the predicate, only that it follows. -/
class OnlyImplied (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  P : M → Prop
  P_of : ∀ a : M, P a → a * a = a := by intros; rfl

/-- Two arguments, and the second letter is only there to be counted. -/
class SameTwice (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : M → M → M
  f_eq : ∀ a _b : M, f a a = a := by intros; rfl
/-- Only at 1 -/
class OnlyAtOne (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  f : M → M
  f_eq : ∀ _a : M, f 1 = 1 := by intros; rfl
/-- By its value at a number that the class gives -/
class AtGiven (M : Type u) extends Mul M, One M where
  c : ∀ a b : M, a * b = b * a
  k : Nat
  f : Nat → M
  f_zero : f 0 = 1 := by intros; rfl
  f_succ : ∀ n : Nat, f (n + 1) = f k := by intros; rfl
/-- By itself, in the open -/
class ByItself (M : Type u) extends Mul M where
  c : ∀ a b : M, a * b = b * a
  f : M → M
  f_eq : ∀ a : M, f a = f a * a := by intros; rfl
/-- A law needs `g`, and what says what `g` is needs `f`. -/
class UsedInTwoSteps (M : Type u) extends InTwoSteps M where
  law : ∀ a : M, g a = 1

/-! ## What is left out -/

private def computedIn (name : Name) : TermElabM (Array Name) := do
  Meta.forallBoundedTelescope (← getConstInfo name).type (some 1) fun xs _ => do
    Meta.withLocalDecl `self .instImplicit (← Meta.mkAppM name xs) fun self => do
      return (← determinedBy self).computed.map (·.name)

private def powers := #[`npow, `npow_zero, `npow_succ]

run_cmd liftTermElabM do
  let mut wrong := #[]
  for (name, expected) in [(``Mon, powers), (``Grp, powers ++ #[`div, `div_eq, `zpow, `zpow_nat, `zpow_neg]), (``Decided, #[`dec, `least, `least_eq]),
      (``InTwoSteps, #[`f, `f_eq, `g, `g_eq]), (``ByIff, #[`P, `P_iff]), (``ByInt, #[`f, `f_zero, `f_succ, `f_neg])] ++
      ([``TwoPowers, ``OnlyZero, ``Circular, ``Mutual, ``Conditional, ``Diagonal, ``Said, ``NoNegative, ``Marked, ``ByName, ``ByDefinition, ``AnotherLaw,
        ``FromBothSides, ``Used, ``UsedByData, ``OnlyOne, ``ZeroByOne, ``OnlyAtZero, ``GoesUp, ``Nested, ``AllAtOnce, ``WithoutZero, ``NaturalByItself,
        ``NegativeByNegative, ``AtSquares, ``WithAssumption, ``OnlyImplied, ``SameTwice, ``OnlyAtOne, ``AtGiven,
        ``ByItself, ``UsedInTwoSteps].map (·, #[])) do
    let found ← computedIn name
    unless found.qsort Name.lt == expected.qsort Name.lt do wrong := wrong.push s!"{name}: {found} instead of {expected}"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

end Distill.Tests.Determined
