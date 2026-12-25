import Tests.Reasons

/-!
# A class that is spread over several, in one piece

Libraries build a group from half a dozen classes, and give it powers that Lean can compute. A reader sees one definition that says
everything, and what it leaves out has to follow from what it says. Mathlib's own classes are in `DistillMathlibTests/InFull.lean`.
-/

namespace Distill.Tests.InOnePiece

open Lean Elab Command Distill Distill.Core Distill.Informalize

universe u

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

private def computedIn (name : Name) : TermElabM (Array Name) := do
  let info ← getConstInfo name
  Meta.forallBoundedTelescope info.type (some 1) fun xs _ => do
    Meta.withLocalDecl `self .instImplicit (← Meta.mkAppM name xs) fun self => do
      return (← determinedBy (← partsOf self)).computed.map (·.name)

run_cmd do
  let mut wrong := #[]
  for (name, expected) in [(``Mon, #[`npow, `npow_zero, `npow_succ]), (``Grp, #[`npow, `npow_zero, `npow_succ, `div, `div_eq, `zpow, `zpow_nat, `zpow_neg])] do
    let found ← liftTermElabM (computedIn name)
    unless found.toList.mergeSort (toString · ≤ toString ·) == expected.toList.mergeSort (toString · ≤ toString ·) do wrong := wrong.push s!"{name}: {found}"
  for name in [``OnlyZero, ``Circular, ``Mutual, ``Conditional, ``Diagonal, ``Said, ``NoNegative, ``Marked] do
    let found ← liftTermElabM (computedIn name)
    unless found.isEmpty do wrong := wrong.push s!"{name} does not determine {found}"
    if (← liftTermElabM (sayInFull? name)).isSome then wrong := wrong.push s!"{name} is said without a part of it"
  unless wrong.isEmpty do throwError ("\n".intercalate wrong.toList)

/-! ## What is said is checked -/

attribute [distill_name monoid] Mon
attribute [distill_name group] Grp

run_cmd do
  let ctx : ContextInfo := { env := ← getEnv, fileMap := default, ngen := {}, options := {}, currNamespace := ← getCurrNamespace }
  let some (said, header, computed) ← sayAgainInFull? ctx ``Grp | throwError "a group is not said in one piece"
  let text := "\n".intercalate (said.lines.toList.map (·.2.source))
  unless text == "A group is a set G with a binary operation *, an element 1, and a unary operation ⁻¹ such that for all a, b, c ∈ G:
- (a * b) * c = a * (b * c).
- 1 * a = a.
- a⁻¹ * a = 1." do throwError text
  -- It is only for reading: this text would make another declaration.
  unless header matches .same .. do throwError "the text cannot take the place of the class"
  unless computed.size == 3 do throwError "{computed}"
  let whole := "distill def group\n  " ++ (text.replace "\n" "\n  ")
  let mut wrong := #[]
  for (what, from_, to) in [("a law is missing", "\n  - 1 * a = a.", ""), ("another law", "a⁻¹ * a = 1", "a * a⁻¹ = 1"), ("one law more", "- 1 * a = a.", "- 1 * a = a.\n  - a * b = b * a."),
      ("an operation is missing", ", and a unary operation ⁻¹", ""), ("one operation more", "a binary operation *", "binary operations * and +"),
      ("another operation", "a binary operation *", "a binary operation +"), ("a law about something else", "1 * a = a", "1 = a")] do
    let text := whole.replace from_ to
    if text == whole then wrong := wrong.push s!"nothing was changed: {what}"
    if (← English.readDescriptionAgain ctx ``Grp text).isSome then wrong := wrong.push s!"{what}, and it is taken for a group:\n{text}"
  unless wrong.isEmpty do throwError ("\n\n".intercalate wrong.toList)

end Distill.Tests.InOnePiece
