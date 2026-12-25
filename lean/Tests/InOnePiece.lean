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
