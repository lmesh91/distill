import Tests.Reasons

/-!
# What a library's definition is, in full

A field that is built as Mathlib builds one, on a small scale: from other classes, with a field that is only for Lean. A reader who asks
what it is sees what a professor writes, and only because there is a proof that it is the same.
-/

namespace Distill.Tests.InFull

open Lean Elab Command Distill Distill.Core Distill.English

universe u

class Monoid (M : Type u) extends Mul M, One M where
  mul_assoc : ∀ a b c : M, (a * b) * c = a * (b * c)
  one_mul : ∀ a : M, 1 * a = a
  mul_one : ∀ a : M, a * 1 = a
  /-- Only for Lean: powers, which could be computed in another way -/
  npow : Nat → M → M
  npow_zero : ∀ a : M, npow 0 a = 1
  npow_succ : ∀ (n : Nat) (a : M), npow (n + 1) a = npow n a * a

class CommMonoid (M : Type u) extends Monoid M where
  mul_comm : ∀ a b : M, a * b = b * a

attribute [distill_name commutative monoid] CommMonoid

@[distill_signature IsTextbookMonoid [Mul M] [One M] {assoc one_mul comm}]
distill def textbook monoid
  A textbook monoid is a set M with a binary operation * and an element 1 such that for all a, b, c ∈ M:
  - (a * b) * c = a * (b * c).
  - 1 * a = a.
  - a * b = b * a.

private def power {M : Type u} [Mul M] [One M] : Nat → M → M
  | 0, _ => 1
  | n + 1, a => power n a * a

theorem commMonoid_in_full (M : Type u) [Mul M] [One M] :
    InFull (IsTextbookMonoid M) (fun m : CommMonoid M => m.toMul = ‹Mul M› ∧ m.toOne = ‹One M›) where
  describes := by
    constructor
    · intro h
      exact ⟨{ mul_assoc := h.assoc, one_mul := h.one_mul, mul_one := fun a => (h.comm a 1).trans (h.one_mul a), npow := power
               npow_zero := fun _ => rfl, npow_succ := fun _ _ => rfl, mul_comm := h.comm }, rfl, rfl⟩
    · rintro ⟨m, rfl, rfl⟩
      exact { assoc := m.mul_assoc, one_mul := m.one_mul, comm := m.mul_comm }
  determines := by
    rintro @⟨@⟨m, o, a1, a2, a3, p, p0, p1⟩, a4⟩ @⟨@⟨m', o', b1, b2, b3, q, q0, q1⟩, b4⟩ ⟨rfl, rfl⟩ ⟨h, k⟩
    cases h; cases k
    have : p = q := by
      funext n a
      induction n with
      | zero => exact (p0 a).trans (q0 a).symm
      | succ n ih => rw [p1, q1, ih]
    cases this; rfl

distill_in_full commMonoid_in_full

private def text (t : RichText) : String := String.join <| t.toList.map fun | .text s | .code s | .math s _ => s | _ => "?"

run_cmd do
  let e ← liftTermElabM (explain .definition "commutative monoid" ``CommMonoid)
  let some said := e.meaning?.map text | throwError "nothing is said"
  let expected := "A commutative monoid is a set M with a binary operation * and an element 1 such that for all a, b, c ∈ M:
  - (a * b) * c = a * (b * c).
  - 1 * a = a.
  - a * b = b * a."
  unless said == expected do throwError said
  -- A structure without a definition in English is explained as before.
  let e ← liftTermElabM (explain .definition "monoid" ``Monoid)
  if e.meaning?.any fun t => (text t).startsWith "A monoid is a set" then throwError "{e.meaning?.map text}"

/-! ## What may not be taken for it -/

/-- Only one direction, or only for some sets, or with something that is not said -/
class Marked (M : Type u) extends Mul M, One M where
  mul_assoc : ∀ a b c : M, (a * b) * c = a * (b * c)
  one_mul : ∀ a : M, 1 * a = a
  mul_comm : ∀ a b : M, a * b = b * a
  mark : M

theorem unproved (M : Type u) [Mul M] [One M] :
    InFull (IsTextbookMonoid M) (fun m : Marked M => m.toMul = ‹Mul M› ∧ m.toOne = ‹One M›) := sorry

theorem special (M : Type u) [Mul M] [One M] (h : IsTextbookMonoid M ∧ False) :
    InFull (IsTextbookMonoid M) (fun m : CommMonoid M => m.toMul = ‹Mul M› ∧ m.toOne = ‹One M›) := h.2.elim

theorem incomplete (M : Type u) [Mul M] [One M] (h : False) :
    InFull (IsTextbookMonoid M) (fun m : CommMonoid M => m.toMul = ‹Mul M›) := h.elim

theorem trivial_ (M : Type u) [Mul M] [One M] : InFull (IsTextbookMonoid M ∧ True) (fun m : CommMonoid M => m.toMul = ‹Mul M› ∧ m.toOne = ‹One M›) :=
  let h := commMonoid_in_full M
  ⟨(and_iff_left trivial).trans h.describes, h.determines⟩

#guard_msgs (drop error) in distill_in_full unproved
#guard_msgs (drop error) in distill_in_full special
#guard_msgs (drop error) in distill_in_full incomplete
#guard_msgs (drop error) in distill_in_full trivial_

run_cmd do
  let env ← getEnv
  if (writtenDefinition? env ``Marked).isSome then throwError "'marked' was taken for a commutative monoid"
  unless ((inFullExt.getState env).find? ``CommMonoid).any (·.proof == ``commMonoid_in_full) do throwError "another theorem took its place"

end Distill.Tests.InFull
