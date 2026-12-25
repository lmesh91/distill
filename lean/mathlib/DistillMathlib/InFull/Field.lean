import Distill.Engine
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Ext

/-!
# A field, in full

Mathlib says that a field is a commutative ring that is also a division ring, and behind that are twenty more classes, with parts such as
`nnqsmul` that are only for Lean. A textbook has a set, two operations, two elements and ten laws. `field_in_full` proves that this is the
same, so this text is what a reader sees who asks what a field is.

Three things have to be shown. A field of Mathlib has all of the laws. A set with the laws is a field of Mathlib: the text only says that there
are inverses, so they are chosen, and `0⁻¹ = 0` is Mathlib's convention. And there is only one such field for these operations. If there were
two, `Field` would say something that the text leaves out.
-/

namespace DistillMathlib

open Distill Distill.English

universe u

@[distill_signature IsTextbookField [Add K] [Mul K] [Zero K] [One K] {distinct add_assoc add_comm add_zero exists_neg mul_assoc mul_comm mul_one exists_inv mul_add}]
distill def textbook field
  A textbook field is a set K with binary operations + and * and distinct elements 0 and 1 such that for all a, b, c ∈ K:
  Addition.
  - (a + b) + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a.
  - There exists b ∈ K such that a + b = 0.
  Multiplication.
  - (a * b) * c = a * (b * c).
  - a * b = b * a.
  - a * 1 = a.
  - If a ≠ 0, then there exists b ∈ K such that a * b = 1.
  Distributivity.
  - a * (b + c) = a * b + a * c.

open Classical in
@[implicit_reducible] noncomputable def IsTextbookField.commRing {K : Type u} [Add K] [Mul K] [Zero K] [One K] (h : IsTextbookField K) : CommRing K :=
  have zero_mul : ∀ a : K, 0 * a = 0 := fun a => by
    obtain ⟨b, hb⟩ := h.exists_neg (a * 0)
    have e : a * 0 + a * 0 = a * 0 := by rw [← h.mul_add, h.add_zero]
    calc 0 * a = a * 0 := h.mul_comm _ _
      _ = a * 0 + (a * 0 + b) := by rw [hb, h.add_zero]
      _ = a * 0 + b := by rw [← h.add_assoc, e]
      _ = 0 := hb
  { add_assoc := h.add_assoc, add_comm := h.add_comm, add_zero := h.add_zero, zero_add := fun a => (h.add_comm _ _).trans (h.add_zero a)
    mul_assoc := h.mul_assoc, mul_comm := h.mul_comm, mul_one := h.mul_one, one_mul := fun a => (h.mul_comm _ _).trans (h.mul_one a)
    left_distrib := h.mul_add
    right_distrib := fun a b c => by rw [h.mul_comm, h.mul_add, h.mul_comm c, h.mul_comm c]
    zero_mul := zero_mul
    mul_zero := fun a => (h.mul_comm _ _).trans (zero_mul a)
    neg := fun a => choose (h.exists_neg a)
    neg_add_cancel := fun a => (h.add_comm _ _).trans (choose_spec (h.exists_neg a))
    nsmul := nsmulRec
    zsmul := @zsmulRec K ⟨0⟩ ⟨(· + ·)⟩ ⟨fun a => choose (h.exists_neg a)⟩ nsmulRec }

open Classical in
@[implicit_reducible] noncomputable def IsTextbookField.field {K : Type u} [a : Add K] [m : Mul K] [z : Zero K] [o : One K] (h : IsTextbookField K) : Field K :=
  { h.commRing with
    inv := fun a => if e : a = 0 then 0 else choose (h.exists_inv a e)
    exists_pair_ne := ⟨0, 1, h.distinct⟩
    mul_inv_cancel := fun a e => by
      show a * (if e : a = 0 then 0 else choose (h.exists_inv a e)) = 1
      exact (congrArg (a * ·) (dite_eq_right e)).trans (choose_spec (h.exists_inv a e))
    inv_zero := dite_eq_left rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

private theorem inv_eq (K : Type u) (F G : Field K) (h : F.toCommRing = G.toCommRing) : F.toInv = G.toInv := by
  have hz : F.toZero = G.toZero := by rw [show F.toZero = F.toCommRing.toZero from rfl, h]
  have ho : F.toOne = G.toOne := by rw [show F.toOne = F.toCommRing.toOne from rfl, h]
  have hm : F.toMul = G.toMul := by rw [show F.toMul = F.toCommRing.toMul from rfl, h]
  have : ∀ a, F.inv a = G.inv a := fun a => by
    by_cases e : a = F.zero
    · have e' : a = G.zero := e.trans (congrArg (·.zero) hz)
      exact ((congrArg F.inv e).trans F.inv_zero).trans ((congrArg (·.zero) hz).trans ((congrArg G.inv e').trans G.inv_zero).symm)
    · have e' : a ≠ G.zero := fun x => e (x.trans (congrArg (·.zero) hz).symm)
      have h1 : F.mul a (F.inv a) = F.one := F.mul_inv_cancel a e
      have h2 : F.mul a (G.inv a) = F.one := by
        have : G.mul a (G.inv a) = G.one := G.mul_inv_cancel a e'
        rw [show F.mul = G.mul from congrArg (·.mul) hm, this]; exact (congrArg (·.one) ho).symm
      exact @mul_left_cancel₀ K F.toMul F.toZero _ a (F.inv a) (G.inv a) e (h1.trans h2.symm)
  cases hF : F.toInv; cases hG : G.toInv
  congr 1; funext a
  have := this a
  rwa [show F.inv = _ from congrArg (·.inv) hF, show G.inv = _ from congrArg (·.inv) hG] at this

/-- Two of Mathlib's fields with the same addition and multiplication are the same: 0, 1, −a and a⁻¹ are determined, and everything else is
computed from them. -/
theorem field_determined (K : Type u) (F G : Field K) (ha : F.toAdd = G.toAdd) (hm : F.toMul = G.toMul) : F = G := by
  have hr : F.toCommRing = G.toCommRing :=
    CommRing.ext (congrArg (fun i : Add K => @HAdd.hAdd K K K ⟨i.add⟩) ha) (congrArg (fun i : Mul K => @HMul.hMul K K K ⟨i.mul⟩) hm)
  have hi := inv_eq K F G hr
  have hd : F.toDivisionRing.toDivInvMonoid = G.toDivisionRing.toDivInvMonoid := DivInvMonoid.ext
    (congrArg (fun i : Mul K => @HMul.hMul K K K ⟨i.mul⟩) hm) (congrArg (·.inv) hi)
  have h1 : F.toDiv = G.toDiv := congrArg (fun D : DivInvMonoid K => D.toDiv) hd
  have h2 : F.toZPow = G.toZPow := congrArg (fun D : DivInvMonoid K => D.toZPow) hd
  obtain @⟨R, i, d, z, p1, p2, p3, p4, n, q, r, p5, p6, p7, s, p8, p9, t, p10⟩ := F
  obtain @⟨R', i', d', z', p1', p2', p3', p4', n', q', r', p5', p6', p7', s', p8', p9', t', p10'⟩ := G
  cases hr; cases hi; cases h1; cases h2
  have : q = q' := by cases q; cases q'; congr 1; funext x; exact (p7 x).trans (p7' x).symm
  cases this
  have : r = r' := by cases r; cases r'; congr 1; funext x; exact (p9 x).trans (p9' x).symm
  cases this
  have : s = s' := by funext x y; exact (p8 x y).trans (p8' x y).symm
  cases this
  have : t = t' := by funext x y; exact (p10 x y).trans (p10' x y).symm
  cases this
  rfl

/-- The laws of the text describe exactly the sets that Mathlib's `Field` is about, and Mathlib's structure has nothing more to say about them. -/
theorem field_in_full (K : Type u) [a : Add K] [m : Mul K] [z : Zero K] [o : One K] :
    InFull (IsTextbookField K) (fun F : Field K => F.toAdd = a ∧ F.toMul = m ∧ F.toZero = z ∧ F.toOne = o) where
  describes := by
    constructor
    · exact fun h => ⟨h.field, rfl, rfl, rfl, rfl⟩
    · rintro ⟨F, rfl, rfl, rfl, rfl⟩
      exact {
        distinct := zero_ne_one, add_assoc := add_assoc, add_comm := add_comm, add_zero := add_zero
        exists_neg := fun a => ⟨-a, add_neg_cancel a⟩, mul_assoc := mul_assoc, mul_comm := mul_comm, mul_one := mul_one
        exists_inv := fun a h => ⟨a⁻¹, mul_inv_cancel₀ h⟩, mul_add := mul_add }
  determines := by
    rintro F G ⟨rfl, rfl, _, _⟩ ⟨ha, hm, _, _⟩
    exact field_determined K F G ha.symm hm.symm

distill_in_full field_in_full

end DistillMathlib
