import Distill
open Distill Distill.Set Distill.English

/-! Proofs in English, as students write them. -/

notation "ℤ" => Int

distill def threefold
  Let n be an integer.
  We say that n is threefold if there exists k such that n = 3 * k.

distill def swapping
  Let R be a relation on α.
  We say that R is swapping if for every x and y, if R x y then R y x.

distill def linking
  Let R be a relation on α.
  We say that R is linking if for every x, y, and z, if R x y and R y z then R x z.

distill theorem sums of threefold numbers
  Suppose m, n ∈ ℤ.
  If m and n are threefold, then m + n is threefold.
proof
  Suppose m, n ∈ ℤ are threefold.
  Then m = 3 * a for some a ∈ ℤ, and n = 3 * b for some b ∈ ℤ, by definition of a threefold number.
  Thus m + n = 3 * a + 3 * b = 3 * (a + b) = 3 * c where c = a + b ∈ ℤ.
  Therefore m + n is threefold, by definition of a threefold number.

distill theorem shifted by three
  Suppose n ∈ ℤ.
  Then n is threefold if and only if n + 3 is threefold.
proof
  Suppose n ∈ ℤ is threefold.
  Then n = 3 * a for some integer a by definition.
  Let b = a + 1 ∈ ℤ.
  Then n + 3 = 3 * b, so n + 3 is threefold by definition.
  Conversely, we must show that n is threefold if n + 3 is threefold.
  Suppose n + 3 is threefold.
  Then n + 3 = 3 * k for some integer k by definition.
  Then n = 3 * (k - 1).
  Therefore n is threefold by definition.

distill theorem a centre
  Suppose R is a swapping and linking relation on α, and there is an element a of α such that for every x, R a x.
  Then for every x, R x x.
proof
  Suppose that x is an arbitrary element of α.
  Then R a x.
  Because R is swapping, R x a is true.
  Because R is linking, and the previous two relations are true, R x x is true.

distill theorem unions of intersections
  Given sets A, B, and C of elements of α, (A ∩ C) ∪ (B ∩ C) ⊆ C.
proof
  Suppose that x ∈ (A ∩ C) ∪ (B ∩ C).
  Then either x ∈ A ∩ C or x ∈ B ∩ C.
  If x ∈ A ∩ C, then x ∈ A and x ∈ C.
  Then x ∈ C.
  The same argument applies if x ∈ B ∩ C.
