import Distill

/-!
What can follow a proof that starts with `by`, while `Distill.English` is open. Lean decides that by the
line breaks and the indentation after the proof, so all of this has to be the same as without Distill.
-/

namespace Distill.Tests.ByBlocks

open Distill.Set Distill.English

example (a b c : Nat) (h : a = b) : a + c = b + c :=
  calc a + c = b + c := by omega
    _ = b + c := rfl

example (a b c : Nat) (h : a = b) : a + c = b + c := by
  calc a + c
    _ = b + c := by rw [h]
    _ = b + c := by
      rfl

example (n : Nat) (h : 0 < n) : n ≠ 0 :=
  have h : 1 ≤ n := by omega
  Nat.pos_iff_ne_zero.mp h

example (n : Nat) : Nat := if h : n = 0 then by exact 1 else n

-- A proof in English can be followed by Lean, too.
example (A B : Set α) (h : A ⊆ B) (x : α) (k : x ∈ A) : x ∈ B :=
  have l : x ∈ B := by
    Since A ⊆ B and x ∈ A, x ∈ B.
  l

end Distill.Tests.ByBlocks
