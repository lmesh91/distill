import Tests.Reasons

/-!
# Tactics that take something apart, in words

What a proof says after `obtain`, `induction`, `subst` and the like, word for word. The larger samples
are in `docs/mathlib/gallery.md`.
-/

open Lean Elab Command

namespace Distill.Tests.CasesInWords

/-- The lines of the proof that Distill writes. -/
private def says (lean : String) (expected : List String) : CommandElabM Unit := do
  let doc ← Reasons.inspect lean
  let some d := doc.declarations.back? | throwError "nothing to explain in {lean}"
  let lines := ((d.fullEnglish?.getD "").splitOn "\nproof\n").getLastD "" |>.splitOn "\n"
  let found := lines.map fun l => (l.dropPrefix "  ").toString
  if found != expected then throwError "{lean}\n\n{"\n".intercalate found}"

set_option Elab.async false in
#eval show CommandElabM Unit from do
  -- The pattern `rfl` leaves the equation only in what is taken apart.
  says "theorem t (P : Nat → Prop) (y : Nat) (h : ∃ x, P x ∧ y = x + 1) : P (y - 1) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact hx" ["Let x be such that P x and y = x + 1.", "Therefore, P (x + 1 - 1)."]
  says "theorem t (P Q : Nat → Prop) (k : ∀ x, P x → Q x) : (∃ x, P x) → ∃ y, Q y :=
  fun ⟨x, hx⟩ => ⟨x, k x hx⟩" ["Suppose that there exists a natural number x such that P x.", "Let x be such an element.",
    "Take y = x.", "Since P x, and for every y, if P y then Q y, Q x."]
  -- An object of an inductive type.
  says "theorem t (P : Nat → Prop) (z : P 0) (s : ∀ n, P (n + 1)) (n : Nat) : P n := by
  cases n with
  | zero => exact z
  | succ m => exact s m" ["We consider two cases for n.", "In the case where n = 0:", "  Therefore, P 0.",
    "Case n = m + 1 holds for some m.", "  Since P (n + 1) for every n, P (m + 1)."]

set_option Elab.async false in
#eval show CommandElabM Unit from do
  -- A theorem that is used in its own proof is an induction, and says so.
  let induction := ["We proceed by induction on n.", "Base case:", "  Therefore, P 0.", "Inductive step:"]
  says "theorem t (P : Nat → Prop) (z : P 0) (s : ∀ n, P n → P (n + 1)) (n : Nat) : P n := by
  induction n with
  | zero => exact z
  | succ k ih => exact s k ih" (induction ++ ["  Suppose that the claim holds for k.",
    "  Since P k, and for every n, if P n then P (n + 1), P (k + 1)."])
  says "theorem t (P : Nat → Prop) (z : P 0) (s : ∀ n, P n → P (n + 1)) (n : Nat) : P n :=
  match n with
  | 0 => z
  | k + 1 => s k (t P z s k)" (induction ++ ["  Suppose that the claim holds for k.",
    "  Since P k, and for every y, if P y then P (y + 1), P (k + 1)."])
  -- Without the induction it would be circular, so it is shown as Lean.
  says "theorem t (n : Nat) : 0 + n = n := by
  cases n with
  | zero => rfl
  | succ m => exact congrArg Nat.succ (t m)" ["We consider two cases for n.", "In the case where n = 0:",
    "  Therefore, 0 + 0 = 0.", "Case n = m + 1 holds for some m.",
    "  This step is proved in Lean (by exact); no English explanation is available. Goal before: 0 + (m + 1) = m + 1 (closed)."]

set_option Elab.async false in
#eval show CommandElabM Unit from do
  says "theorem t (P Q : Prop) (h : ¬P → Q) (k : ¬Q) : P := by
  apply Classical.byContradiction
  intro hp
  exact k (h hp)" ["It suffices to show that it is not the case that P is false.", "Suppose, for contradiction, that P is false.",
    "Because P is false, and if P is false then Q, we have that Q.", "This contradicts the fact that Q is false."]
  -- "It is not the case that P x for every x" would say something else.
  says "theorem t (P : Nat → Prop) (Q : Prop) (h : ¬ ∀ x, P x) (k : (¬ ∀ x, P x) → Q) : Q := by
  exact k h" ["Since it is not the case that for every x, P x, and if it is not the case that for every x, P x, then Q, Q."]
  says "theorem t (P Q : Prop) (h : P) (k : ¬P) : Q := by contradiction"
    ["Since P and P is false, we have a contradiction."]
  -- Names and instances are not steps, and a variable has its later name from the start.
  says "theorem t (P : Nat → Prop) (h : ∀ n, P n) : ∀ n, P n := by
  intro
  rename_i m
  classical
  exact h m" ["Let m be a natural number.", "Since P n for every n, P m."]
  says "theorem t (P : Nat → Prop) (x y : Nat) (h : x = y) (k : P x) : P y := by
  subst h
  exact k" ["Since x = y, it suffices to show that P x.", "Therefore, P x."]
  says "theorem t (f : Nat → Nat → Nat) (a b c : Nat) (h : a = b) (k : b = c) : f a b = f b c := by congr"
    ["Since a = b and b = c, f a b = f b c."]
  says "theorem t (n : Nat) : (if n = 0 then 1 else n) ≠ 0 := by
  split
  · exact Nat.one_ne_zero
  · assumption" ["We consider two cases.", "In the case where n = 0:", "  By Nat.one_ne_zero, 1 ≠ 0.",
    "In the case where n ≠ 0:", "  Therefore, n ≠ 0."]

end Distill.Tests.CasesInWords
