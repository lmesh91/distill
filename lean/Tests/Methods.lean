import Tests.Reasons

/-!
# Methods

A tactic that a library declares with `proof_method` is a reason in both directions: Distill writes
"by arithmetic" for `omega`, and reads it back.
-/

open Lean Elab Command Distill.Core

namespace Distill.Tests.Methods

private partial def withChildren (indent : String) (steps : Array InteractiveStep) : List String :=
  -- What the tactic did inside is tested in `Tests.Traces`.
  (steps.filter (·.kind != .detail)).toList.flatMap fun s =>
    (indent ++ s.englishSource?.getD "") :: withChildren (indent ++ "  ") s.children

/-- The theorem has these steps, and reads back as a complete proof. -/
def explains (lean : String) (expected : List String) (readsBack := true) : CommandElabM Unit := do
  let doc ← Reasons.inspect ("open Distill Distill.Set\n" ++ lean)
  let some d := doc.declarations.back? | throwError "nothing to explain in {lean}"
  let found := withChildren "" d.steps
  if found != expected then throwError "{lean}\n\n{"\n".intercalate found}"
  if readsBack then
    let again ← Reasons.inspect
      ("open Distill Distill.Set Distill.English\n" ++ d.fullEnglish?.getD "")
    unless again.declarations.all (·.verification.status == .verified) do
      throwError "does not read back: {d.fullEnglish?.getD ""}"

set_option Elab.async false in
#eval show CommandElabM Unit from do
  -- It proves the goal, a fact, or a part of a term.
  explains "theorem t (x y : Nat) (h : x < y) : x ≤ y := by omega"
    ["Since x < y, x ≤ y by arithmetic."]
  explains "theorem t (x y : Nat) (h : x < y) : x ≤ y := by\n  have k : x ≤ y := by omega\n  exact k"
    ["Because x < y, we have that x ≤ y by arithmetic.", "Therefore, x ≤ y."]
  explains "theorem t (x y : Nat) (h : x < y) (p : Prop) (hp : p) : x ≤ y ∧ p := ⟨by omega, hp⟩"
    ["We show that x ≤ y ∧ p.", "  Because x < y, we have that x ≤ y by arithmetic.",
      "  Since p and x ≤ y, x ≤ y ∧ p."]
  -- It changes a fact or the goal.
  explains "theorem t (x y : Nat) (h : x < y) (k : ¬ x < y ∨ x = 3) : x = 3 := by
  simp [h] at k
  exact k"
    ["Because x < y and ¬x < y ∨ x = 3, we have that x = 3 by simplification.", "Therefore, x = 3."]
  explains "theorem t (x y : Nat) (h : x < y) (p : Prop) (hp : p) : x < y ∧ p := by
  simp [h]
  exact hp"
    ["By simplification, since x < y, it suffices to show that p.", "Therefore, p."] (readsBack := false)
  -- What holds by definition says which one, if it has a name.
  explains "theorem t {α : Type} (A B : Set α) (x : α) : (x ∈ A ∩ B) = (x ∈ A ∧ x ∈ B) := rfl"
    ["Therefore, (x ∈ A ∩ B) = (x ∈ A ∧ x ∈ B) by the definition of intersection."]
  explains "theorem t {α : Type} (A B : Set α) (x : α) (h : x ∈ A) (k : x ∈ B) : x ∈ A ∩ B := by
  show x ∈ A ∧ x ∈ B
  exact ⟨h, k⟩"
    ["By the definition of intersection, it suffices to show that x ∈ A ∧ x ∈ B.",
      "Since x ∈ A and x ∈ B, x ∈ A ∧ x ∈ B."] (readsBack := false)
  explains "theorem t (f : Nat → Nat) (h : ∀ n, f n = n) : (fun n => f n) 2 = f 2 := rfl"
    ["Therefore, f 2 = f 2."]
  explains "theorem t : 7 < 12 := by decide" ["Therefore, 7 < 12 by computation."]
  -- A tactic without a name says what its proof uses, if that can be said.
  explains "theorem t (a b : Nat) (h : a = b) (p : Prop) (hp : p) : b = a ∧ p := ⟨by rw [h], hp⟩"
    ["We show that b = a ∧ p.", "  Because a = b, we have that b = a.",
      "  Since p and b = a, b = a ∧ p."] (readsBack := false)
  -- Else it is shown as it is, and does not hide the rest.
  explains "theorem t (a b : Nat) (h : a = b) (p : Prop) (hp : p) : b = a ∧ p := ⟨by cases h; rfl, hp⟩"
    ["We show that b = a ∧ p.",
      "  This step is proved in Lean (by term); no English explanation is available. Goal before: b = a (closed).",
      "  Since p and b = a, b = a ∧ p."] (readsBack := false)

end Distill.Tests.Methods
