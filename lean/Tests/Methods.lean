import Tests.Reasons

/-!
# Methods

A tactic that a library declares with `proof_method` is a reason in both directions: Distill writes
"by arithmetic" for `omega`, and reads it back.
-/

open Lean Elab Command Distill.Core

namespace Distill.Tests.Methods

partial def withChildren (indent : String) (steps : Array InteractiveStep) : List String :=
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
    ["We show that x ≤ y and p.", "  Because x < y, we have that x ≤ y by arithmetic.",
      "  Therefore, x ≤ y and p."]
  -- It changes a fact or the goal.
  explains "theorem t (x y : Nat) (h : x < y) (k : ¬ x < y ∨ x = 3) : x = 3 := by
  simp [h] at k
  exact k"
    ["Because x < y, and ¬x < y or x = 3, we have that x = 3 by simplification.", "Therefore, x = 3."]
  explains "theorem t (x y : Nat) (h : x < y) (p : Prop) (hp : p) : x < y ∧ p := by
  simp [h]
  exact hp"
    ["By simplification, since x < y, it suffices to show that p.", "Therefore, p."] (readsBack := false)
  -- What holds by definition says which one, if it has a name.
  explains "theorem t {α : Type} (A B : Set α) (x : α) : (x ∈ A ∩ B) = (x ∈ A ∧ x ∈ B) := rfl"
    ["By the definition of intersection, (x ∈ A ∩ B) = (x ∈ A ∧ x ∈ B)."]
  explains "theorem t {α : Type} (A B : Set α) (x : α) (h : x ∈ A) (k : x ∈ B) : x ∈ A ∩ B := by
  show x ∈ A ∧ x ∈ B
  exact ⟨h, k⟩"
    ["By the definition of intersection, it suffices to show that x ∈ A and x ∈ B.",
      "Therefore, x ∈ A and x ∈ B."] (readsBack := false)
  explains "theorem t (f : Nat → Nat) (h : ∀ n, f n = n) : (fun n => f n) 2 = f 2 := rfl"
    ["Therefore, f 2 = f 2."]
  explains "theorem t : 7 < 12 := by decide" ["By computation, 7 < 12."]
  -- A tactic without a name says what its proof uses, if that can be said.
  explains "theorem t (f : Nat → Nat) (a b : Nat) (h : a = b) (p : Prop) (hp : p) : f b = f a ∧ p := ⟨by rw [h], hp⟩"
    ["We show that f b = f a and p.", "  Because a = b, we have that f b = f a.",
      "  Therefore, f b = f a and p."] (readsBack := false)
  -- To turn an equation around is no step.
  explains "theorem t (a b : Nat) (h : a = b) (p : Prop) (hp : p) : b = a ∧ p := ⟨by rw [h], hp⟩"
    ["Since a = b and p, b = a and p."]
  -- If the term says nothing, the tactics in it are the steps.
  explains "theorem t (a b : Nat) (h : a = b) (p : Prop) (hp : p) : b = a ∧ p := ⟨by cases h; rfl, hp⟩"
    ["We show that b = a and p.", "  We show that b = a.", "    Since a = b, it suffices to show that a = a.",
      "    Therefore, a = a.", "  Therefore, b = a and p."] (readsBack := false)
  -- Else this is what it rests on, and it does not hide the rest. Lean drops the case that `zero` would be.
  explains "inductive Ev : Nat → Prop
  | zero : Ev 0
  | step (n : Nat) : Ev n → Ev (n + 2)
theorem t (n : Nat) (h : Ev (n + 2)) (p : Prop) (hp : p) : Ev n ∧ p := ⟨by cases h; assumption, hp⟩"
    ["We show that Ev n and p.",
      "  Since Ev (n + 2), Ev n.",
      "  Therefore, Ev n and p."] (readsBack := false)

end Distill.Tests.Methods
