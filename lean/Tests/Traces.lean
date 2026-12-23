import Tests.Reasons

/-!
# What is inside a step

Proofs by rewriting read as calculations, and a step by automation can be opened to see what the
tactic did. All of it comes from the proof that Lean checked.
-/

open Lean Elab Command Distill.Core

namespace Distill.Tests.Traces

private partial def opened (steps : Array InteractiveStep) (indent := "") : List String :=
  steps.toList.flatMap fun s =>
    (indent ++ s.englishSource?.getD "") :: opened s.children (indent ++ "  ")

def opens (lean : String) (expected : List String) : CommandElabM Unit := do
  let doc ← Reasons.inspect lean
  let some d := doc.declarations.back? | throwError "nothing to explain in {lean}"
  let found := opened d.steps
  if found != expected then throwError "{lean}\n\n{"\n".intercalate found}"

set_option Elab.async false in
#eval show CommandElabM Unit from do
  -- `rw` closes an equation: the calculation is the proof.
  opens "theorem t (a b c : Nat) (h : a = b) : a * c + 0 = c * b := by
  rw [h, Nat.mul_comm, Nat.add_zero]"
    ["We have a * c + 0 = b * c + 0 (since a = b) = c * b + 0 (by commutativity of multiplication) = c * b."]
  opens "def dbl (n : Nat) := n + n
theorem t (n : Nat) : dbl n = 2 * n := by rw [dbl, Nat.two_mul]"
    ["We have dbl n = n + n (by the definition of dbl) = 2 * n (by Nat.two_mul)."]
  -- It changes the goal or a fact.
  opens "theorem t (a b c : Nat) (p : Nat → Prop) (h : p (b * a + c)) : p (c + a * b) := by
  rw [Nat.add_comm, Nat.mul_comm]
  exact h"
    ["By commutativity of addition and commutativity of multiplication, it suffices to show that p (b * a + c).",
      "  We have that p (c + a * b) ↔ p (a * b + c) (by commutativity of addition) ↔ p (b * a + c) (by commutativity of multiplication).",
      "Therefore, p (b * a + c)."]
  opens "theorem t (a b c : Nat) (p : Nat → Prop) (h : p (c + a * b)) : p (b * a + c) := by
  rw [Nat.add_comm, Nat.mul_comm] at h
  exact h"
    ["Because p (c + a * b), we have that p (b * a + c) by commutativity of multiplication and commutativity of addition.",
      "  We have that p (c + a * b) ↔ p (a * b + c) (by commutativity of addition) ↔ p (b * a + c) (by commutativity of multiplication).",
      "Therefore, p (b * a + c)."]
  opens "theorem t (a b : Nat) (h : a = b) (p : Nat → Prop) (k : p b) : p a := by rwa [h]"
    ["Since a = b and p b, p a."]
  -- `calc` keeps its relations, and names the tactic of each step.
  opens "theorem t (a b c : Nat) (h : a = b) (k : b ≤ c) : a + 0 ≤ c + 1 := by
  calc a + 0 = a := by simp
    _ = b := by rw [h]
    _ ≤ c + 1 := by omega"
    ["We have a + 0 = a (by simplification) = b (by assumption) ≤ c + 1 (by arithmetic, since b ≤ c).",
      "  Suppose, for contradiction, that c + 1 < b.",
      "  Since c + 1 < b and b ≤ c, we have a contradiction."]
  -- `simp`, without the lemmas that only tidy up.
  opens "theorem t (l : List Nat) (p : Prop) (h : p) : (l ++ []).length + 0 = l.length ∧ p := by simp [h]"
    ["Since p, (l ++ []).length + 0 = l.length and p by simplification.",
      "  We have that (l ++ []).length + 0 = l.length ∧ p ↔ l.length + 0 = l.length ∧ p (by List.append_nil)."]
  -- `omega`: the bounds that it derived.
  opens "theorem t (x y : Nat) (h : x < y) (k : 2 * y < 5) : x < 4 := by omega"
    ["Since x < y and 2 * y < 5, x < 4 by arithmetic.",
      "  Suppose, for contradiction, that 4 ≤ x.",
      "  Because 4 ≤ x and x < y, we have that 5 ≤ y.",
      "  Because 2 * y < 5, we have that y ≤ 2.",
      "  Since 5 ≤ y and y ≤ 2, we have a contradiction."]
  opens "theorem t (x y : Int) (h : 2 * x - y = 1) (k : y = 3 * x) (l : 0 ≤ x) : False := by omega"
    ["Since 2 * x - y = 1, y = 3 * x, and 0 ≤ x, we have a contradiction by arithmetic.",
      "  Because 2 * x - y = 1 and y = 3 * x, we have that 0 = x + 1.",
      "  Since 0 = x + 1 and 0 ≤ x, we have a contradiction."]
  -- Every part of a proof is shown, however it is written.
  let both := ["We show both directions.", "First, we show that if q then p.", "  Suppose that q.",
    "  Since q, and p if and only if q, p.", "Next, we show that if p then q."]
  opens "theorem t (p q : Prop) (h : p ↔ q) : q ↔ p where
  mp x := by
    have y := h.2 x
    exact y
  mpr := h.1" (both ++ ["  Since p if and only if q, if p then q."])
  opens "theorem t (p q : Prop) (h : p ↔ q) : q ↔ p := by
  constructor
  · intro x
    exact h.2 x
  · exact h.1" (both ++ ["  Since p if and only if q, if p then q."])
  opens "theorem t : ∀ n : Nat, 0 + n = n
  | 0 => by rfl
  | n + 1 => by omega"
    ["Let n be a natural number.", "We consider two cases for n.", "In the case where n = 0:", "  Therefore, 0 + 0 = 0.",
      "Case n = n' + 1 holds for some n'.", "  By arithmetic, 0 + (n' + 1) = n' + 1."]
  -- Equations that are joined are a calculation.
  opens "theorem t (a b c : Nat) (h : b = a) (k : b = c) : a = c := h.symm.trans k"
    ["We have a = b (since b = a) = c (by assumption)."]
  -- A long one says that it is shortened.
  let doc ← Reasons.inspect "theorem t (a b c d : Nat) (h : a % 7 = 3) (k : b % 5 = 1) (l : c % 3 = 2)
  (m : d = a + b + c) (n : a < 9) (o : b < 9) (q : c < 9) : d < 20 ∧ 5 < d := by omega"
  let some long := (doc.declarations.back?.bind (·.steps[0]?)).map (·.children) | throwError "no steps"
  if long.size > 13 then throwError "{long.size} steps are too many"
  if long.size == 13 && (long.back?.bind (·.englishSource?)) != some "The rest is long and is not shown." then
    throwError "a part is left out without saying so"

end Distill.Tests.Traces
