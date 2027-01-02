import Distill.Course
import Tests.Methods

/-!
# English that comes back from Lean is accepted again

What Distill writes for the Lean of a proof has to be a proof to Distill (#279). `scripts/round-trip.ts` measures this on whole files, and here are the sentences that
were refused once, together with what has to stay refused.
-/

namespace Distill.Tests.BackAgain

open Lean Elab Command Distill Distill.Core Distill.Set Distill.English Methods

/-! ## Facts beside "if and only if" and "there is" -/

#guard_msgs in
distill theorem a fact after an equivalence
  Let R be a relation on ℤ. Let x and z be integers. Suppose that R x z if and only if 3 ∣ x - z. Suppose that 3 ∣ x - z. Then R x z.
proof
  Since R x z if and only if 3 ∣ x - z, and 3 ∣ x - z, R x z.

#guard_msgs in
distill theorem a fact before an equivalence
  Let R be a relation on ℤ. Let x and z be integers. Suppose that R x z if and only if 3 ∣ x - z. Suppose that 3 ∣ x - z. Then R x z.
proof
  Since 3 ∣ x - z, and R x z if and only if 3 ∣ x - z, we have that R x z.

#guard_msgs in
distill theorem existence after an equivalence
  Let R be a relation on ℤ. Let a be an integer. Suppose that R a a if and only if a is even. Suppose that there is an integer y with a = 2 * y. Then R a a.
proof
  Since R a a if and only if a is even, and there exists an integer y such that a = 2 * y, R a a by the definition of even.

-- The equivalence does not follow from anything: a list takes nothing for granted.
/-- error: it has not been shown that 'P' if and only if 'Q' -/
#guard_msgs(error, drop warning) in
distill theorem an equivalence that nobody knows
  Let P and Q be propositions. Suppose Q. Then P.
proof
  Since Q, and P if and only if Q, P.

-- What is claimed can still be read in two ways.
#guard_msgs(drop error, drop warning) in
distill theorem a claim stays unclear
  Let P and Q be propositions. Suppose P. Suppose Q. Then P.
proof
  Then Q, and P if and only if Q.

/-! ## Reasons that the step follows from -/

#guard_msgs in
distill theorem even or odd
  Let n be an integer. Suppose n is even. Then n is even or n is odd.
proof
  Since n is even, n is even or n is odd.

/-! ## Parts -/

#guard_msgs in
distill theorem all parts of an equivalence relation
  Let R be a relation on ℤ. Suppose that for every a and b, R a b if and only if a = b. Then R is an equivalence relation.
proof
  We prove all parts.
  Let a be an integer. Then R a a.
  Let a and b be integers. Suppose that R a b. Then a = b. So R b a.
  Let a, b, and c be integers. Suppose that R a b. Suppose that R b c. Then a = b and b = c. So R a c.

#guard_msgs in
distill theorem parts that are announced twice
  Let A and B be sets. Suppose A = B. Then A ⊆ B ∪ A and B ⊆ A.
proof
  It suffices to show that A ⊆ B ∪ A and B ⊆ A.
  We prove both parts.
  Let x ∈ A. Then x ∈ B ∪ A.
  Let x ∈ B. Then x ∈ A.

#guard_msgs in
distill theorem a part is said again
  Let f : ℤ → ℤ. Let X and Y be sets of integers. Then Image f (X ∩ Y) ⊆ Image f X ∩ Image f Y.
proof
  Let b ∈ Image f (X ∩ Y).
  Since b ∈ Image f (X ∩ Y), we can choose a ∈ X ∩ Y such that b = f a.
  Then a ∈ X and a ∈ Y.
  By the definition of intersection, it suffices to show that b ∈ Image f X and b ∈ Image f Y.
  We show that b ∈ Image f X.
    Since a ∈ X and b = f a, b ∈ Image f X.
  We show that b ∈ Image f Y.
    Since a ∈ Y and b = f a, b ∈ Image f Y.
  Therefore, b ∈ Image f X and b ∈ Image f Y.

-- The facts contradict each other, and the sum still follows from them: it is the sum of three parts of one fact.
#guard_msgs in
distill theorem the sum of three
  Let a, b, and c be integers. Then a - b is even or a + c is even or b - c is even.
proof
  Suppose, for contradiction, that a - b is odd and a + c is odd and b - c is odd.
  Since a - b is odd, a + c is odd, and b - c is odd, we can choose x, y, and z such that a - b = 2 * x + 1, a + c = 2 * y + 1, and b - c = 2 * z + 1.
  We have that a - b + (a + c) + (b - c) = 2 * (x + y + z + 1) + 1 by arithmetic.
  This is a contradiction by arithmetic.

/-! ## What comes back -/

set_option Elab.async false in
#eval show CommandElabM Unit from do
  explains "theorem t (f : Int → Int) (h1 : ∀ (n : Int), f n = 2 * n + 1) : ¬Function.Surjective f := by
  suffices h2 : ¬0 ∈ Range f by
    intro h
    exact h2 (h _)
  intro h2
  have ⟨n, hn⟩ := h2
  have h2 : 2 * n + 1 = 0 := by
    simp only [h1] at hn
    exact hn
  omega" ["By the definition of surjective, it suffices to show that 0 ∉ Range f.", "Suppose, for contradiction, that 0 ∈ Range f.", "Since 0 ∈ Range f, we can choose n such that f n = 0.",
    "Because f n = 0, and for every y, f y = 2 * y + 1, we have that 2 * n + 1 = 0.",
    "  Because f n = 0, and for every y, f y = 2 * y + 1, we have that 2 * n + 1 = 0 by simplification.", "  Therefore, 2 * n + 1 = 0.",
    "This is a contradiction by arithmetic."]
  explains "theorem t {A B C : Set α} (h : A ⊆ B) : Product A C ⊆ Product B C := by
  intro p hp
  obtain ⟨x, y⟩ := p
  have h1 : x ∈ A ∧ y ∈ C := hp
  exact ⟨h x h1.left, h1.right⟩" ["Let (x, y) ∈ Product A C.",
    "  By the definition of subset, it suffices to show that for every p ∈ Product A C, p ∈ Product B C.",
    "Because (x, y) ∈ Product A C, we have that x ∈ A and y ∈ C by the definition of Cartesian product.",
    "We show that (x, y) ∈ Product B C.",
    "  Because A ⊆ B and x ∈ A, we have that x ∈ B by the definition of subset.",
    "  Since y ∈ C and x ∈ B, (x, y) ∈ Product B C by the definition of Cartesian product."]
  -- Lean says the two parts as the sentence does.
  let doc ← Reasons.inspect "open Distill Distill.Set Distill.English
distill theorem t
  Let A and B be sets. Let X be a set. Suppose X ⊆ A. Suppose X ⊆ B. Then X ∈ 𝒫 A ∩ 𝒫 B.
proof
  By the definition of power set, it suffices to show that X ⊆ A and X ⊆ B.
  Then X ⊆ A. Then X ⊆ B."
  for d in doc.declarations do for s in d.steps do
    if s.leanSource?.any fun l => (l.splitOn "cannot say").length > 1 then throwError "no Lean for a step: {s.leanSource?}"
  explains "theorem t (a b c : Int) (h1 : 0 ≤ a ∧ a < 2) (h2 : b = 2 * c + a) (h3 : a = 0) : b = 2 * c := by
  omega" ["Since b = 2 * c + a and a = 0, b = 2 * c by arithmetic."]

/-! ## What omega needs

Where the facts contradict each other, `omega` shows anything from them. What the claim needs is named, and nothing else. -/

run_cmd
  let said (lean : String) : CommandElabM (List String) := do
    let doc ← Reasons.inspect s!"open Distill\n{lean}"
    return (doc.declarations.back?.map (withChildren "" ·.steps)).getD []
  for (lean, sentence) in [
      ("theorem t (a b c : Int) (h : ∃ x y, a - b = 2 * x + 1 ∧ a + b = 2 * y) : a + b + c = c + b + a := by omega", "By arithmetic, a + b + c = c + b + a."),
      ("theorem t (a b : Int) (h : a > 3) (k : a < 2) : b = 1 := by omega", "Since a > 3 and a < 2, b = 1 by arithmetic."),
      ("theorem t (a b : Int) (h : a = 2 * b) (k : a > 3) (hk : ¬ b > 1) : False := by omega", "Since a = 2 * b, a > 3, and ¬b > 1, we have a contradiction by arithmetic.")] do
    let found ← said lean
    unless found == [sentence] do throwError "{sentence}: {found}"

/-! ## Every sentence is among the steps

"The claim holds because …" was verified, and nothing of it was in the steps, in Code view or in the export (#287): the words "the claim" had no place in the text. -/

run_cmd
  for sentence in ["The claim holds because a = 2 * b.", "The claim is true since a = 2 * b."] do
    let doc ← Reasons.inspect s!"open Distill Distill.English\ndistill theorem t\n  Let a and b be integers. Suppose that a = 2 * b. Then a is even.\nproof\n  {sentence}"
    let some d := doc.declarations.back? | throwError "no theorem"
    let found := withChildren "" d.steps
    unless found == [sentence] do throwError "{sentence}: the steps are {found}"

end Distill.Tests.BackAgain
