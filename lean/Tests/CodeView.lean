import Tests.CodeViewLib

/-!
# Every way to write a proof gives Lean that checks

One proof for each thing that can go wrong when English becomes a script: names that the script gives and the proof
has already, a fact that is cited and used again, English after a bullet, `by` inside a calculation. The proofs
in `Tests.CourseProofs` and `Tests.HomeworkStyle` are checked in the same way.
-/

namespace Distill.Tests.CodeView

open Lean Elab Command Distill

private def header := "open Distill Distill.Set Distill.English
notation \"ℤ\" => Int
notation \"ℕ\" => Nat
set_option linter.unusedVariables false
def Even (n : Int) : Prop := ∃ k, n = 2 * k
def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
distill adjective Even \"even\"
distill adjective Odd \"odd\"
distill adjective Prime \"prime\"
"

private def checks (name proof : String) : Proofs Unit := do
  if let some problem ← codeViewProblem? (← read) proof then throwError "[{name}] {problem}"

run_cmd below header do
  checks "a calculation" "theorem t (a b : ℤ) (h : Even a) (k : Even b) : Even (a + b) := by
  Then a = 2 * m and b = 2 * n for some integers m and n.
  Thus a + b = 2 * m + 2 * n = 2 * (m + n) = 2 * (n + m).
  Hence a + b is even."
  checks "bullets on one line" "theorem t (A B : Set α) : A ∩ B = B ∩ A := by
  We show both inclusions.
  · Let x ∈ A ∩ B. Then x ∈ A and x ∈ B. Hence x ∈ B ∩ A.
  · Let x ∈ B ∩ A.
    exact ⟨hxBA.2, hxBA.1⟩"
  checks "steps of Lean with a semicolon" "distill theorem t
  Let n be an integer. If n = 2, then n^2 = 4.
proof
  Suppose n = 2.
  have h1 : n ^ 2 = 4 := by subst n; rfl
  exact h1"
  checks "bullets inside a bullet" "theorem t (P Q R : Prop) (h : P ∨ Q) (k : R) : (P ∨ Q) ∧ (Q ∨ P) := by
  constructor
  · Since P ∨ Q, P ∨ Q.
  · rcases h with hP | hQ
    · Then Q ∨ P.
    · Then Q ∨ P."
  checks "a fact that is cited and known" "theorem t (n : ℤ) (h : Odd (n * n)) : Odd n := by
  Suppose for contradiction that n is not odd. Then n is even, so n = 2 * k for some integer k.
  Then n * n = 2 * (2 * k * k), so n * n is even.
  This contradicts that n * n is odd."
  checks "a contradiction with several facts" "theorem t (a b : ℤ) (h : Odd (a + b)) : Odd a ∨ Odd b := by
  Suppose for contradiction that a and b are both even.
  Then a = 2 * c and b = 2 * d for some integers c and d.
  Then a + b = 2 * (c + d), so a + b is even. This contradicts that a + b is odd."
  checks "names that are taken" "theorem t (p : ℕ) (h : Prime p) (k : Even (p : ℤ)) : p = 2 := by
  Then 2 ∣ p.
  Since p is prime, 2 = 1 or 2 = p.
  The first is false, so p = 2."
  checks "a detail in a base case" "theorem t (n : ℕ) : 2 ∣ n * n + n := by
  We proceed by induction on n.
  Base case. When n = 0, we have 0 * 0 + 0 = 0, and 2 ∣ 0.
  Inductive step. Let k be a natural number and suppose that 2 ∣ k * k + k.
  Then k * k + k = 2 * m for some natural number m.
  Then (k + 1) * (k + 1) + (k + 1) = k * k + k + 2 * (k + 1) = 2 * m + 2 * (k + 1) = 2 * (m + k + 1).
  Hence 2 ∣ (k + 1) * (k + 1) + (k + 1)."
  checks "a fact that is only said as a reason" "theorem t (a : ℤ) : Odd (4 * a + 1) := by
  Since 4 * a + 1 = 2 * (2 * a) + 1, 4 * a + 1 is odd."
  checks "sections" "theorem t (A B C : Set α) (h : A ⊆ B) : A ∪ C ⊆ B ∪ C := by
  Let x ∈ A ∪ C.
  We show that x ∈ B ∪ C.
    Since x ∈ A ∪ C, we consider two cases.
    Case x ∈ A holds.
      Then x ∈ B. Therefore, x ∈ B ∪ C.
    Case x ∈ C holds.
      Therefore, x ∈ B ∪ C."

/-! `by` between a term and what comes after it, in a file that has English open. -/

open Distill.English in
example (a b : Int) (h : a = b) : b + 1 = 1 + a ∧ (0 : Int) ≤ 1 := by
  have h1 : b + 1 = 1 + a := calc
    b + 1 = a + 1 := by omega
    _ = 1 + a := by omega
  have h2 := (by omega : (0 : Int) = 0 ∧ (0 : Int) ≤ 1).2
  exact ⟨h1, h2⟩

end Distill.Tests.CodeView
