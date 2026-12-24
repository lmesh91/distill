import Tests.CodeViewLib

/-!
# Proofs of a first course

What students write in their first proofs: counterexamples, cases without indentation, contraposition in other
words, "which is even", "in both cases", doing the same to both sides. Each proof has to check without an error,
and each of the mistakes after them has to be reported.
-/

namespace Distill.Tests.CourseProofs

open Lean Elab Command Distill Distill.Core

private def header := "open Distill Distill.Set Distill.English
notation \"ℤ\" => Int
notation \"ℕ\" => Nat
def Even (n : Int) : Prop := ∃ k, n = 2 * k
def Odd (n : Int) : Prop := ∃ k, n = 2 * k + 1
distill adjective Even \"even\"
distill adjective Odd \"odd\"
attribute [distill_name even] Even
attribute [distill_name odd] Odd
"

private def messagesOf (proof : String) : CommandElabM (List String) := do
  let cs := { Command.mkState (← getEnv) {} {} with infoState := { enabled := true } }
  let s ← liftIO <| IO.processCommands (Parser.mkInputContext (header ++ proof) "course.lean") {} cs
  liftIO <| s.commandState.messages.toList.filter (·.severity != .information) |>.mapM (·.toString)

private def accepts (name proof : String) : CommandElabM Unit := do
  let found ← messagesOf proof
  unless found.isEmpty do throwError "[{name}] {found}"
  if let some problem ← codeViewProblem? header (proof.replace "distill example" "distill theorem example of this") then
    throwError "[{name}] its Lean does not check: {problem}"

private def rejects (name proof why : String) : CommandElabM Unit := do
  let found ← messagesOf proof
  unless found.any fun m => (m.splitOn why).length > 1 do throwError "[{name}] should say '{why}': {found}"

run_cmd do
  accepts "a counterexample" "distill example
  It is not true that for all integers a and b, if a divides b, then b divides a.
proof
  Here is a counterexample. Let a = 2 and b = 6.
  Then a ∣ b, but b does not divide a."
  accepts "an example without a name" "distill example
  Not every integer is even.
proof
  The integer 3 is a counterexample, because 3 is not even."
  accepts "cases without indentation" "distill example
  Let n be an integer.
  Then n * n - n is even.
proof
  We consider two cases.
  Case 1. Suppose n is even. Then n = 2k for some integer k.
  Therefore n * n - n = 2(2 * k * k - k).
  Case 2. Suppose n is odd. Then n = 2k + 1 for some integer k.
  Therefore n * n - n = 2 * (2 * k * k + k).
  In both cases, n * n - n is even."
  accepts "the contrapositive in other words" "distill example
  Let a and b be integers.
  If a * b is even, then a is even or b is even.
proof
  We prove the contrapositive. Suppose that a and b are both odd.
  Then a = 2 * m + 1 and b = 2 * n + 1 for some integers m and n.
  Thus a * b = 2 * (2 * m * n + m + n) + 1, which is odd."
  accepts "said of the last subject" "distill example
  Let n be an integer.
  If n is even, then n * n is even.
proof
  Suppose n is even, say n = 2 * k.
  Then n * n = 2 * (2 * k * k) and is therefore even."
  accepts "if P, then Q, so R" "distill example
  Let A, B, and C be sets.
  Then (A ∪ B) \\ C ⊆ (A \\ C) ∪ (B \\ C).
proof
  Let x ∈ (A ∪ B) \\ C. Then x ∉ C, and x ∈ A or x ∈ B.
  If x ∈ A, then x ∈ A \\ C, so x ∈ (A \\ C) ∪ (B \\ C).
  If x ∈ B, then x ∈ B \\ C, so x ∈ (A \\ C) ∪ (B \\ C)."
  accepts "one direction at a time" "distill example
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  First we show that A ∩ B ⊆ B ∩ A. Let x ∈ A ∩ B. Then x ∈ B ∩ A.
  Next we show B ∩ A ⊆ A ∩ B. Let x ∈ B ∩ A. Then x ∈ A ∩ B.
  Therefore A ∩ B = B ∩ A."
  accepts "both sides" "distill example
  Let f : ℤ → ℤ be the function given by f(n) = 5 * n - 7.
  Then f is injective.
proof
  Suppose f(m) = f(n) for some integers m and n.
  Then 5 * m - 7 = 5 * n - 7.
  Adding 7 to both sides gives 5 * m = 5 * n.
  Dividing both sides by 5 gives m = n."
  accepts "existence and uniqueness" "distill example
  There is a unique integer n such that n - 6 = 2 * n.
proof
  First, n = -6 works.
  To prove uniqueness, suppose m - 6 = 2 * m. Subtracting m from both sides gives -6 = m."
  accepts "an induction" "distill example
  For every natural number n, 3 ∣ n * n * n + 2 * n.
proof
  We use induction on n.
  Base case: If n = 0, then the statement says 3 ∣ 0, which is true.
  Inductive step: Assume 3 ∣ k * k * k + 2 * k for some k ≥ 0.
  Then k * k * k + 2 * k = 3 * m for some natural number m.
  So (k + 1) * (k + 1) * (k + 1) + 2 * (k + 1) = 3 * (m + k * k + k + 1).
  Therefore 3 ∣ (k + 1) * (k + 1) * (k + 1) + 2 * (k + 1).
  By induction, the result holds for all n."
  accepts "were and would" "distill example
  Let A and B be sets with A ⊆ B.
  If x ∉ B, then x ∉ A.
proof
  Suppose that x ∉ B. If x were in A, then x would be in B, which is impossible. So x ∉ A."

run_cmd do
  rejects "not a counterexample" "distill example
  It is not true that for every integer n, n * n = n.
proof
  For a counterexample, let n = 1." "is not finished"
  rejects "a case that is not finished" "distill example
  Let n be an integer.
  Then n * n - n is even.
proof
  Case 1: n is even. Then n = 2 * k for some integer k.
  Case 2: n is odd. Then n = 2 * k + 1 for some integer k.
  Therefore n * n - n = 2 * (2 * k * k + k), which is even." "This case is not finished"
  rejects "another operation" "distill example
  Let x be an integer with x + 3 = 5.
  Then x = 2.
proof
  Subtracting 7 from both sides gives x = 2." "this is not what that gives"
  rejects "dividing by what can be zero" "distill example
  Let a, b, and c be integers with a * c = b * c.
  Then a = b.
proof
  Dividing both sides by c gives a = b." "this is not what that gives"
  rejects "a wrong remark" "distill example
  Let n be an integer.
  If n is even, then n * n is even.
proof
  Suppose n is even, say n = 2 * k.
  Then n * n = 2 * (2 * k * k), which is odd." "cannot see that this follows"
  rejects "another assumption" "distill example
  Let n be an integer.
  If n is not even, then n * n is not even.
proof
  Suppose that n * n is odd." "it is not given that"
  rejects "no new name" "distill example
  Let n and k be integers with n = 2 * k.
  Then n is even.
proof
  Write n = 2 * k." "does not name anything new"
  rejects "an induction that has not finished" "distill example
  For every natural number n, 0 + n = n.
proof
  We use induction on n.
  By induction, the result holds for all n." "the induction is not finished"
  rejects "it" "distill example
  Then 1 = 1.
proof
  Thus it is even." "it is not clear what 'it' is"
  rejects "only one of two cases" "distill example
  Let A, B, and C be sets with A ⊆ C.
  Then A ∪ B ⊆ C.
proof
  Let x ∈ A ∪ B. Then x ∈ A or x ∈ B.
  If x ∈ A, then x ∈ C." "is not finished"

end Distill.Tests.CourseProofs
