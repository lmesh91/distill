import Distill.Course
import Tests.CodeViewLib

/-!
# The first sentence under a heading

Behind "Base case:", a sentence can begin with a formula, and so can the first one below it. Everywhere else a formula at the start of a sentence is refused, with a
sentence that says it. What belongs to the heading itself, such as the n = 0 in "Base case: n = 0", can stand on the line below it, too.
-/

open Distill Distill.English
set_option linter.unusedVariables false

namespace Distill.Tests.FirstSentence

distill theorem on the line of the heading
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We proceed by induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Inductive step: Suppose that 4 divides 5^k - 1. Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Hence 4 divides 5^(k+1) - 1.

distill theorem below the heading
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We proceed by induction on n.
  Base case:
    5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Inductive step:
    Suppose that 4 divides 5^k - 1. Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Hence 4 divides 5^(k+1) - 1.

distill theorem below an announcement
  Let a be an integer. Suppose a = 2. Then a + 1 = 3.
proof
  We show that a + 1 = 3:
    a + 1 = 2 + 1. So a + 1 = 3.

distill theorem a power below a heading
  Let a and b be integers. Then (a + b)^3 = (a + b) * (a + b) * (a + b).
proof
  We show that (a + b)^3 = (a + b) * (a + b) * (a + b):
    (a + b)(a + b)^2 = (a + b) * ((a + b) * (a + b)). Then (a + b)^3 = (a + b) * (a + b) * (a + b).

distill theorem below a remark
  Let a be an integer. Suppose a = 2. Then a + 1 = 3.
proof
  We show that a + 1 = 3:
    Note: this is easy.
    a + 1 = 2 + 1. So a + 1 = 3.

/-- error: 'Trivial' cannot be read here -/
#guard_msgs (substring := true) in
distill theorem one word
  Let a be an integer. Suppose a = 2. Then a + 1 = 3.
proof
  We show that a + 1 = 3:
    Trivial.

/-- error: This sentence cannot be read. Did you mean this? -/
#guard_msgs (substring := true) in
distill theorem only the first one
  Let a be an integer. Suppose a = 2. Then a + 1 = 3.
proof
  We show that a + 1 = 3:
    Then a = 2. a + 1 = 2 + 1.

-- What is false is still false there.
/-- error: Distill cannot see that this follows -/
#guard_msgs (substring := true) in
distill theorem a false one
  Let a be an integer. Suppose a = 2. Then a + 1 = 3.
proof
  We show that a + 1 = 3:
    a = 3.

#guard_msgs in
distill theorem the value below the heading
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case:
    n = 0. Then 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Inductive step:
    Suppose that 4 divides 5^k - 1. Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Hence 4 divides 5^(k+1) - 1.

#guard_msgs in
distill theorem the cases below their headings
  Let n be an integer. Then n(n + 1) is even.
proof
  Case 1:
    n is even. Hence n(n + 1) is even.
  Case 2:
    n is odd.
    Then n + 1 is even.
    Hence n(n + 1) is even.

-- "Suppose …" says by itself what it does, as before.
#guard_msgs in
distill theorem a supposition below the heading
  Let n be an integer. Then n(n + 1) is even.
proof
  Case 1:
    Suppose n is even.
    Hence n(n + 1) is even.
  Case 2:
    Suppose n is odd. Then n + 1 is even.
    Hence n(n + 1) is even.

/-- error: this is the case where n = 0 -/
#guard_msgs (substring := true) in
distill theorem another value
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case:
    n = 1. Then 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Inductive step:
    Suppose that 4 divides 5^k - 1. Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Hence 4 divides 5^(k+1) - 1.

-- Another letter does not say which case it is, so this is the first claim of the base case.
#guard_msgs in
distill theorem a claim below the base case
  Let n be a natural number. Let m be a natural number. Suppose m = 3. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case:
    m = 3. Then 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Inductive step:
    Suppose that 4 divides 5^k - 1. Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Hence 4 divides 5^(k+1) - 1.

-- The first claim finishes the base case, and what comes after it is still about that, and not about the step.
#guard_msgs in
distill theorem a base case that goes on
  Let n and m be natural numbers. Suppose m = 3. Then m + n = n + 3.
proof
  We use induction on n.
  Base case:
    m = 3. So m + 0 = 3. Hence m + 0 = 0 + 3.
  Inductive step:
    Suppose that m + k = k + 3. Then m + (k + 1) = (m + k) + 1. Hence m + (k + 1) = (k + 1) + 3.

#guard_msgs in
distill theorem a base case that goes on in one line
  Let n and m be natural numbers. Suppose m = 3. Then m + n = n + 3.
proof
  We use induction on n.
  Base case: m = 3. Thus m + 0 = 3 = 0 + 3.
  Inductive step: Suppose that m + k = k + 3. Then m + (k + 1) = (m + k) + 1. Hence m + (k + 1) = (k + 1) + 3.

-- It has to be true, also if nothing is left to show there.
/-- error -/
#guard_msgs (substring := true) in
distill theorem a base case that goes on wrongly
  Let n and m be natural numbers. Suppose m = 3. Then m + n = n + 3.
proof
  We use induction on n.
  Base case: m = 3. So m + 0 = 4.
  Inductive step: Suppose that m + k = k + 3. Then m + (k + 1) = (m + k) + 1. Hence m + (k + 1) = (k + 1) + 3.

-- However often the base case is said: without the step, this is no proof.
/-- warning: This proof is not finished: it is left to show that '4 ∣ 5 ^ (k + 1) - 1'. -/
#guard_msgs in
distill theorem only a base case
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We use induction on n.
  Base case: 5^0 - 1 = 0, so 4 divides 5^0 - 1. Hence 4 divides 5^0 - 1.
  Therefore the claim holds. Therefore the claim holds.

-- Any letter can be the one of the induction.
#guard_msgs in
distill theorem a Greek letter below the base case
  Let α be a natural number. Then 4 divides 5^α - 1.
proof
  We use induction on α.
  Base case:
    α = 0. Then 5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Inductive step:
    Suppose that 4 divides 5^k - 1. Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Hence 4 divides 5^(k+1) - 1.

-- The sentence after the condition goes on in the next line.
#guard_msgs in
distill theorem a wrapped sentence below the heading
  Let n be an integer. Then n(n + 1) is even.
proof
  Case 1:
    n is even. Hence n(n + 1)
      is even.
  Case 2:
    n is odd. Then n + 1 is even. Hence n(n + 1) is even.

-- What is supposed in a case has to be right for the steps in it.
/-- error -/
#guard_msgs (substring := true) in
distill theorem the other parity
  Let n be an integer. Then n(n + 1) is even.
proof
  Case 1:
    n is even. Hence n + 1 is even. Hence n(n + 1) is even.
  Case 2:
    n is odd. Then n + 1 is even. Hence n(n + 1) is even.

open Lean Elab Command in
run_cmd below "open Distill Distill.English\nset_option linter.unusedVariables false\n" do
  if let some problem ← codeViewProblem? (← read) "distill theorem t
  Let n be a natural number. Then 4 divides 5^n - 1.
proof
  We proceed by induction on n.
  Base case:
    5^0 - 1 = 0, so 4 divides 5^0 - 1.
  Inductive step:
    Suppose that 4 divides 5^k - 1. Then 5^(k+1) - 1 = 5 * (5^k - 1) + 4. Hence 4 divides 5^(k+1) - 1." then throwError problem

open Lean Elab Command in
run_cmd below "open Distill Distill.English\nset_option linter.unusedVariables false\n" do
  if let some problem ← codeViewProblem? (← read) "distill theorem t
  Let n be an integer. Then n(n + 1) is even.
proof
  Case 1:
    n is even. Hence n(n + 1) is even.
  Case 2:
    n is odd.
    Then n + 1 is even.
    Hence n(n + 1) is even." then throwError problem

end Distill.Tests.FirstSentence
