import Distill.Course
import Tests.CodeViewLib

/-!
# The first sentence under a heading

Behind "Base case:", a sentence can begin with a formula, and so can the first one below it. Everywhere else a formula at the start of a sentence is refused, with a
sentence that says it. What belongs to the heading itself, such as the n = 0 in "Base case: n = 0", still has to stand on its line.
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

end Distill.Tests.FirstSentence
