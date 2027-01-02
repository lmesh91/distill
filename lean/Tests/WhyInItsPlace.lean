import Distill.Course
import Tests.Methods

/-!
# An explanation is in its place, and says how

Seen in the proof of Putnam 2024 A1 on a phone. Why there is no other case was below the next sentence of the author, since details that are found when somebody asks went past the code
that puts them in order. And "We may assume that gcd(a, b, c) = 1" only said that everything stays true, and not why.
-/

open Lean Elab Command Distill.Core

namespace Distill.Tests.WhyInItsPlace

private partial def lines (indent : String) (steps : Array InteractiveStep) : List String :=
  steps.toList.flatMap fun s => (indent ++ s.englishSource?.getD "") :: lines (indent ++ "  ") s.children

/-- These lines are in the explained proof, one right after the other. -/
private def says (proof : String) (wanted : List String) : CommandElabM Unit := do
  let doc ← Reasons.inspect ("open Distill Distill.English\n" ++ proof)
  let some d := doc.declarations[0]? | throwError "nothing in {proof}"
  unless d.verification.status == .verified do throwError "not complete: {proof}"
  let found := lines "" d.steps
  unless (List.range found.length).any fun i => wanted.isPrefixOf (found.drop i) do throwError "{"\n".intercalate found}"

set_option Elab.async false in
run_cmd do
  let start := "distill theorem t\n  Let n be an integer with n ≥ 2. Then n ^ 2 > 3.\nproof\n"
  says (start ++ "  Case 1: n = 2. Then n ^ 2 = 4. So n ^ 2 > 3.\n  Case 2: n ≥ 3. Then n * n ≥ 3 * 3. So n ^ 2 > 3.")
    ["Case 2: n ≥ 3.", "  Either n = 2 or n ≥ 3.", "    Suppose that n ≠ 2.", "    Since n ≥ 2 and n ≠ 2, n ≥ 3."]
  says (start ++ "  Case 1: n = 2. Then n ^ 2 = 4. So n ^ 2 > 3.\n  Case 2: n = 3. Then n ^ 2 = 9. So n ^ 2 > 3.\n  Case 3: n ≥ 4. Then n * n ≥ 4 * 4. So n ^ 2 > 3.")
    ["Case 3: n ≥ 4.", "  Either n = 2, n = 3, or n ≥ 4.", "    Suppose that n ≠ 2 and n ≠ 3.", "    Since n ≥ 2, n ≠ 2, and n ≠ 3, n ≥ 4."]
  says "distill theorem t
  Let a and b be positive integers. Then a^2 ≠ 2b^2.
proof
  Suppose for contradiction that a^2 = 2b^2.
  We may assume that gcd(a, b) = 1.
  Since a^2 is even, a is even. Write a = 2k. Then 4k^2 = 2b^2, so b^2 is even and b is even. This contradicts gcd(a, b) = 1."
    ["We may assume that gcd(a, b) = 1.", "  Let d be gcd(a, b), and write a = d * a' and b = d * b'.", "  Then a' and b' are coprime.",
      "  Since a, b, and d are positive, so are a' and b'.",
      "  Dividing both sides of (d * a') ^ 2 = 2 * (d * b') ^ 2 by d ^ 2, we have that a' ^ 2 = 2 * b' ^ 2.",
      "  So a' and b' can take the place of a and b."]
  -- Only of what is positive does it say so, also if one thing is said twice.
  says "distill theorem t
  Let a and b be integers with 0 < a. Then a^2 ≠ 2b^2.
proof
  Suppose for contradiction that a^2 = 2b^2.
  We may assume that gcd(a, b) = 1.
  Since a^2 is even, a is even. Write a = 2k. Then 4k^2 = 2b^2, so b^2 is even and b is even. This contradicts gcd(a, b) = 1."
    ["  Then a' and b' are coprime.", "  Since 0 < d, we also have that 0 < a'."]
  -- Each equation is divided by the power that it has.
  says "distill theorem t
  Let a and b be positive integers with a = 3b. Then a^2 ≠ 2b^2.
proof
  Suppose for contradiction that a^2 = 2b^2.
  We may assume that gcd(a, b) = 1.
  Then 9b^2 = 2b^2. So 7b^2 = 0. This contradicts b^2 > 0."
    ["  Since a, b, and d are positive, so are a' and b'.", "  Dividing both sides of d * a' = 3 * (d * b') by d, we have that a' = 3 * b'.",
      "  Dividing both sides of (d * a') ^ 2 = 2 * (d * b') ^ 2 by d ^ 2, we have that a' ^ 2 = 2 * b' ^ 2."]

end Distill.Tests.WhyInItsPlace
