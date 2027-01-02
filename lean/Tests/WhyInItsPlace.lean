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
    ["Case 2: n ≥ 3.", "  Either n = 2 or n ≥ 3.", "    Since n ≥ 2 and n ≠ 2, n ≥ 3."]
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

end Distill.Tests.WhyInItsPlace
