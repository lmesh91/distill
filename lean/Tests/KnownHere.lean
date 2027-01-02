import Tests.WaysThroughAProofLib

/-!
# What one case has shown is not known in the next one

A sentence can say again what was shown, and is then accepted without a proof of its own. That was so also where it was about something that only another case had supposed, and a
false sentence was verified (found in the review of #279). `isKnownHere` answers this for every such sentence.
-/

namespace Distill.Tests.WaysThroughAProof

/-- There can be a note that a sentence only says something again. -/
private def isRight (name proof : String) : Proofs Unit := do
  let found ← (← read).messagesOf proof
  if found.any fun m => (m.splitOn "error:").length > 1 then throwError "[{name}] {found}"

run_cmd below header do
  rejects "a part of another case" "distill example
  Let n be an integer. Suppose n = 1 or n = 2. Then n > 0.
proof
  Case 1: n = 1.
    It suffices to show that n = 1 and n > 0 and n < 2.
    Then n = 1. Then n > 0. Then n < 2.
  Case 2: n = 2.
    Then n = 1.
    Then n > 0." "error"
  rejects "either way, which is another word for both cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. It suffices to show that n < 2 and n > 0. Then n < 2. Then n > 0.
  Either way, n < 2 and n > 0." "error"
  rejects "in both cases, after each was said with if" "distill example
  Let n be an integer. Suppose n = 1 or n = 2. Then n > 0.
proof
  If n = 2, then n > 0.
  If n = 1, then n > 0.
  In both cases, n < 2." "error"
  rejects "therefore, after each was said with if" "distill example
  Let n be an integer. Suppose n = 1 or n = 2. Then n > 0.
proof
  If n = 2, then n > 0.
  If n = 1, then n > 0.
  Therefore, n = 1. So n > 0." "error"
  rejects "the same with a sentence in between" "distill example
  Let n be an integer. Then n * n ≥ 0.
proof
  If n ≥ 1, then n * n ≥ 0.
  Then 1 = 1.
  If n ≤ 0, then n * n ≥ 0.
  Therefore, n ≤ 0. So n * n ≥ 0." "error"
  rejects "a new line, where none of them shows the goal" "distill example
  Let n be an integer. Suppose n = 1 or n = 2. Then n > 0.
proof
  If n = 2, then n > 1.
  If n = 1, then n ≥ 1.
  Therefore, n < 2. So n > 0.
  Therefore, n > 0." "error"
  rejects "elements of a union" "distill example
  Let A and B be sets. Let x ∈ A ∪ B. Suppose A ⊆ C and B ⊆ C. Then x ∈ C.
proof
  If x ∈ A, then x ∈ C.
  If x ∈ B, then x ∈ C.
  In both cases, x ∈ B. So x ∈ C." "error"
  isRight "in both cases, after each was said with if" "distill example
  Let n be an integer. Suppose n = 1 or n = 2. Then n > 0.
proof
  If n = 2, then n > 0.
  If n = 1, then n > 0.
  In both cases, n > 0."
  isRight "one sentence introduces a number and the cases for it" "distill example
  For every integer n, n * (n + 1) is even.
proof
  Every integer is even or odd, so there are two cases.
  Case 1. Suppose n is even. Then n = 2 * k for some integer k, and n * (n + 1) = 2 * (k * (n + 1)).
  Case 2. Suppose n is odd. Then n = 2 * k + 1 for some integer k, and n * (n + 1) = 2 * (n * (k + 1)).
  In both cases, n * (n + 1) is even."
  rejects "the same with what only the last case shows" "distill example
  For every integer n, if n = 1 or n = 2, then n > 0.
proof
  Case 1: n = 1. Then n > 0.
  Case 2: n = 2. Then n > 1. So n > 0.
  In both cases, n > 1." "error"
  isRight "the last one goes on" "distill example
  Let n be an integer. Then n * n ≥ 0.
proof
  If n ≥ 0, then n * n ≥ 0.
  If n < 0, then -n > 0. So (-n) * (-n) ≥ 0. So n * n ≥ 0.
  Therefore, n * n ≥ 0."
  isRight "the last one goes on with what the statement supposes" "distill example
  Let P, Q, R, and S be propositions. Suppose P or Q. Suppose P implies S. Suppose Q implies R. Suppose R implies S. Then S.
proof
  If P, then S.
  If Q, then R. Hence S.
  Therefore, S."
  isRight "about what only one of them has" "distill example
  Let n be an integer. Then n * n ≥ 0.
proof
  If n ≥ 1, then n * n ≥ 0.
  If n ≤ 0, then n = -k for some natural number k. Then n * n = k * k. Hence n * n ≥ 0."
  rejects "said after the cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Case 1: n = 2.
    Then n > 0.
  Case 2: n = 1.
    It suffices to show that n < 2 and n > 0 and n = 1.
    Then n < 2. Then n > 0. Then n = 1.
  Therefore, n < 2 and n > 0 and n = 1." "error"
  rejects "said of both cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Case 1: n = 2.
    Then n > 0.
  Case 2: n = 1.
    It suffices to show that n < 2 and n > 0 and n = 1.
    Then n < 2. Then n > 0. Then n = 1.
  Therefore, in both cases, n < 2 and n > 0 and n = 1." "error"
  rejects "a claim with a block of its own" "distill example
  Let A, B, and C be sets. Suppose that B ⊆ A or A ⊆ B. Then A ∩ B ⊆ A.
proof
  Case 1: B ⊆ A.
    Then A ∩ B ⊆ A.
  Case 2: A ⊆ B.
    We show that A ⊆ B.
      Let x ∈ A. Then x ∈ B.
    Then A ∩ B ⊆ A.
  Therefore, A ⊆ B." "error"
  rejects "inside of a part" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0 and n < 3.
proof
  First, we show that n > 0.
    Case 1: n = 2. Then n > 0.
    Case 2: n = 1.
      It suffices to show that n < 2 and n > 0 and n = 1.
      Then n < 2. Then n > 0. Then n = 1.
    Therefore, n < 2 and n > 0 and n = 1.
  Next, we show that n < 3.
    Then n < 3." "error"
  rejects "in another part" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0 and n < 3.
proof
  First, we show that n > 0.
    Case 1: n = 2. Then n > 0.
    Case 2: n = 1.
      It suffices to show that n < 2 and n > 0 and n = 1.
      Then n < 2. Then n > 0. Then n = 1.
  Next, we show that n < 3.
    Therefore, n < 2 and n > 0 and n = 1.
    Then n < 3." "error"
  rejects "an inclusion of another case" "distill example
  Let A and B be sets. Suppose that A ⊆ B or B ⊆ A. Then A ∩ B ⊆ A.
proof
  Case 1: A ⊆ B.
    It suffices to show that A ⊆ B and A ∩ B ⊆ A.
    Then A ⊆ B. Then A ∩ B ⊆ A.
  Case 2: B ⊆ A.
    Hence A ⊆ B.
    Then A ∩ B ⊆ A." "error"
  rejects "flat cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. It suffices to show that n < 2 and n > 0 and n = 1.
  Then n < 2. Then n > 0. Then n = 1.
  Therefore, in both cases, n < 2 and n > 0 and n = 1." "error"
  rejects "what is enough in the last case" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n * n * n > 0.
proof
  Suppose first that n = 2. Then n * n * n > 0.
  Suppose now that n = 1. It suffices to show that n * n * n = 1.
  We have 1 = 1.
  In both cases, n * n * n = 1." "nothing has shown"
  rejects "the same right after it" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n * n * n > 0.
proof
  Case 1: n = 2. Then n * n * n > 0.
  Case 2: n = 1. It suffices to show that n * n * n = 1.
  In both cases, n * n * n = 1." "nothing has shown"
  rejects "an object that is chosen in both cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. In both cases, there is an integer k with n = k and k < 2. So n > 0." "only the last case is open"
  rejects "a contradiction in both cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. Suppose, for contradiction, that n ≤ 0. In both cases, we have a contradiction." "only the last case is open"
  rejects "a calculation in both cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. In both cases, n = 1 < 2. So n > 0." "only the last case is open"
  rejects "it suffices in both cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. In both cases, it suffices to show that n < 2 and n > 0. Then n < 2. Then n > 0." "only the last case is open"
  rejects "steps for both cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. In both cases, we show that n < 2.
    Then n < 2.
  Then n > 0." "only the last case is open"
  isRight "both cases of what is supposed in the step of an induction" "distill example
  Let n be a natural number. Then n = 0 or n > 0.
proof
  We proceed by induction on n.
  Base case: n = 0.
    Then 0 = 0 or 0 > 0.
  Inductive step: Suppose k = 0 or k > 0.
    In both cases, k + 1 > 0. So k + 1 = 0 or k + 1 > 0."
  rejects "the cases said again in the last one" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. Recall that n = 2 or n = 1. In both cases, n < 2. So n > 0." "nothing has shown"
  rejects "the cases said again in other words" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. Recall that 1 = n or n = 2. In both cases, n < 2. So n > 0." "nothing has shown"
  isRight "steps for what both cases are for" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Suppose first that n = 2. Then n > 0.
  Suppose now that n = 1. In both cases, we show that n > 0.
    Then n > 0."
  isRight "both cases of what was said last" "distill example
  Let n and m be integers. Suppose n = 1 or n = 2. Suppose m = 0 or m = 1. Then n + m < 4.
proof
  Suppose first that m = 0. Then n + m < 4.
  Suppose now that m = 1. We know that n = 1 or n = 2. In both cases, n + m < 4."
  rejects "a contradiction of one case" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Case 1: n = 2.
    Then n > 0.
  Case 2: n = 1.
    Suppose, for contradiction, that n ≤ 0.
    Then 1 ≤ 0. This is a contradiction.
  This is a contradiction." "complete before"
  rejects "no contradiction in both cases" "distill example
  Let n be an integer. Suppose n = 2 or n = 1. Then n > 0.
proof
  Case 1: n = 2.
    Then n > 0.
  Case 2: n = 1.
    Suppose, for contradiction, that n ≤ 0.
    Then 1 ≤ 0. This is a contradiction.
  In both cases, we have a contradiction." "complete before"
  -- Said again where it is known
  accepts "inside of its part" "distill example
  Let n be an integer. Then if n = 1, then n > 0.
proof
  Suppose n = 1.
  It suffices to show that n < 2 and n > 0 and n = 1.
  Then n < 2. Then n > 0. Then n = 1.
  Therefore, n < 2 and n > 0 and n = 1."
  -- This is right, and nothing but a note.
  rejects "the goal after both cases" "distill example
  Let n be an integer. Suppose n = 1 or n = 2. Then n > 0.
proof
  Case 1: n = 1.
    Then n > 0.
  Case 2: n = 2.
    Then n > 0.
  Therefore, in both cases, n > 0." "which only says it again"
  accepts "both inclusions" "distill example
  Let A and B be sets. Then A ∩ B = B ∩ A.
proof
  First, we show that A ∩ B ⊆ B ∩ A.
    Let x ∈ A ∩ B. Then x ∈ A and x ∈ B. So x ∈ B ∩ A.
  Next, we show that B ∩ A ⊆ A ∩ B.
    Let x ∈ B ∩ A. Then x ∈ B and x ∈ A. So x ∈ A ∩ B.
  Therefore, A ∩ B = B ∩ A."
  -- These are right, too.
  isRight "both cases inside of a part" "distill example
  Let A and B be sets. Then A ∪ B ⊆ B ∪ A and A ⊆ A.
proof
  We show that A ∪ B ⊆ B ∪ A.
    Let x ∈ A ∪ B.
    Case 1: x ∈ A.
      Then x ∈ B ∪ A.
    Case 2: x ∈ B.
      Then x ∈ B ∪ A.
    In both cases, x ∈ B ∪ A.
  We show that A ⊆ A.
    Then A ⊆ A."
  isRight "both cases, without a new object" "distill example
  Let n be an integer. Then n * n ≥ 0 and n = n.
proof
  We show that n * n ≥ 0.
    Case 1: n ≥ 0.
      Then n * n ≥ 0.
    Case 2: n < 0.
      Then n * n ≥ 0.
    In both cases, n * n ≥ 0.
  We show that n = n.
    Then n = n."
  isRight "after a part that has nothing to do with it" "distill example
  Then for every integer n, if n = 1 or n = 2, then n > 0.
proof
  We show that 0 < 1.
    Then 0 < 1.
  Let n be an integer. Suppose n = 1 or n = 2.
  Case 1: n = 1.
    Then n > 0.
  Case 2: n = 2.
    Then n > 0.
  Therefore, n > 0."
  isRight "cases inside of a case" "distill example
  Let A, B, and C be sets. Then (A ∪ B) ∪ C ⊆ A ∪ (B ∪ C).
proof
  Let x ∈ (A ∪ B) ∪ C. Then x ∈ A ∪ B or x ∈ C.
  Case 1: x ∈ A ∪ B.
    Case 1: x ∈ A.
      Then x ∈ A ∪ (B ∪ C).
    Case 2: x ∈ B.
      Then x ∈ A ∪ (B ∪ C).
    So x ∈ A ∪ (B ∪ C).
  Case 2: x ∈ C.
    Then x ∈ A ∪ (B ∪ C).
  Therefore, in all cases, x ∈ A ∪ (B ∪ C)."
  isRight "said again after a contradiction" "distill example
  Let A, B, and C be sets. Suppose A ⊆ B. Then C \\ B ⊆ C \\ A.
proof
  Let x ∈ C \\ B. Then x ∈ C and x ∉ B.
  We show that x ∉ A.
    Suppose, for contradiction, that x ∈ A. Then x ∈ B. This is a contradiction.
  Then x ∈ C \\ A.
  Therefore, x ∈ C \\ A."

end Distill.Tests.WaysThroughAProof
