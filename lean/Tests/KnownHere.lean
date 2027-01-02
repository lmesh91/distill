import Tests.WaysThroughAProofLib

/-!
# What one case has shown is not known in the next one

A sentence can say again what was shown, and is then accepted without a proof of its own. That was so also where it was about something that only another case had supposed, and a
false sentence was verified (found in the review of #279). `isKnownHere` answers this for every such sentence.
-/

namespace Distill.Tests.WaysThroughAProof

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

end Distill.Tests.WaysThroughAProof
