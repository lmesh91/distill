import Distill.Course

/-!
# "If x ∈ A, then …" instead of "Suppose that x ∈ A. Then …"

A sentence that begins with "if" is a fact. If the next sentence goes on with what it supposes, the "if" has begun the proof, just as "Suppose" does.
-/

namespace Distill.Tests.IfInsteadOfSuppose

open Distill Distill.English

distill theorem one sentence
  Let A and B be sets. Then A ⊆ A ∪ B.
proof
  If x ∈ A, then x ∈ A ∪ B.

distill theorem goes on
  Let A, B, and C be sets. Suppose A ⊆ B and B ⊆ C. Then A ⊆ C.
proof
  If x ∈ A, then x ∈ B since A ⊆ B. So x ∈ C since B ⊆ C.

distill theorem both directions
  Let A and B be sets. Then A ∩ B = B ∩ A.
proof
  If x ∈ A ∩ B, then x ∈ A and x ∈ B, so x ∈ B ∩ A.
  Conversely, if x ∈ B ∩ A, then x ∈ B and x ∈ A, so x ∈ A ∩ B.

distill theorem both directions step by step
  Let A and B be sets. Then A ∩ B = B ∩ A.
proof
  If x ∈ A ∩ B, then x ∈ A and x ∈ B. So x ∈ B ∩ A.
  If x ∈ B ∩ A, then x ∈ B and x ∈ A. So x ∈ A ∩ B.

distill theorem an object that is named
  Let n be an integer. If n is even, then n^2 is even.
proof
  If n is even, then n = 2k for some integer k. Then n^2 = 2(2k^2). So n^2 is even.

distill theorem two objects
  Let a and b be integers. If a is even and b is odd, then a + b is odd.
proof
  If a is even and b is odd, then a = 2k and b = 2m + 1 for some integers k and m.
  Then a + b = 2(k + m) + 1. So a + b is odd.

distill theorem equivalence
  Let n be an integer. Then n is even if and only if n + 2 is even.
proof
  If n is even, then n + 2 is even.
  If n + 2 is even, then n is even.

-- The second sentence is about the first case, and the other case is left.
/-- warning: This proof is not finished: it is left to show that 'n + 1' is odd, if it is not the case that 'n' is even -/
#guard_msgs (substring := true) in
distill theorem only what is given
  Let n be an integer. Then n + 1 is odd.
proof
  If n is even, then n + 1 is odd. So n + 1 is odd.

end Distill.Tests.IfInsteadOfSuppose
