import Distill.Course

/-!
# How far "there exist" goes

"There exist a, b and c such that P if and only if Q" says nothing about `a`, `b` and `c` in `Q` if `Q` does not mention them. Then `Q` is about the whole
sentence before it. If `Q` mentions one of them, it can only be a part of what they satisfy.
-/

namespace Distill.Tests.ScopeOfThereExist

open Distill Distill.English

distill theorem outside
  Let n be an integer. Then there exists an integer k such that n = 2k if and only if n is even.
proof
  Proof omitted.
example : ∀ n : Int, (∃ k, n = 2 * k) ↔ Even n := @outside

distill theorem inside
  Let n be an integer. Then there exists an integer k such that n = 2k if and only if k = 3.
proof
  Proof omitted.
example : ∀ n : Int, ∃ k, (n = 2 * k ↔ k = 3) := @inside

distill theorem not one
  Let n be an integer. Then there is no integer k such that n = 2k if and only if n is odd.
proof
  Proof omitted.
example : ∀ n : Int, (¬∃ k, n = 2 * k) ↔ Odd n := @not_one

distill theorem for every
  Let n be an integer. Then for every integer k, n = 2k if and only if n is even.
proof
  Proof omitted.
example : ∀ n k : Int, n = 2 * k ↔ Even n := @for_every

end Distill.Tests.ScopeOfThereExist
