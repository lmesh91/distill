import Tests.ProofsAtOnceLib

/-!
# Nobody waits for a proof

Lean can check the proofs of a file at the same time, if reading a theorem does not need the proofs above it. Here the first proof stands still until
everything below it has been read, also what uses the theorem. See `Distill/Core/Lookup.lean`.
-/

open Distill Distill.Set Distill.English
set_option Elab.async true

distill theorem the slow one
  Let A be a set. Then A ⊆ A.
proof
  after_the_rest

distill theorem the one below
  Let A and B be sets. Then A ∩ B ⊆ A.
proof
  Let x ∈ A ∩ B. Then x ∈ A.

distill lemma that uses it
  Let A be a set. Then A ⊆ A.
proof
  By the slow one, A ⊆ A.

distill example
  Let A and B be sets. If A ⊆ B, then A ∩ A ⊆ B.
proof
  Suppose A ⊆ B. Let x ∈ A ∩ A. Then x ∈ A. Since A ⊆ B, x ∈ B.

distill def threeven
  An integer n is threeven if n = 3 * k for some integer k.

distill theorem about numbers
  Let n be an integer. If n is threeven, then n + 3 is threeven.
proof
  Suppose n is threeven. Then n = 3 * k for some integer k. So n + 3 = 3 * (k + 1). Hence n + 3 is threeven.

distill theorem about a function
  Let f : ℤ → ℤ be the function defined by f(n) = 2n + 1. Then f is injective.
proof
  Suppose f(a) = f(b). Then 2a + 1 = 2b + 1. So a = b.

distill theorem about a relation
  Let R be the relation on ℤ given by x R y if x - y is divisible by 3. Then R is reflexive.
proof
  Let x be an integer. Then x - x = 0 = 3 * 0. So x R x.

theorem in_lean (A : Set Nat) : A ⊆ A := the_slow_one

-- Not with `run_cmd`, which Lean compiles, and for that it waits.
example : True := by the_rest_is_read
