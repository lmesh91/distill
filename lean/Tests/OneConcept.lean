import Distill.Course

/-!
# One definition with everything that is said about it

"We say that A is a proper subset of B, and write A ⊊ B, if …. We may also say that A is a strict subset of B, …." gives a definition, its notation and all of its words.
-/

open Distill Distill.Set Distill.English

#guard_msgs in
distill def narrower subset
  Let A and B be sets.
  We say that A is a narrower subset of B, and write A ⊏⊏ B, if A ⊆ B and A ≠ B.
  We may also say that A is a tighter subset of B, that A is narrowly contained in B, or that A is tightly contained in B.

#guard_msgs in
distill def both parts
  Let A and B be sets.
  We define the meeting of A and B, written A ⊓⊓ B, to be {x | x ∈ A ∧ x ∈ B}.
  We may also call it the common part of A and B.

/-- info: fun {α} A B => A ⊆ B ∧ A ≠ B -/
#guard_msgs in
open Lean Meta in
run_meta do
  let some value := (← getConstInfo `narrower_subset).value? | throwError "no definition"
  logInfo m!"{value}"

#guard_msgs in
distill theorem all of its words
  Let A and B be sets. Suppose that A ⊏⊏ B. Then A is a tighter subset of B.
proof
  Since A is narrowly contained in B, A is a tighter subset of B.

#guard_msgs in
distill theorem all words of an operation
  Let A and B be sets. Let x ∈ A ⊓⊓ B. Then x is in the common part of A and B.
proof
  Then x ∈ A and x ∈ B. So x is in the common part of A and B.

-- Words for what has no definition of its own
#guard_msgs in
distill phrase
  Let x and y be integers.
  We say that x is the follower of y if x = y + 1.
  We may also say that x comes right after y.

#guard_msgs (error) in
distill theorem right after it
  Let x and y be integers. Suppose that x is the follower of y. Then x comes right after y.
proof
  Then x = y + 1. So x comes right after y.
