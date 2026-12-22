import Distill

/-!
# Another way of saying something takes one line

The wordings here are not Distill's own. They work, with every feature of the moves that they make,
without any code.
-/

namespace Distill.Tests.NewWordings

open Distill Distill.Core Distill.English

wording Move.claim "One finds that {claim} [{reason}] {notes}"
wording Move.claim "Owing to {facts}, one has {claim} [{reason}] {notes}"
wording Move.prove "Our task is to prove that {goal}"
wording Move.omit "The rest is routine"
wording Move.cases "Owing to {claim}, there are {count} cases"

distill theorem claims
  Let A, B, and C be sets.
  Suppose that A ⊆ B and B ⊆ C.
  Then A ⊆ C.
proof
  Let x ∈ A.
  One finds that x ∈ B by the definition of subset.
  Owing to x ∈ B and B ⊆ C, one has x ∈ C by the definition of subset.

distill theorem sections
  Let P and Q be propositions.
  Suppose that P ∧ Q.
  Then Q ∧ P.
proof
  We prove both parts.
  Our task is to prove that Q:
    One finds that Q.
  Our task is to prove that P:
    One finds that P.

distill theorem cases
  Let P and Q be propositions.
  Suppose that P ∨ Q.
  Then Q ∨ P.
proof
  Owing to P ∨ Q, there are two cases.
  Case P:
    One finds that Q ∨ P.
  Case Q:
    One finds that Q ∨ P.

/-- warning: This proof is omitted. -/
#guard_msgs in
distill theorem omitted
  Let P be a proposition.
  Then P.
proof
  The rest is routine.

/-! The wordings that Distill has for these moves. -/

distill theorem builtin
  Let A, B, and C be sets.
  Suppose that A ⊆ B and B ⊆ C.
  Then A ⊆ C.
proof
  We need to show that A ⊆ C.
  Let x ∈ A.
  It follows that x ∈ B by the definition of subset.
  We have x ∈ C, since x ∈ B and B ⊆ C.

/-! A mistake in a form is reported where it is. -/

/-- error: missing ')' -/
#guard_msgs in
wording Move.claim "(So|Thus {claim}"

/-- error: expected one of the moves in `Distill.Core.Move` -/
#guard_msgs in
wording Nat.succ "So {claim}"

end Distill.Tests.NewWordings
