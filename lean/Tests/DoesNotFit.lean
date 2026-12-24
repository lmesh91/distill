import Distill

/-!
# Formulas whose parts do not fit together

Someone who does not know Lean has written no "application" with an "argument" of the wrong "type". The message says what the two
things are, and what may have been meant.
-/

namespace Distill.Tests.DoesNotFit

open Distill Distill.Set Distill.English

/-- error: 'x' is a natural number and 'B' is a set of natural numbers, so 'x ⊆ B' does not make sense. Did you mean 'x ∈ B'? -/
#guard_msgs in
example (A B : Set Nat) (x : Nat) (h : x ∈ A) (k : A ⊆ B) : x ∈ B := by
  Then x ⊆ B.

/-- error: 'P' is a statement and 'x' is an integer, so 'P = x' does not make sense -/
#guard_msgs in
example (P : Prop) (x : Int) (h : P) : P := by
  Then P = x.

/-- error: 'x' is an element and 'B' is a set, so 'x ⊆ B' does not make sense. Did you mean 'x ∈ B'? -/
#guard_msgs in
distill theorem in_a_statement
  Let A and B be sets.
  Let x ∈ A.
  Then x ⊆ B.
proof
  Proof omitted.

/-- error: 'n' is a natural number and 'P' is a statement, so 'n = P' does not make sense -/
#guard_msgs in
distill theorem in_an_assumption
  Let n be a natural number.
  Let P be a proposition.
  Suppose that n = P.
  Then P.
proof
  Proof omitted.

end Distill.Tests.DoesNotFit
