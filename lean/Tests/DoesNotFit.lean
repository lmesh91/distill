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

/-! ## Under "there exist" and "for every" -/

/-- error: 'a' is an integer and 'S' is a set of integers, so 'a ⊆ S' does not make sense. Did you mean 'a ∈ S'? -/
#guard_msgs in
distill theorem under_there_exist
  Let S be a set of integers. Then there exist integers a and b such that a ⊆ S and b ∈ S.
proof
  Proof omitted.

/-- error: 'k' is an integer and 'A' is a set of integers, so 'k ⊆ A' does not make sense. Did you mean 'k ∈ A'? -/
#guard_msgs in
distill theorem under_for_every
  Let A be a set of integers. Then for every integer k, k ⊆ A.
proof
  Proof omitted.

/-! ## Functions -/

/-- error: 'x' is an integer and not a function, so 'x(y, 1)' does not make sense -/
#guard_msgs in
example (x y : Int) : x = y := by
  Then x(y, 1) = y.

/-- error: 'f' takes one argument and is given 2 here, so 'f(x, y)' does not make sense -/
#guard_msgs in
example (f : Int → Int) (x y : Int) : x = y := by
  Then f(x, y) = y.

/-- error: 'f' takes an integer and 'A' is a set of integers, so 'f(A)' does not make sense -/
#guard_msgs in
example (f : Int → Int) (A : Set Int) (x : Int) : x = 0 := by
  Then f(A) = x.

/-- error: 'n' is an integer and not a statement, so '¬ n' does not make sense -/
#guard_msgs in
example (n : Int) : n = 0 := by
  Then ¬ n.

end Distill.Tests.DoesNotFit
