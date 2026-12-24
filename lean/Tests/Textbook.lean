import Tests.Reasons

/-!
# Definitions from textbooks

The texts of `tests/textbook/definitions.md` that can be read, and what follows from them.
-/

namespace Distill.Tests.Textbook

open Distill Distill.Set Distill.English

distill def field
  A field is a set K with binary operations + and * and distinct elements 0 and 1 such that for all a, b, c ∈ K:
  Addition.
  - (a + b) + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a.
  - There exists x ∈ K such that a + x = 0.
  Multiplication.
  - (a * b) * c = a * (b * c).
  - a * b = b * a.
  - a * 1 = a.
  - If a ≠ 0, then there exists x ∈ K such that a * x = 1.
  Distributivity.
  - a * (b + c) = a * b + a * c.

-- Afterwards it is a word like any other.
distill theorem square of a sum
  Let K be a field.
  Let a, b ∈ K.
  Then a + b = b + a.
proof
  exact Field.addition2 a b

example [Field K] (a b : K) : a + b = b + a := Field.addition2 a b

distill def group
  A group is a set G with a binary operation *, an element 1 and a unary operation ⁻¹ such that for all a, b, c ∈ G:
  - (a * b) * c = a * (b * c).
  - a * 1 = a and 1 * a = a.
  - a * a⁻¹ = 1 and a⁻¹ * a = 1.
example [Group G] (a : G) : a * a⁻¹ = 1 := (Group.law3 a).1

distill def partially ordered set
  A partially ordered set is a set P with a relation ≤ such that for all a, b, c ∈ P:
  - a ≤ a.
  - If a ≤ b and b ≤ a, then a = b.
  - If a ≤ b and b ≤ c, then a ≤ c.
example [PartiallyOrderedSet P] (a : P) : a ≤ a := PartiallyOrderedSet.law1 a

distill def natural numbers
  The natural numbers are defined inductively by the following rules:
  - Zero is a natural number.
  - If n is a natural number, then its successor S(n) is a natural number.
  These are the only natural numbers.
example : NaturalNumber := .S (.S .zero)

distill def binary trees
  The binary trees are defined inductively by the following rules:
  - The empty tree is a binary tree.
  - If l and r are binary trees and n is an integer, then node(l, r, n) is a binary tree.
  These are the only binary trees.
example : BinaryTree := .node .emptyTree .emptyTree 3

/-! ## Written from Lean

The names are those of Lean, and no reader sees them. -/

open Lean Elab Command Distill.Core

private def samples : List (String × String) := [
  ("class Ring' (R : Type u) extends Add R, Mul R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  exists_neg : ∀ a : R, ∃ b : R, a + b = 0",
"distill def ring'
  A ring' is a set R with binary operations + and * and elements 0 and 1 such that for all a, b, c ∈ R:
  - a + b + c = a + (b + c).
  - a + b = b + a.
  - a + 0 = a.
  - There exists b such that a + b = 0."),
  ("class OrderedSet (P : Type u) extends LE P where
  refl : ∀ a : P, a ≤ a
  trans : ∀ a b c : P, a ≤ b → b ≤ c → a ≤ c",
"distill def ordered set
  An ordered set is a set P with a relation ≤ such that for all a, b, c ∈ P:
  - a ≤ a.
  - If a ≤ b and b ≤ c, then a ≤ c."),
  ("inductive Expression where\n  | zero\n  | sum (a b : Expression)\n  | power (a : Expression) (n : Int)",
"distill def expressions
  The expressions are defined inductively by the following rules:
  - Zero is an expression.
  - If a and b are expressions, then sum(a, b) is an expression.
  - If a is an expression and n is an integer, then power(a, n) is an expression.
  These are the only expressions.")]

run_cmd do
  let mut wrong := #[]
  for (lean, expected) in samples do
    let doc ← Reasons.inspect s!"open Distill\n{lean}"
    let some d := doc.declarations[0]? | throwError "nothing to say about {lean}"
    let english := d.fullEnglish?.getD ""
    let isExact := d.englishHeader?.any (· matches .exact ..)
    if english != expected || !isExact then wrong := wrong.push s!"{lean}\n\nis said as\n\n{english}\n({if isExact then "the same" else "not the same"})"
  unless wrong.isEmpty do throwError "{"\n\n".intercalate wrong.toList}"

end Distill.Tests.Textbook
