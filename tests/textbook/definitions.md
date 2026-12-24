# Definitions as a textbook has them

Distill's sentences for definitions are designed from these, and not from what Lean's declarations look like. The question for each is
whether a professor could put it into lecture notes as it is. Under each definition is what it has to be in Lean, which can be several
declarations. Where Lean needs a name, such as `add_assoc`, the text does not show it.

A definition with the mark "reads" is checked by `Tests/Textbook.lean`: it is read, it is what the Lean below it says, and the Lean is
shown as this text. The others are what comes next.

## Field

A field is a set K with binary operations + and · and distinct elements 0 and 1 such that for all a, b, c ∈ K:

Addition.

- (a + b) + c = a + (b + c).
- a + b = b + a.
- a + 0 = a.
- There exists x ∈ K such that a + x = 0.

Multiplication.

- (a · b) · c = a · (b · c).
- a · b = b · a.
- a · 1 = a.
- If a ≠ 0, then there exists x ∈ K such that a · x = 1.

Distributivity.

- a · (b + c) = a · b + a · c.

In Lean: a class on a type `K` that extends `Add K`, `Mul K`, `Zero K` and `One K`, with ten laws. Also: the same with the operations as
parameters of a class of laws, and a structure of operations followed by the instances that give them their symbols. Afterwards one can
write "Let K be a field. Let a, b ∈ K."

## Group

A group is a set G with a binary operation ·, an element 1 and a unary operation ⁻¹ such that for all a, b, c ∈ G:

- (a · b) · c = a · (b · c).
- a · 1 = a and 1 · a = a.
- a · a⁻¹ = 1 and a⁻¹ · a = 1.

A group G is abelian if a · b = b · a for all a, b ∈ G.

## Natural numbers

The natural numbers are defined inductively by the following rules:

- 0 is a natural number.
- If n is a natural number, then its successor S(n) is a natural number.

These are the only natural numbers.

In Lean: an inductive type with two constructors, one with a symbol, and words for `S`.

## Binary trees

Binary trees are defined inductively by the following rules:

- The empty tree is a binary tree.
- If l and r are binary trees and n is a natural number, then node(l, n, r) is a binary tree.

These are the only binary trees.

## Reachable

Let R be a relation on a set A. The reflexive transitive closure of R is the relation R* on A that is defined inductively by the following rules:

- For every a ∈ A, a R* a.
- If a R* b and b R c, then a R* c.

## Equivalence relation

An equivalence relation on a set A is a relation ~ on A such that for all a, b, c ∈ A:

- a ~ a.
- If a ~ b, then b ~ a.
- If a ~ b and b ~ c, then a ~ c.

## Partial order

A partially ordered set is a set P with a relation ≤ such that for all a, b, c ∈ P:

- a ≤ a.
- If a ≤ b and b ≤ a, then a = b.
- If a ≤ b and b ≤ c, then a ≤ c.

## Metric space

A metric space is a set X with a function d: X × X → ℝ such that for all x, y, z ∈ X:

- d(x, y) = 0 if and only if x = y.
- d(x, y) = d(y, x).
- d(x, z) ≤ d(x, y) + d(y, z).

## Interval

An interval consists of integers a and b such that a ≤ b.

## Point

A point consists of integers x and y. The sum of two points p and q is the point (p.x + q.x, p.y + q.y).

In Lean: a structure and an instance of `Add`.

## Homomorphism

Let G and H be groups. A homomorphism from G to H is a function f: G → H such that f(a · b) = f(a) · f(b) for all a, b ∈ G.

## Vector space

Let K be a field. A vector space over K is an abelian group V with a scalar multiplication · : K × V → V such that for all a, b ∈ K and
v, w ∈ V:

- a · (v + w) = a · v + a · w.
- (a + b) · v = a · v + b · v.
- (a · b) · v = a · (b · v).
- 1 · v = v.

## Prime

A natural number p is prime if p > 1 and for all natural numbers a and b, if p = a · b, then a = 1 or b = 1.

## Convergence

A sequence (aₙ) of real numbers converges to L if for every ε > 0, there exists N such that for all n ≥ N, |aₙ − L| < ε.
