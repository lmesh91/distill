# Definitions as a textbook has them

Distill's sentences for definitions are designed from these, and not from what Lean's declarations look like. The question for each is
whether a professor could put it into lecture notes as it is. Under each definition is what it has to be in Lean, which can be several
declarations. Where Lean needs a name, such as `add_assoc`, the text does not show it.

`Tests/Textbook.lean` reads the blocks of this page that begin with ` ```text `, and nothing else is for it. A definition with Lean below it has to be read exactly as it is here, and the Lean below it has to
follow from it. The theorem in English after that uses the words and symbols of the definition as a student would, right away. One without any has to be refused still. If it is read, the test asks for the Lean, so this page always says what works.

In Lean, the operations can also be parameters of a class of laws, or a class of their own with an instance for each symbol. That is the
same definition for a reader, so it has the same text. `Tests/Textbook.lean` has both.

## Field

```text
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
```

```lean
example [Field K] : (0 : K) ≠ 1 := Field.fieldDistinct
example [Field K] (a b c : K) : a * (b + c) = a * b + a * c := Field.fieldDistributivity1 a b c
example [Field K] (a : K) (h : a ≠ 0) : ∃ x, a * x = 1 := Field.fieldMultiplication4 a h
```

```distill
distill theorem adding a product
  Let K be a field.
  Let a, b ∈ K.
  Then a · b + b = b + b · a.
proof
  By the definition of field, a · b = b · a.
  By the definition of field, a · b + b = b + a · b.
  Therefore, a · b + b = b + b · a.

distill theorem zero is not one
  Let K be a field.
  Then 0 ≠ 1.
proof
  By the definition of field, 0 ≠ 1.
```

## Group

```text
A group is a set G with a binary operation ·, an element 1 and a unary operation ⁻¹ such that for all a, b, c ∈ G:
- (a · b) · c = a · (b · c).
- a · 1 = a and 1 · a = a.
- a · a⁻¹ = 1 and a⁻¹ · a = 1.
```

```lean
example [Group G] (a : G) : a * a⁻¹ = 1 := (Group.groupLaw3 a).1
example [Group G] (a b c : G) : (a * b) * c = a * (b * c) := Group.groupLaw1 a b c
```

```distill
distill theorem regrouping
  Let G be a group.
  Let a and b be elements of G.
  Then (a · b) · 1 = a · (b · 1).
proof
  By the definition of group, (a · b) · 1 = a · (b · 1).
```

## Abelian group

```text
A group G is abelian if a · b = b · a for all a, b ∈ G.
```

## Natural numbers

```text
The natural numbers are defined inductively by the following rules:
- 0 is a natural number.
- If n is a natural number, then its successor S(n) is a natural number.
These are the only natural numbers.
```

```lean
example : NaturalNumber := .S (.S .zero)
example (n : NaturalNumber) : n = .zero ∨ ∃ m, n = .S m := by cases n <;> simp
```

```distill
distill theorem same successor
  Let n be a natural number.
  Suppose that S(n) = S(0).
  Then n = 0.
proof
  Then n = 0.
```

## Binary trees

```text
The binary trees are defined inductively by the following rules:
- The empty tree is a binary tree.
- If l and r are binary trees and n is a natural number, then node(l, n, r) is a binary tree.
These are the only binary trees.
```

```lean
example : BinaryTree := .node .emptyTree (3 : Nat) .emptyTree
```

```distill
distill theorem same left tree
  Let t be a binary tree.
  Suppose that node(t, 1, emptyTree) = node(emptyTree, 1, emptyTree).
  Then t = emptyTree.
proof
  Then t = emptyTree.
```

## Reachable

```text
Let R be a relation on a set A. The reflexive transitive closure of R is the relation R* on A that is defined inductively by the following rules:
- For every a ∈ A, a R* a.
- If a R* b and b R c, then a R* c.
```

## Equivalence relation

```text
An equivalence relation on a set A is a relation ~ on A such that for all a, b, c ∈ A:
- a ~ a.
- If a ~ b, then b ~ a.
- If a ~ b and b ~ c, then a ~ c.
```

## Partially ordered set

```text
A partially ordered set is a set P with a relation ≤ such that for all a, b, c ∈ P:
- a ≤ a.
- If a ≤ b and b ≤ a, then a = b.
- If a ≤ b and b ≤ c, then a ≤ c.
```

```lean
example [PartiallyOrderedSet P] (a b : P) (h : a ≤ b) (k : b ≤ a) : a = b := PartiallyOrderedSet.partiallyOrderedSetLaw2 a b h k
```

```distill
distill theorem three elements
  Let P be a partially ordered set.
  Let a, b, c ∈ P.
  Suppose that a ≤ b and b ≤ c.
  Then a ≤ c.
proof
  By the definition of partially ordered set, a ≤ c.
```

## Metric space

```text
A metric space is a set X with a function d: X × X → ℝ such that for all x, y, z ∈ X:
- d(x, y) = 0 if and only if x = y.
- d(x, y) = d(y, x).
- d(x, z) ≤ d(x, y) + d(y, z).
```

## Interval

```text
An interval consists of integers a and b such that a ≤ b.
```

```lean
example : Interval := { a := 1, b := 2, law := by decide }
example (I : Interval) : I.a ≤ I.b := I.law
```

```distill
distill theorem ends of an interval
  Let I be an interval.
  Then I.a ≤ I.b.
proof
  By the definition of interval, I.a ≤ I.b.
```

## Point

```text
A point consists of integers x and y.
```

```lean
example : Point := { x := 1, y := -1 }
```

```distill
distill theorem same first coordinate
  Let p and q be points.
  Suppose that p = q.
  Then p.x = q.x.
proof
  Since p = q, p.x = q.x.
```

## Sum of points

```text
The sum of two points p and q is the point (p.x + q.x, p.y + q.y).
```

## Homomorphism

```text
Let G and H be groups. A homomorphism from G to H is a function f: G → H such that f(a · b) = f(a) · f(b) for all a, b ∈ G.
```

## Vector space

```text
Let K be a field. A vector space over K is an abelian group V with a scalar multiplication · : K × V → V such that for all a, b ∈ K and
v, w ∈ V:
- a · (v + w) = a · v + a · w.
- (a + b) · v = a · v + b · v.
- (a · b) · v = a · (b · v).
- 1 · v = v.
```

## Prime

```text
A natural number p is prime if p > 1 and for all natural numbers a and b, if p = a · b, then a = 1 or b = 1.
```

```lean
example : prime 2 := ⟨by decide, fun a b h => by
  have ha : a ≤ 2 := Nat.le_of_dvd (by decide) ⟨b, h⟩
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases this with rfl | rfl | rfl <;> omega⟩
example : ¬ prime 1 := fun h => by have := h.1; omega
example : ¬ prime 6 := fun h => by have := h.2 2 3 rfl; omega
```

```distill
distill theorem a prime is not 1
  Let p be a natural number.
  Suppose that p is prime.
  Then p > 1.
proof
  By the definition of prime, p > 1.
```

## Convergence

```text
A sequence (aₙ) of real numbers converges to L if for every ε > 0, there exists N such that for all n ≥ N, |aₙ − L| < ε.
```
