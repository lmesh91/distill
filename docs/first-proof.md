# Your first proof in Distill

One page for people who know what a proof is, and have not used Distill. Nothing here needs Lean. To begin, open a blank document in the editor ([how to try it](try-it.md)), and paste an example below its first two lines.

## What it looks like

```
distill theorem sum of evens
  Let m and n be even integers. Then m + n is even.
proof
  Since m is even, m = 2a for some integer a.
  Since n is even, n = 2b for some integer b.
  Then m + n = 2(a + b).
  Hence m + n is even.
```

- The first line gives the theorem a **title**. You can cite it in a later proof: "By sum of evens, …".
- What it says comes next, then the word `proof`, then the proof. Each sentence ends with a full stop.
- "Verified" means that Lean has checked every step. A step that does not follow, or that is too large, is marked where it is, and the ones after it are still checked.

## The common ways to prove something

By contrapositive or by contradiction, begin with a sentence that says so:

```
distill theorem even squares
  Let n be an integer. If n^2 is even, then n is even.
proof
  We prove the contrapositive.
  Suppose that n is odd.
  Then n = 2k + 1 for some integer k.
  So n^2 = 2(2k^2 + 2k) + 1.
  Hence n^2 is odd.
```

By induction:

```
distill theorem divisible by three
  For every natural number n, 3 divides n^3 + 2n.
proof
  We proceed by induction on n.
  Base case: 0^3 + 2 * 0 = 0 = 3 * 0. So 3 divides 0^3 + 2 * 0.
  Inductive step: Suppose that 3 divides k^3 + 2k.
  Then k^3 + 2k = 3m for some natural number m.
  So (k + 1)^3 + 2(k + 1) = 3m + 3k^2 + 3k + 3 = 3(m + k^2 + k + 1).
  Hence 3 divides (k + 1)^3 + 2(k + 1).
```

For sets, take an element, and use cases for a union:

```
distill theorem one distributive law
  Let A, B and C be sets. Then (A ∩ B) ∪ (A ∩ C) ⊆ A ∩ (B ∪ C).
proof
  Let x ∈ (A ∩ B) ∪ (A ∩ C).
  Case 1: x ∈ A ∩ B. Then x ∈ A and x ∈ B. So x ∈ A ∩ (B ∪ C).
  Case 2: x ∈ A ∩ C. Then x ∈ A and x ∈ C. So x ∈ A ∩ (B ∪ C).
```

For functions and relations:

```
distill theorem composition of injections
  If f : A → B and g : B → C are injective, then g ∘ f is injective.
proof
  Suppose that f : A → B and g : B → C are injective.
  Let x, y ∈ A. Suppose that g(f(x)) = g(f(y)).
  Since g is injective, f(x) = f(y).
  Since f is injective, x = y.
```

## What to write instead

Distill reads many ways to say something, but not all of English. Some it leaves out on purpose, because they can be read in two ways. It then says how far it came. These come up most:

| Not read                                   | Write                                                |
| ------------------------------------------ | ---------------------------------------------------- |
| Let n be even. If n > 0, so is n^2.        | Let n be even. If n > 0, then n^2 > 0.               |
| Let n be an integer, which is even.        | Let n be an even integer.                            |
| Consider integers a and b with a < b.      | Let a and b be integers with a < b.                  |
| There exists n > 0, n ∈ ℤ.                 | There exists n ∈ ℤ such that n > 0.                  |
| Suppose that A is not a subset of a set X. | Let X be a set. Suppose that A is not a subset of X. |

Signs: type `\in` or `\subseteq` and a space for ∈ and ⊆. A proof in LaTeX can be pasted, and its signs are changed on the way.

The words of a first course, such as "even", "prime", "power set", "preimage", "bijective" and "transitive", come with `import Distill.Course` at the top, which a blank document has. If your course defines one in another way, [define it yourself](new-project.md) in the document. Your own word counts then, and the others stay. [All sentences that are read](sentences.md) are on a page of their own.

## When something goes wrong

- **A sentence that is right and not read**, or a message that does not help: [tell us](https://github.com/lmesh91/distill/issues/new?template=sentence.yml), with the sentence. These reports decide what is added next.
- **A proof that is wrong and "Verified"** is the most serious mistake there can be. Please report it, too. First see how Distill has read the theorem: the Lean beside it says exactly what was proved.
