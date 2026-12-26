import Distill.Course
open Distill Distill.English

/-! # Welcome to Distill

Everything here is checked while you type, so change something and see what happens. A theorem has a title, what it says, the word "proof", and sentences that end with a full stop. Click on a sentence to edit it. Point at a word such as "even" to see what it means. -/

distill theorem sum of evens
  Let m and n be even integers. Then m + n is even.
proof
  Since m is even, m = 2a for some integer a.
  Since n is even, n = 2b for some integer b.
  Then m + n = 2(a + b). Hence m + n is even.

/-! ## Contrapositive and contradiction

You can prove the contrapositive, or suppose the opposite and end with "This is a contradiction." -/

distill theorem even squares
  Let n be an integer. If n^2 is even, then n is even.
proof
  We prove the contrapositive. Suppose that n is odd.
  Then n = 2k + 1 for some integer k.
  So n^2 = 2(2k^2 + 2k) + 1. Hence n^2 is odd.

/-! ## Cases

Cases have a number and what is so in them. -/

distill theorem a product of neighbours
  Let n be an integer. Then n(n + 1) is even.
proof
  Case 1: n is even. Then n = 2k for some integer k. So n(n + 1) = 2(k(n + 1)). Hence n(n + 1) is even.
  Case 2: n is odd. Then n = 2k + 1 for some integer k. So n(n + 1) = 2(n(k + 1)). Hence n(n + 1) is even.

/-! ## Induction

An induction has a base case and an inductive step. -/

distill theorem small powers
  For every natural number n, n < 2^n.
proof
  We use induction on n.
  Base case: 0 < 1 = 2^0.
  Inductive step: Suppose that k < 2^k. Then k + 1 < 2^k + 1 ≤ 2^k + 2^k = 2^(k + 1).

/-! ## Sets and functions

For symbols, type `\in`, `\subseteq`, `\cap`, `\cup`, `\to` or `\emptyset`, and then a space. -/

distill theorem intersection with a subset
  Let A and B be sets. If A ⊆ B, then A ∩ B = A.
proof
  Suppose that A ⊆ B. We show both inclusions.
  Let x ∈ A ∩ B. Then x ∈ A.
  Let x ∈ A. Since A ⊆ B, x ∈ B. Hence x ∈ A ∩ B.

distill theorem composition of injections
  If f : A → B and g : B → C are injective, then g ∘ f is injective.
proof
  Suppose that f and g are injective.
  Let x, y ∈ A. Suppose that g(f(x)) = g(f(y)).
  Since g is injective, f(x) = f(y). Since f is injective, x = y.

/-! ## Words of your own

You can define words of your own, and use them from there on. -/

distill def threeven
  An integer n is threeven if n = 3 * k for some integer k.

distill theorem sum of threevens
  Let m and n be integers. If m and n are threeven, then m + n is threeven.
proof
  Suppose that m and n are threeven.
  Then m = 3 * a for some integer a, and n = 3 * b for some integer b.
  Hence m + n = 3 * (a + b). Therefore, m + n is threeven.

/-! ## Lean

"Split" shows the Lean beside the English. A proof can also be written in Lean, and Distill says it in English. -/

theorem and_swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  have hP : P := h.left
  have hQ : Q := h.right
  exact ⟨hQ, hP⟩

/-! ## Your turn

If a sentence is not read, Distill says what to write instead. If that does not help, choose File, and then "Report a problem…". Now write your own: choose "Blank document" in the list at the top. The question mark brings you back here. -/
