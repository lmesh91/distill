# A gallery of ordinary proofs

Written by `lean/mathlib/gallery.py` from `DistillMathlib/Gallery.lean` and `DistillMathlib/Gallery/`;
do not edit. The Lean is what a person wrote, and the English is what Distill shows for it.
185 of 185 are explained in full.

## Numbers

### even_square

```lean
theorem even_square {n : ℤ} (h : Even n) : Even (n ^ 2) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k ^ 2, by rw [hk]; ring⟩
```

Let $n$ be an integer. Suppose that $n$ is even. Then $n^{2}$ is even.

*Proof.*

- Since $n$ is even, we can choose $k$ such that $n = k + k$.
- We show that $n^{2}$ is even.
  - We have $n^{2}$ $=$ $(k + k)^{2}$ (since $n = k + k$) $=$ $2 k^{2} + 2 k^{2}$ (by algebra).
  - Since $n^{2} = 2 k^{2} + 2 k^{2}$, $n^{2}$ is even by the definition of even.

### odd_add_odd

```lean
theorem odd_add_odd {m n : ℤ} (hm : Odd m) (hn : Odd n) : Even (m + n) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  use a + b + 1
  ring
```

Let $m$ and $n$ be integers. Suppose that $m$ and $n$ are odd. Then $m + n$ is even.

*Proof.*

- Since $m$ is odd, we can choose $a$ such that $m = 2 a + 1$.
- Since $n$ is odd, we can choose $b$ such that $n = 2 b + 1$.
- By the definition of even, it suffices to show that $2 a + 1 + (2 b + 1) = a + b + 1 + (a + b + 1)$.
- By algebra, $2 a + 1 + (2 b + 1) = a + b + 1 + (a + b + 1)$.
  - We have $2 a + 1 + (2 b + 1)$ $=$ $2 + a \cdot 2 + b \cdot 2$ $=$ $a + b + 1 + (a + b + 1)$.

### dvd_transitive

```lean
theorem dvd_transitive {a b c : ℕ} (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  rcases h with ⟨m, rfl⟩
  rcases k with ⟨n, rfl⟩
  exact ⟨m * n, by ring⟩
```

Let $a$, $b$, and $c$ be natural numbers. Suppose that $a \mid b$ and $b \mid c$. Then $a \mid c$.

*Proof.*

- Since $a \mid b$, we can choose $m$ such that $b = a m$.
- Since $a m \mid c$, we can choose $n$ such that $c = a m n$.
- We show that $a \mid a m n$.
  - We have that $a m n = a (m n)$ by algebra.
    - We have $a m n$ $=$ $a (m n)$.
  - Therefore, $a \mid a m n$ by the definition of divisibility.

### even_or_odd'

```lean
theorem even_or_odd' (n : ℕ) : (∃ k, n = 2 * k) ∨ ∃ k, n = 2 * k + 1 := by
  induction n with
  | zero => left; exact ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩
    · right
      exact ⟨k, by omega⟩
    · left
      exact ⟨k + 1, by omega⟩
```

Let $n$ be a natural number. Then either there exists a natural number $k$ such that $n = 2 k$, or there exists a natural number $k$ such that $n = 2 k + 1$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - It suffices to show that there exists a natural number $k$ such that $0 = 2 k$.
  - We claim that $k = 0$ works.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - By the inductive hypothesis, we consider two cases.
  - In the case where $n = 2 k$ for some $k$:
    - It suffices to show that there exists a natural number $y$ such that $n + 1 = 2 y + 1$.
    - Take $k$.
    - Since $n = 2 k$, $n + 1 = 2 k + 1$ by arithmetic.
  - In the case where $n = 2 k + 1$ for some $k$:
    - It suffices to show that there exists a natural number $y$ such that $n + 1 = 2 y$.
    - Take $k + 1$.
    - Since $n = 2 k + 1$, $n + 1 = 2 (k + 1)$ by arithmetic.

### sum_first

```lean
theorem sum_first (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring
```

Let $n$ be a natural number. Then $2 \sum_{i = 0}^{n} i = n (n + 1)$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By simplification, $2 \sum_{i = 0}^{0} i = 0 (0 + 1)$.
    - We have $2 \sum_{i = 0}^{0} i$ $=$ $2 \sum_{x \in \{ 0 \}} x$ $=$ $2 \cdot 0$ (as a sum with one term is that term) $=$ $0$ $=$ $0 \cdot 1$ $=$ $0 (0 + 1)$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - By left distributivity, and as the last term can be taken out of the sum, since $2 \sum_{i = 0}^{n} i = n (n + 1)$, it suffices to show that $n (n + 1) + 2 (n + 1) = (n + 1) (n + 1 + 1)$.
    - We have that $2 \sum_{i = 0}^{n + 1} i = (n + 1) (n + 1 + 1)$ if and only if $2 (\sum_{x = 0}^{n} x + (n + 1)) = (n + 1) (n + 1 + 1)$ (as the last term can be taken out of the sum), if and only if $2 \sum_{x = 0}^{n} x + 2 (n + 1) = (n + 1) (n + 1 + 1)$ (by left distributivity), if and only if $n (n + 1) + 2 (n + 1) = (n + 1) (n + 1 + 1)$ (since $2 \sum_{i = 0}^{n} i = n (n + 1)$).
  - By algebra, $n (n + 1) + 2 (n + 1) = (n + 1) (n + 1 + 1)$.
    - We have $n (n + 1) + 2 (n + 1)$ $=$ $2 + n \cdot 3 + n^{2}$ $=$ $(n + 1) (n + 1 + 1)$.

### two_pow_gt

```lean
theorem two_pow_gt (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 < 2 ^ k + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by gcongr; exact Nat.one_le_two_pow
      _ = 2 ^ (k + 1) := by ring
```

Let $n$ be a natural number. Then $n < 2^{n}$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By numerical computation, $0 < 2^{0}$.
- Inductive step:
  - Suppose that the claim holds for $k$.
  - We have $k + 1$ $<$ $2^{k} + 1$ (by arithmetic, since $k < 2^{k}$) $\le$ $2^{k} + 2^{k}$ (as inequalities can be added and powers of a natural number other than $0$ are at least $1$) $=$ $2^{k + 1}$ (by algebra).
    - Suppose, for contradiction, that $2^{k} + 1 \le k + 1$.
    - Since $2^{k} + 1 \le k + 1$ and $k < 2^{k}$, we have a contradiction.
    - We have $2^{k} + 2^{k}$ $=$ $2^{k} \cdot 2$ $=$ $2^{k + 1}$.

### even_of_even_square

```lean
theorem even_of_even_square {n : ℕ} (h : Even (n ^ 2)) : Even n := by
  by_contra hn
  rw [Nat.not_even_iff_odd] at hn
  have : Odd (n ^ 2) := hn.pow
  exact absurd h (Nat.not_even_iff_odd.mpr this)
```

Let $n$ be a natural number. Suppose that $n^{2}$ is even. Then $n$ is even.

*Proof.*

- Suppose, for contradiction, that $n$ is not even.
- Then $n$ is odd.
- Therefore, $n^{2}$ is odd, as powers of an odd number are odd.
- This contradicts the fact that $n^{2}$ is even.

### no_largest

```lean
theorem no_largest : ¬ ∃ N : ℕ, ∀ n, n ≤ N := by
  rintro ⟨N, hN⟩
  have := hN (N + 1)
  omega
```

There is no natural number $N$ such that for every natural number $n$, $n \le N$.

*Proof.*

- Suppose, for contradiction, that there exists a natural number $N$ such that for every natural number $n$, $n \le N$.
- Fix such an $N$.
- Because $n \le N$ for every $n$, we have that $N + 1 \le N$.
- This is a contradiction by arithmetic.

### square_mod_three

```lean
theorem square_mod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · left; simp [pow_two, Int.mul_emod, h]
  · right; simp [pow_two, Int.mul_emod, h]
  · right; simp [pow_two, Int.mul_emod, h]
```

Let $n$ be an integer. Then $n^{2} \bmod 3 = 0$ or $n^{2} \bmod 3 = 1$.

*Proof.*

- We have that $n \bmod 3 = 0$, $n \bmod 3 = 1$, or $n \bmod 3 = 2$ by arithmetic.
  - Suppose, for contradiction, that it is not the case that $n \bmod 3 = 0$, $n \bmod 3 = 1$, or $n \bmod 3 = 2$.
  - We consider two cases.
  - In the case where $n \bmod 3 < 2$:
  - We consider two cases.
  - In the case where $n \bmod 3 < 1$:
  - We consider two cases.
  - In the case where $n \bmod 3 < 0$:
  - Because $3 \lfloor n / 3 \rfloor \le n$ and $n \bmod 3 < 2$, we have that $n \le 3 \lfloor n / 3 \rfloor + 1$.
  - Because $n \bmod 3 < 1$, $3 \lfloor n / 3 \rfloor \le n$, and $n \le 3 \lfloor n / 3 \rfloor + 1$, we have that $n = 3 \lfloor n / 3 \rfloor$.
  - Since $n = 3 \lfloor n / 3 \rfloor$ and $n \bmod 3 < 0$, we have a contradiction.
  - In the case where $0 < n \bmod 3$:
  - Since $n = 3 \lfloor n / 3 \rfloor$ and $0 < n \bmod 3$, we have a contradiction.
  - The rest is long and is not shown.
- We consider three cases.
- In the case where $n \bmod 3 = 0$:
  - It suffices to show that $n^{2} \bmod 3 = 0$.
  - Since $n \bmod 3 = 0$, $n^{2} \bmod 3 = 0$ by simplification.
    - We have $n^{2} \bmod 3$ $=$ $n \cdot n \bmod 3$ $=$ $n \bmod 3 \cdot (n \bmod 3) \bmod 3$ (as the remainder of a product depends only on the remainders of its factors) $=$ $0 (n \bmod 3) \bmod 3$ (since $n \bmod 3 = 0$) $=$ $0 \cdot 0 \bmod 3$ (since $n \bmod 3 = 0$) $=$ $0 \bmod 3$ $=$ $0$.
- In the case where $n \bmod 3 = 1$:
  - It suffices to show that $n^{2} \bmod 3 = 1$.
  - Since $n \bmod 3 = 1$, $n^{2} \bmod 3 = 1$ by simplification.
    - We have $n^{2} \bmod 3$ $=$ $n \cdot n \bmod 3$ $=$ $n \bmod 3 \cdot (n \bmod 3) \bmod 3$ (as the remainder of a product depends only on the remainders of its factors) $=$ $1 (n \bmod 3) \bmod 3$ (since $n \bmod 3 = 1$) $=$ $1 \cdot 1 \bmod 3$ (since $n \bmod 3 = 1$) $=$ $1 \bmod 3$ $=$ $1$.
- In the case where $n \bmod 3 = 2$:
  - It suffices to show that $n^{2} \bmod 3 = 1$.
  - Since $n \bmod 3 = 2$, $n^{2} \bmod 3 = 1$ by simplification.
    - We have $n^{2} \bmod 3$ $=$ $n \cdot n \bmod 3$ $=$ $n \bmod 3 \cdot (n \bmod 3) \bmod 3$ (as the remainder of a product depends only on the remainders of its factors) $=$ $2 (n \bmod 3) \bmod 3$ (since $n \bmod 3 = 2$) $=$ $2 \cdot 2 \bmod 3$ (since $n \bmod 3 = 2$) $=$ $1$.

## Sets and functions

### inter_distrib

```lean
theorem inter_distrib {α : Type*} (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext x
  constructor
  · rintro ⟨hA, hB | hC⟩
    · left; exact ⟨hA, hB⟩
    · right; exact ⟨hA, hC⟩
  · rintro (⟨hA, hB⟩ | ⟨hA, hC⟩)
    · exact ⟨hA, Or.inl hB⟩
    · exact ⟨hA, Or.inr hC⟩
```

Let $A$, $B$, and $C$ be sets. Then $A \cap (B \cup C) = A \cap B \cup A \cap C$.

*Proof.*

- By extensionality, it suffices to show that for every $x$, $x \in A \cap (B \cup C)$ if and only if $x \in A \cap B \cup A \cap C$.
- Let $x$ be an element of $α$.
- We show both directions.
- First, we show that if $x \in A \cap (B \cup C)$ then $x \in A \cap B \cup A \cap C$.
  - Suppose that $x \in A \cap (B \cup C)$.
  - We consider two cases.
  - In the case where $x \in A$ and $x \in B$:
    - By the definition of union, it suffices to show that $x \in A \cap B$.
    - Since $x \in A$ and $x \in B$, $x \in A \cap B$ by the definition of intersection.
  - In the case where $x \in A$ and $x \in C$:
    - By the definition of union, it suffices to show that $x \in A \cap C$.
    - Since $x \in A$ and $x \in C$, $x \in A \cap C$ by the definition of intersection.
- Next, we show that if $x \in A \cap B \cup A \cap C$ then $x \in A \cap (B \cup C)$.
  - Suppose that $x \in A \cap B \cup A \cap C$.
  - We consider two cases.
  - In the case where $x \in A$ and $x \in B$:
    - We show that $x \in A \cap (B \cup C)$.
      - Because $x \in B$, we have that $x \in B \cup C$ by the definition of union.
      - Since $x \in A$ and $x \in B \cup C$, $x \in A \cap (B \cup C)$ by the definition of intersection.
  - In the case where $x \in A$ and $x \in C$:
    - We show that $x \in A \cap (B \cup C)$.
      - Because $x \in C$, we have that $x \in B \cup C$ by the definition of union.
      - Since $x \in A$ and $x \in B \cup C$, $x \in A \cap (B \cup C)$ by the definition of intersection.

### comp_injective

```lean
theorem comp_injective {α β γ : Type*} {f : α → β} {g : β → γ} (hg : Injective g) (hf : Injective f) :
    Injective (g ∘ f) := by
  intro x y h
  apply hf
  apply hg
  exact h
```

Let $f$ be a function from $α$ to $β$. Let $g$ be a function from $β$ to $γ$. Suppose that $g$ and $f$ are injective. Then $g \circ f$ is injective.

*Proof.*

- Let $x$ and $y$ be elements of $α$ and suppose that $(g \circ f)(x) = (g \circ f)(y)$.
  - By the definition of injective, it suffices to show that for every $x$ and $y$, if $(g \circ f)(x) = (g \circ f)(y)$ then $x = y$.
- Since $f$ is injective, it suffices to show that $f(x) = f(y)$.
- Since $g$ is injective, it suffices to show that $g(f(x)) = g(f(y))$.
- We already know that $g(f(x)) = g(f(y))$, which is what we needed to show.

### comp_surjective

```lean
theorem comp_surjective {α β γ : Type*} {f : α → β} {g : β → γ} (hg : Surjective g)
    (hf : Surjective f) : Surjective (g ∘ f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  use x
  rw [comp_apply, hx, hy]
```

Let $f$ be a function from $α$ to $β$. Let $g$ be a function from $β$ to $γ$. Suppose that $g$ and $f$ are surjective. Then $g \circ f$ is surjective.

*Proof.*

- Let $z$ be an element of $γ$.
  - By the definition of surjective, it suffices to show that for every $z$, there exists $a$ such that $(g \circ f)(a) = z$.
- Since $g$ is surjective, we can choose $y$ such that $g(y) = z$.
- Since $f$ is surjective, we can choose $x$ such that $f(x) = y$.
- Take $a = x$.
- We have $(g \circ f)(x)$ $=$ $g(f(x))$ $=$ $g(y)$ (since $f(x) = y$) $=$ $z$ (by assumption).

### image_of_union

```lean
theorem image_of_union {α β : Type*} (f : α → β) (A B : Set α) : f '' (A ∪ B) = f '' A ∪ f '' B := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩
```

Let $f$ be a function from $α$ to $β$. Let $A$ and $B$ be sets of elements of $α$. Then $f(A \cup B) = f(A) \cup f(B)$.

*Proof.*

- By extensionality, it suffices to show that for every $y$, $y \in f(A \cup B)$ if and only if $y \in f(A) \cup f(B)$.
- Let $y$ be an element of $β$.
- We show both directions.
- First, we show that if $y \in f(A \cup B)$ then $y \in f(A) \cup f(B)$.
  - Suppose that $y \in f(A \cup B)$.
  - We consider two cases.
  - In the case where $x \in A$ and $y = f(x)$ for some $x$:
    - We show that $f(x) \in f(A) \cup f(B)$.
      - Because $x \in A$, we have that $f(x) \in f(A)$ by the definition of image.
      - Therefore, $f(x) \in f(A) \cup f(B)$ by the definition of union.
  - In the case where $x \in B$ and $y = f(x)$ for some $x$:
    - We show that $f(x) \in f(A) \cup f(B)$.
      - Because $x \in B$, we have that $f(x) \in f(B)$ by the definition of image.
      - Therefore, $f(x) \in f(A) \cup f(B)$ by the definition of union.
- Next, we show that if $y \in f(A) \cup f(B)$ then $y \in f(A \cup B)$.
  - Suppose that $y \in f(A) \cup f(B)$.
  - We consider two cases.
  - In the case where $x \in A$ and $f(x) = y$ for some $x$:
    - We show that $f(x) \in f(A \cup B)$.
      - Because $x \in A$, we have that $x \in A \cup B$ by the definition of union.
      - Therefore, $f(x) \in f(A \cup B)$ by the definition of image.
  - In the case where $x \in B$ and $f(x) = y$ for some $x$:
    - We show that $f(x) \in f(A \cup B)$.
      - Because $x \in B$, we have that $x \in A \cup B$ by the definition of union.
      - Therefore, $f(x) \in f(A \cup B)$ by the definition of image.

### subset_preimage_image

```lean
theorem subset_preimage_image {α β : Type*} (f : α → β) (A : Set α) : A ⊆ f ⁻¹' (f '' A) := by
  intro x hx
  exact ⟨x, hx, rfl⟩
```

Let $f$ be a function from $α$ to $β$. Let $A$ be a set of elements of $α$. Then $A \subseteq f^{-1}(f(A))$.

*Proof.*

- Let $x \in A$.
  - By the definition of subset, it suffices to show that for every $x \in A$, $x \in f^{-1}(f(A))$.
- Then $x \in f^{-1}(f(A))$ by the definition of preimage.

### cantor

```lean
theorem cantor {α : Type*} (f : α → Set α) : ¬ Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf {x | x ∉ f x}
  have h : a ∈ f a ↔ a ∉ f a := by
    constructor
    · intro h
      rw [ha] at h
      exact h
    · intro h
      rw [ha]
      exact h
  tauto
```

Let $f$ be a function from $α$ to sets of elements of $α$. Then $f$ is not surjective.

*Proof.*

- Suppose, for contradiction, that $f$ is surjective.
- Then we can choose $a$ such that $f(a) = \{x \mid x \notin f(x)\}$.
- We show that $a \in f(a)$ if and only if $a \notin f(a)$.
  - We show both directions.
  - First, we show that if $a \in f(a)$ then $a \notin f(a)$.
    - Suppose that $a \in f(a)$.
    - Because $f(a) = \{x \mid x \notin f(x)\}$ and $a \in f(a)$, we have that $a \in \{x \mid x \notin f(x)\}$.
    - We already know that $a \notin f(a)$, which is what we needed to show.
  - Next, we show that if $a \notin f(a)$ then $a \in f(a)$.
    - Suppose that $a \notin f(a)$.
    - Since $f(a) = \{x \mid x \notin f(x)\}$, it suffices to show that $a \in \{x \mid x \notin f(x)\}$.
    - We already know that $a \in \{x \mid x \notin f(x)\}$, which is what we needed to show.
- This contradicts the fact that $a \in f(a)$ if and only if $a \notin f(a)$ by logic.

### disjoint_of_subset

```lean
theorem disjoint_of_subset {α : Type*} {A B C : Set α} (h : A ⊆ B) (hBC : B ∩ C = ∅) : A ∩ C = ∅ := by
  by_contra hne
  obtain ⟨x, hxA, hxC⟩ := nonempty_iff_ne_empty.mpr hne
  have hx : x ∈ B ∩ C := ⟨h hxA, hxC⟩
  rw [hBC] at hx
  exact hx
```

Let $A$, $B$, and $C$ be sets. Suppose that $A \subseteq B$ and $B \cap C = \emptyset$. Then $A \cap C = \emptyset$.

*Proof.*

- Suppose, for contradiction, that $A \cap C \neq \emptyset$.
- Then we can choose $x \in A$ such that $x \in C$.
- Because $A \subseteq B$, $x \in A$, and $x \in C$, we have that $x \in B \cap C$ by the definition of intersection.
- Because $B \cap C = \emptyset$ and $x \in B \cap C$, we have that $x \in \emptyset$.
- This is a contradiction.

## Analysis

### limit_unique

```lean
theorem limit_unique {a : ℕ → ℝ} {L M : ℝ} (hL : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε)
    (hM : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - M| < ε) : L = M := by
  by_contra h
  have hpos : 0 < |L - M| / 2 := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    linarith
  obtain ⟨N₁, h₁⟩ := hL _ hpos
  obtain ⟨N₂, h₂⟩ := hM _ hpos
  have h₃ := h₁ (max N₁ N₂) (le_max_left _ _)
  have h₄ := h₂ (max N₁ N₂) (le_max_right _ _)
  have h₅ : |L - M| ≤ |a (max N₁ N₂) - L| + |a (max N₁ N₂) - M| := by
    rw [abs_sub_comm (a _) L]
    exact abs_sub_le _ _ _
  linarith
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ and $M$ be real numbers. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - M| < ε$. Then $L = M$.

*Proof.*

- Suppose, for contradiction, that $L \neq M$.
- We show that $0 < \frac{|L - M|}{2}$.
  - Because $L \neq M$, we have that $0 < |L - M|$, as $|x| > 0$ for every $x \neq 0$.
  - Therefore, $0 < \frac{|L - M|}{2}$ by linear arithmetic.
    - Suppose, for contradiction, that $\frac{|L - M|}{2} \le 0$.
    - Adding $0 < |L - M|$ and $2$ times $\frac{|L - M|}{2} \le 0$ gives a contradiction.
- By assumption, since $0 < \frac{|L - M|}{2}$, we can choose $N_{1}$ such that for every $n \ge N_{1}$, $|a(n) - L| < \frac{|L - M|}{2}$.
- By assumption, since $0 < \frac{|L - M|}{2}$, we can choose $N_{2}$ such that for every $n \ge N_{2}$, $|a(n) - M| < \frac{|L - M|}{2}$.
- We have that $|a(\max(N_{1}, N_{2})) - L| < \frac{|L - M|}{2}$ by the choice of $N_{1}$.
- We have that $|a(\max(N_{1}, N_{2})) - M| < \frac{|L - M|}{2}$ by the choice of $N_{2}$.
- We have that $|L - M| \le |a(\max(N_{1}, N_{2})) - L| + |a(\max(N_{1}, N_{2})) - M|$ by the triangle inequality, as $|a - b| = |b - a|$.
  - We have that $|L - M| \le |a(\max(N_{1}, N_{2})) - L| + |a(\max(N_{1}, N_{2})) - M|$ if and only if $|L - M| \le |L - a(\max(N_{1}, N_{2}))| + |a(\max(N_{1}, N_{2})) - M|$ (as $|a - b| = |b - a|$).
- Since $|a(\max(N_{1}, N_{2})) - L| < \frac{|L - M|}{2}$ and $|a(\max(N_{1}, N_{2})) - M| < \frac{|L - M|}{2}$, we have a contradiction by linear arithmetic.
  - Adding $2$ times $|a(\max(N_{1}, N_{2})) - L| < \frac{|L - M|}{2}$, $2$ times $|a(\max(N_{1}, N_{2})) - M| < \frac{|L - M|}{2}$, and $2$ times $|L - M| \le |a(\max(N_{1}, N_{2})) - L| + |a(\max(N_{1}, N_{2})) - M|$ gives a contradiction.

### limit_add

```lean
theorem limit_add {a b : ℕ → ℝ} {L M : ℝ} (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε)
    (hb : ∀ ε > 0, ∃ N, ∀ n ≥ N, |b n - M| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n + b n - (L + M)| < ε := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h₃ := h₁ n (le_trans (le_max_left _ _) hn)
  have h₄ := h₂ n (le_trans (le_max_right _ _) hn)
  calc |a n + b n - (L + M)| = |(a n - L) + (b n - M)| := by ring_nf
    _ ≤ |a n - L| + |b n - M| := abs_add_le _ _
    _ < ε := by linarith
```

Let $a$ and $b$ be functions from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ and $M$ be real numbers. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|b(n) - M| < ε$. Then for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) + b(n) - (L + M)| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- By assumption, since $ε > 0$, we can choose $N_{1}$ such that for every $n \ge N_{1}$, $|a(n) - L| < \frac{ε}{2}$.
- By assumption, since $ε > 0$, we can choose $N_{2}$ such that for every $n \ge N_{2}$, $|b(n) - M| < \frac{ε}{2}$.
- Take $N = \max(N_{1}, N_{2})$.
- Let $n \ge \max(N_{1}, N_{2})$ be a natural number.
- Because $n \ge \max(N_{1}, N_{2})$, we have that $|a(n) - L| < \frac{ε}{2}$ by the choice of $N_{1}$.
- Because $n \ge \max(N_{1}, N_{2})$, we have that $|b(n) - M| < \frac{ε}{2}$ by the choice of $N_{2}$.
- We have $|a(n) + b(n) - (L + M)|$ $=$ $|a(n) - L + (b(n) - M)|$ (by algebra) $\le$ $|a(n) - L| + |b(n) - M|$ (by the triangle inequality) $<$ $ε$ (by linear arithmetic, since $|a(n) - L| < \frac{ε}{2}$ and $|b(n) - M| < \frac{ε}{2}$).
  - We have $|a(n) + b(n) - (L + M)|$ $=$ $|a(n) + b(n) - L + M (-1) + 0|$ $=$ $|a(n) + b(n) - L + (-(M \cdot 1)) + 0|$ $=$ $|a(n) + b(n) - L + (-M) + 0|$ $=$ $|a(n) + b(n) - L - M + 0|$ $=$ $|a(n) + b(n) - L - M|$ $=$ $|a(n) + b(n) - L - M + 0|$ $=$ $|a(n) + b(n) - L + (-M) + 0|$ $=$ $|a(n) + b(n) - L + (-(M \cdot 1)) + 0|$.
  - The rest is long and is not shown.
  - Suppose, for contradiction, that $ε \le |a(n) - L| + |b(n) - M|$.
  - Adding $2$ times $|a(n) - L| < \frac{ε}{2}$, $2$ times $|b(n) - M| < \frac{ε}{2}$, and $2$ times $ε \le |a(n) - L| + |b(n) - M|$ gives a contradiction.

### zero_of_small

```lean
theorem zero_of_small {x : ℝ} (h : ∀ ε > 0, |x| < ε) : x = 0 := by
  by_contra hx
  have := h |x| (abs_pos.mpr hx)
  exact lt_irrefl _ this
```

Let $x$ be a real number. Suppose that for every $ε > 0$, $|x| < ε$. Then $x = 0$.

*Proof.*

- Suppose, for contradiction, that $x \neq 0$.
- Because $x \neq 0$, and for every $ε > 0$, $|x| < ε$, we have that $|x| < |x|$, as $|x| > 0$ for every $x \neq 0$.
- This is a contradiction.

### am_gm

```lean
theorem am_gm (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  have h : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  linarith [sub_sq x y]
```

Let $x$ and $y$ be real numbers. Then $2 x y \le x^{2} + y^{2}$.

*Proof.*

- We have that $0 \le (x - y)^{2}$, as squares are never negative.
- Therefore, $2 x y \le x^{2} + y^{2}$ by linear arithmetic.
  - Suppose, for contradiction, that $x^{2} + y^{2} < 2 x y$.
  - Adding $0 \le (x - y)^{2}$ and $x^{2} + y^{2} < 2 x y$ gives a contradiction.

### bernoulli

```lean
theorem bernoulli {x : ℝ} (hx : -1 ≤ x) (n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ 1 + x := by linarith
    have : (1 + n * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih h
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]
```

Let $x$ be a real number. Suppose that $-1 \le x$. Let $n$ be a natural number. Then $1 + n x \le (1 + x)^{n}$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By simplification, $1 + 0 x \le (1 + x)^{0}$.
    - We have that $1 + 0 x \le (1 + x)^{0}$ if and only if $1 + 0 \le (1 + x)^{0}$, if and only if $1 \le (1 + x)^{0}$, if and only if $1 \le 1$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - Because $-1 \le x$, we have that $0 \le 1 + x$ by linear arithmetic.
    - Suppose, for contradiction, that $1 + x < 0$.
    - Adding $-1 \le x$ and $1 + x < 0$ gives a contradiction.
  - Because $1 + n x \le (1 + x)^{n}$ and $0 \le 1 + x$, we have that $(1 + n x) (1 + x) \le (1 + x)^{n} (1 + x)$, as an inequality can be multiplied by a number that is not negative.
  - By simplification, it suffices to show that $1 + (n + 1) x \le (1 + x)^{n + 1}$.
  - It suffices to show that $1 + (n + 1) x \le (1 + x)^{n} (1 + x)$.
  - Since $(1 + n x) (1 + x) \le (1 + x)^{n} (1 + x)$, $1 + (n + 1) x \le (1 + x)^{n} (1 + x)$ by nonlinear arithmetic.
    - Suppose, for contradiction, that $(1 + x)^{n} (1 + x) < 1 + (n + 1) x$.
    - Adding $(1 + n x) (1 + x) \le (1 + x)^{n} (1 + x)$, $(1 + x)^{n} (1 + x) < 1 + (n + 1) x$, and $0 \le n x^{2}$ gives a contradiction.

### exists_root

```lean
theorem exists_root : ∃ x : ℝ, 0 ≤ x ∧ x ^ 2 = 2 := by
  refine ⟨√2, Real.sqrt_nonneg 2, ?_⟩
  exact Real.sq_sqrt (by norm_num)
```

There exists a real number $x$ such that $0 \le x$ and $x^{2} = 2$.

*Proof.*

- Take $x = \sqrt{2}$.
- We have that $0 \le \sqrt{2}$, as a square root is never negative.
- It suffices to show that $\sqrt{2}^{2} = 2$.
- Therefore, $\sqrt{2}^{2} = 2$.

### abs_cases'

```lean
theorem abs_cases' (x : ℝ) : |x| = x ∨ |x| = -x := by
  by_cases h : 0 ≤ x
  · left
    exact abs_of_nonneg h
  · right
    push_neg at h
    exact abs_of_neg h
```

Let $x$ be a real number. Then $|x| = x$ or $|x| = -x$.

*Proof.*

- We consider two cases.
- In the case where $0 \le x$:
  - It suffices to show that $|x| = x$.
  - Since $0 \le x$, $|x| = x$.
- In the case where $x < 0$:
  - It suffices to show that $|x| = -x$.
  - Therefore, $|x| = -x$.

## Algebra

### inverse_unique

```lean
theorem inverse_unique {G : Type*} [Group G] {a b : G} (h : a * b = 1) : b = a⁻¹ := by
  calc b = 1 * b := (one_mul b).symm
    _ = a⁻¹ * a * b := by rw [inv_mul_cancel]
    _ = a⁻¹ * (a * b) := mul_assoc _ _ _
    _ = a⁻¹ := by rw [h, mul_one]
```

Let $G$ be a group. Let $a$ and $b$ be elements of $G$. Suppose that $a b = 1$. Then $b = a^{-1}$.

*Proof.*

- We have $b$ $=$ $1 b$ $=$ $a^{-1} a b$ $=$ $a^{-1} (a b)$ (by associativity) $=$ $a^{-1}$ (since $a b = 1$).
  - We have $a^{-1} (a b)$ $=$ $a^{-1} \cdot 1$ (since $a b = 1$) $=$ $a^{-1}$.

### commutes_of_squares

```lean
theorem commutes_of_squares {G : Type*} [Group G] (h : ∀ g : G, g * g = 1) (a b : G) : a * b = b * a := by
  have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (h g)
  rw [← inv (a * b), mul_inv_rev, inv a, inv b]
```

Let $G$ be a group. Suppose that for every $g \in G$, $g \cdot g = 1$. Let $a$ and $b$ be elements of $G$. Then $a b = b a$.

*Proof.*

- Because $g \cdot g = 1$ for every $g \in G$, we have that for every $g \in G$, $g^{-1} = g$, as $a b = 1$ means that $a$ and $b$ are inverse to each other.
- Therefore, $a b = b a$, as the inverse of a product is the product of the inverses in the other order.
  - We have that $a b = b a$ if and only if $(a b)^{-1} = b a$ (since $g^{-1} = g$ for every $g \in G$), if and only if $b^{-1} a^{-1} = b a$ (as the inverse of a product is the product of the inverses in the other order), if and only if $b^{-1} a = b a$ (since $g^{-1} = g$ for every $g \in G$), if and only if $b a = b a$ (since $g^{-1} = g$ for every $g \in G$).

### ker_trivial

```lean
theorem ker_trivial {G H : Type*} [Group G] [Group H] (f : G →* H) (h : f.ker = ⊥) : Injective f := by
  intro x y hxy
  have : x * y⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  rw [h, Subgroup.mem_bot] at this
  exact mul_inv_eq_one.mp this
```

Let $G$ and $H$ be groups. Let $f$ be a homomorphism from $G$ to $H$. Suppose that $\ker f = \{1\}$. Then $f$ is injective.

*Proof.*

- Let $x$ and $y$ be elements of $G$ and suppose that $f(x) = f(y)$.
  - By the definition of injective, it suffices to show that for every $x$ and $y$, if $f(x) = f(y)$ then $x = y$.
- Then $x y^{-1} \in \ker f$, as homomorphisms preserve products and inverses.
  - We have that $x y^{-1} \in \ker f$ if and only if $f(x y^{-1}) = 1$, if and only if $f(x) f(y^{-1}) = 1$ (as homomorphisms preserve products), if and only if $f(x) (f(y))^{-1} = 1$ (as homomorphisms preserve inverses), if and only if $f(y) (f(y))^{-1} = 1$ (since $f(x) = f(y)$), which is true.
- Because $\ker f = \{1\}$ and $x y^{-1} \in \ker f$, we have that $x y^{-1} = 1$.
  - We have that $x y^{-1} \in \ker f$ if and only if $x y^{-1} \in \{1\}$ (since $\ker f = \{1\}$), if and only if $x y^{-1} = 1$.
- Therefore, $x = y$.

### inter_subgroup

```lean
theorem inter_subgroup {G : Type*} [Group G] (H K : Subgroup G) {x y : G} (hx : x ∈ H ∧ x ∈ K)
    (hy : y ∈ H ∧ y ∈ K) : x * y⁻¹ ∈ H ∧ x * y⁻¹ ∈ K := by
  obtain ⟨hxH, hxK⟩ := hx
  obtain ⟨hyH, hyK⟩ := hy
  constructor
  · exact H.mul_mem hxH (H.inv_mem hyH)
  · exact K.mul_mem hxK (K.inv_mem hyK)
```

Let $G$ be a group. Let $H$ and $K$ be subgroups of $G$. Let $x$ and $y$ be elements of $G$. Suppose that $x \in H$, $x \in K$, $y \in H$, and $y \in K$. Then $x y^{-1} \in H$ and $x y^{-1} \in K$.

*Proof.*

- We show both parts.
- First, we show that $x y^{-1} \in H$.
  - Because $y \in H$, we have that $y^{-1} \in H$, as subgroups are closed under inverses.
  - Since $x \in H$ and $y^{-1} \in H$, $x y^{-1} \in H$, as subgroups are closed under products.
- Next, we show that $x y^{-1} \in K$.
  - Because $y \in K$, we have that $y^{-1} \in K$, as subgroups are closed under inverses.
  - Since $x \in K$ and $y^{-1} \in K$, $x y^{-1} \in K$, as subgroups are closed under products.

## Topology and logic

### closed_inter

```lean
theorem closed_inter {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (A ∩ B) := by
  rw [← isOpen_compl_iff, compl_inter]
  exact hA.isOpen_compl.union hB.isOpen_compl
```

Let $X$ be a topological space. Let $A$ and $B$ be sets. Suppose that $A$ and $B$ are closed. Then $A \cap B$ is closed.

*Proof.*

- By De Morgan's law for intersections, and as a set is closed if and only if its complement is open, it suffices to show that $A^{c} \cup B^{c}$ is open.
  - We have that $A \cap B$ is closed if and only if $(A \cap B)^{c}$ is open (as a set is closed if and only if its complement is open), if and only if $A^{c} \cup B^{c}$ is open (by De Morgan's law for intersections).
- Because $A$ is closed, we have that $A^{c}$ is open, as a set is closed if and only if its complement is open.
- Similarly, because $B$ is closed, we have that $B^{c}$ is open, as a set is closed if and only if its complement is open.
- Since $A^{c}$ and $B^{c}$ are open, $A^{c} \cup B^{c}$ is open, as the union of two open sets is open.

### continuous_comp

```lean
theorem continuous_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} (hg : Continuous g) (hf : Continuous f) : Continuous (g ∘ f) := by
  constructor
  intro U hU
  exact (hU.preimage hg).preimage hf
```

Let $X$, $Y$, and $Z$ be topological spaces. Let $f$ be a function from $X$ to $Y$. Let $g$ be a function from $Y$ to $Z$. Suppose that $g$ and $f$ are continuous. Then $g \circ f$ is continuous.

*Proof.*

- By the definition of continuous, it suffices to show that for every $s$, if $s$ is open then $(g \circ f)^{-1}(s)$ is open.
- Let $U$ be a set of elements of $Z$ and suppose that $U$ is open.
- We show that $(g \circ f)^{-1}(U)$ is open.
  - Because $g$ is continuous and $U$ is open, we have that $g^{-1}(U)$ is open, as the preimage of an open set under a continuous function is open.
  - Since $f$ is continuous and $g^{-1}(U)$ is open, $(g \circ f)^{-1}(U)$ is open, as the preimage of an open set under a continuous function is open.

### not_forall'

```lean
theorem not_forall' {α : Type*} (P : α → Prop) (h : ¬ ∀ x, P x) : ∃ x, ¬ P x := by
  by_contra hne
  apply h
  intro x
  by_contra hx
  exact hne ⟨x, hx⟩
```

Let $P$ be a predicate on $α$. Suppose that it is not the case that for every $x$, $P(x)$. Then there exists $x$ such that $P(x)$ is false.

*Proof.*

- Suppose, for contradiction, that there is no $x$ such that $P(x)$ is false.
- Since it is not the case that for every $x$, $P(x)$, it suffices to show that for every $x$, $P(x)$.
- Let $x$ be an element of $α$.
- Suppose, for contradiction, that $P(x)$ is false.
- Then there exists $y$ such that $P(y)$ is false.
- This contradicts the fact that there is no $y$ such that $P(y)$ is false.

## Even and odd

### odd_square

```lean
theorem odd_square {n : ℤ} (h : Odd n) : Odd (n ^ 2) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k ^ 2 + 2 * k, by ring⟩
```

Let $n$ be an integer. Suppose that $n$ is odd. Then $n^{2}$ is odd.

*Proof.*

- Since $n$ is odd, we can choose $k$ such that $n = 2 k + 1$.
- We show that $(2 k + 1)^{2}$ is odd.
  - We have that $(2 k + 1)^{2} = 2 (2 k^{2} + 2 k) + 1$ by algebra.
    - We have $(2 k + 1)^{2}$ $=$ $1 + k \cdot 4 + k^{2} \cdot 4$ $=$ $2 (2 k^{2} + 2 k) + 1$.
  - Therefore, $(2 k + 1)^{2}$ is odd by the definition of odd.

### even_mul_any

```lean
theorem even_mul_any {m n : ℤ} (h : Even m) : Even (m * n) := by
  obtain ⟨k, hk⟩ := h
  use k * n
  rw [hk]
  ring
```

Let $m$ and $n$ be integers. Suppose that $m$ is even. Then $m n$ is even.

*Proof.*

- Since $m$ is even, we can choose $k$ such that $m = k + k$.
- By the definition of even, it suffices to show that $m n = k n + k n$.
- Since $m = k + k$, it suffices to show that $(k + k) n = k n + k n$.
- By algebra, $(k + k) n = k n + k n$.
  - We have $(k + k) n$ $=$ $k n \cdot 2$ $=$ $k n + k n$.

### odd_mul_odd

```lean
theorem odd_mul_odd {m n : ℤ} (hm : Odd m) (hn : Odd n) : Odd (m * n) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  refine ⟨2 * a * b + a + b, ?_⟩
  rw [ha, hb]
  ring
```

Let $m$ and $n$ be integers. Suppose that $m$ and $n$ are odd. Then $m n$ is odd.

*Proof.*

- Since $m$ is odd, we can choose $a$ such that $m = 2 a + 1$.
- Since $n$ is odd, we can choose $b$ such that $n = 2 b + 1$.
- By the definition of odd, it suffices to show that $m n = 2 (2 a b + a + b) + 1$.
- Since $m = 2 a + 1$ and $n = 2 b + 1$, it suffices to show that $(2 a + 1) (2 b + 1) = 2 (2 a b + a + b) + 1$.
  - We have that $m n = 2 (2 a b + a + b) + 1$ if and only if $(2 a + 1) n = 2 (2 a b + a + b) + 1$ (since $m = 2 a + 1$), if and only if $(2 a + 1) (2 b + 1) = 2 (2 a b + a + b) + 1$ (since $n = 2 b + 1$).
- By algebra, $(2 a + 1) (2 b + 1) = 2 (2 a b + a + b) + 1$.
  - We have $(2 a + 1) (2 b + 1)$ $=$ $1 + a \cdot 2 + a b \cdot 4 + b \cdot 2$ $=$ $2 (2 a b + a + b) + 1$.

### consecutive_even

```lean
theorem consecutive_even (n : ℤ) : Even (n * (n + 1)) := by
  rcases Int.even_or_odd n with h | h
  · exact h.mul_right (n + 1)
  · have h' : Even (n + 1) := h.add_one
    exact h'.mul_left n
```

Let $n$ be an integer. Then $n (n + 1)$ is even.

*Proof.*

- We have that $n$ is even or $n$ is odd, as every number is even or odd.
- We consider two cases.
- In the case where $n$ is even:
  - Since $n$ is even, $n (n + 1)$ is even, as a multiple of an even number is even.
- In the case where $n$ is odd:
  - Because $n$ is odd, we have that $n + 1$ is even, as the number after an odd number is even.
  - Therefore, $n (n + 1)$ is even, as a multiple of an even number is even.

### odd_of_square_odd

```lean
theorem odd_of_square_odd {n : ℤ} (h : Odd (n ^ 2)) : Odd n := by
  by_contra hn
  rw [Int.not_odd_iff_even] at hn
  obtain ⟨k, hk⟩ := hn
  have h' : Even (n ^ 2) := ⟨2 * k ^ 2, by rw [hk]; ring⟩
  exact Int.not_odd_iff_even.mpr h' h
```

Let $n$ be an integer. Suppose that $n^{2}$ is odd. Then $n$ is odd.

*Proof.*

- Suppose, for contradiction, that $n$ is not odd.
- Then $n$ is even.
- Therefore, we can choose $k$ such that $n = k + k$.
- We show that $n^{2}$ is even.
  - Since $n = k + k$, it suffices to show that $(k + k)^{2} = 2 k^{2} + 2 k^{2}$.
  - By algebra, $(k + k)^{2} = 2 k^{2} + 2 k^{2}$.
    - We have $(k + k)^{2}$ $=$ $k^{2} \cdot 4$ $=$ $2 k^{2} + 2 k^{2}$.
- Since $n^{2}$ is odd and even, we have a contradiction.

### even_sum_iff

```lean
theorem even_sum_iff {m n : ℤ} (hm : Even m) : Even (m + n) ↔ Even n := by
  constructor
  · intro h
    have := h.sub hm
    rwa [add_sub_cancel_left] at this
  · intro h
    exact hm.add h
```

Let $m$ and $n$ be integers. Suppose that $m$ is even. Then $m + n$ is even if and only if $n$ is even.

*Proof.*

- We show both directions.
- First, we show that if $m + n$ is even then $n$ is even.
  - Suppose that $m + n$ is even.
  - Because $m$ and $m + n$ are even, we have that $m + n - m$ is even, as a difference of even numbers is even.
  - We show that $n$ is even.
    - Because $m + n - m$ is even, we have that $n$ is even.
    - Therefore, $n$ is even.
- Next, we show that if $n$ is even then $m + n$ is even.
  - Suppose that $n$ is even.
  - Since $m$ and $n$ are even, $m + n$ is even, as a sum of even numbers is even.

### sum_and_difference

```lean
theorem sum_and_difference {a b : ℤ} (h : Even (a + b)) : Even (a - b) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k - b, by linarith⟩
```

Let $a$ and $b$ be integers. Suppose that $a + b$ is even. Then $a - b$ is even.

*Proof.*

- Since $a + b$ is even, we can choose $k$ such that $a + b = k + k$.
- We show that $a - b$ is even.
  - Because $a + b = k + k$, we have that $a - b = k - b + (k - b)$ by linear arithmetic.
    - We consider two cases.
    - In the case where $a - b < k - b + (k - b)$:
    - Adding $a + b = k + k$ and $a - b < k - b + (k - b)$ gives a contradiction.
    - In the case where $k - b + (k - b) < a - b$:
    - Adding $a + b = k + k$ and $k - b + (k - b) < a - b$ gives a contradiction.
  - Therefore, $a - b$ is even by the definition of even.

### square_minus_square_odd

```lean
theorem square_minus_square_odd (n : ℤ) : Odd ((n + 1) ^ 2 - n ^ 2) := by
  refine ⟨n, ?_⟩
  ring
```

Let $n$ be an integer. Then $(n + 1)^{2} - n^{2}$ is odd.

*Proof.*

- By the definition of odd, it suffices to show that $(n + 1)^{2} - n^{2} = 2 n + 1$.
- By algebra, $(n + 1)^{2} - n^{2} = 2 n + 1$.
  - We have $(n + 1)^{2} - n^{2}$ $=$ $1 + n \cdot 2$ $=$ $2 n + 1$.

## Divisibility

### dvd_linear

```lean
theorem dvd_linear {a b c : ℤ} (hb : a ∣ b) (hc : a ∣ c) (x y : ℤ) : a ∣ b * x + c * y := by
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨n, rfl⟩ := hc
  exact ⟨m * x + n * y, by ring⟩
```

Let $a$, $b$, and $c$ be integers. Suppose that $a \mid b$ and $a \mid c$. Let $x$ and $y$ be integers. Then $a \mid b x + c y$.

*Proof.*

- Since $a \mid b$, we can choose $m$ such that $b = a m$.
- Since $a \mid c$, we can choose $n$ such that $c = a n$.
- We show that $a \mid a m x + a n y$.
  - We have that $a m x + a n y = a (m x + n y)$ by algebra.
    - We have $a m x + a n y$ $=$ $a (m x + n y)$.
  - Therefore, $a \mid a m x + a n y$ by the definition of divisibility.

### dvd_squares

```lean
theorem dvd_squares {a b : ℤ} (h : a ∣ b) : a ^ 2 ∣ b ^ 2 := by
  obtain ⟨c, rfl⟩ := h
  use c ^ 2
  ring
```

Let $a$ and $b$ be integers. Suppose that $a \mid b$. Then $a^{2} \mid b^{2}$.

*Proof.*

- Since $a \mid b$, we can choose $c$ such that $b = a c$.
- By the definition of divisibility, it suffices to show that $(a c)^{2} = a^{2} c^{2}$.
- By algebra, $(a c)^{2} = a^{2} c^{2}$.
  - We have $(a c)^{2}$ $=$ $a^{2} c^{2}$.

### dvd_antisymm'

```lean
theorem dvd_antisymm' {a b : ℕ} (h : a ∣ b) (k : b ∣ a) : a = b := by
  exact Nat.dvd_antisymm h k
```

Let $a$ and $b$ be natural numbers. Suppose that $a \mid b$ and $b \mid a$. Then $a = b$.

*Proof.*

- Since $a \mid b$ and $b \mid a$, $a = b$, as two natural numbers that divide each other are equal.

### six_dvd_product

```lean
theorem six_dvd_product (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have h : 2 ∣ (k + 1) * (k + 2) := by
      rw [← even_iff_two_dvd]
      exact Nat.even_mul_succ_self (k + 1)
    obtain ⟨j, hj⟩ := h
    refine ⟨m + j, ?_⟩
    calc (k + 1) * (k + 1 + 1) * (k + 1 + 2) = k * (k + 1) * (k + 2) + 3 * ((k + 1) * (k + 2)) := by ring
      _ = 6 * m + 3 * (2 * j) := by rw [hm, hj]
      _ = 6 * (m + j) := by ring
```

Let $n$ be a natural number. Then $6 \mid n (n + 1) (n + 2)$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By simplification, $6 \mid 0 (0 + 1) (0 + 2)$.
    - We have that $6 \mid 0 (0 + 1) (0 + 2)$ if and only if $6 \mid 0 \cdot 1 (0 + 2)$, if and only if $6 \mid 0 (0 + 2)$, if and only if $6 \mid 0 \cdot 2$, if and only if $6 \mid 0$.
- Inductive step:
  - Suppose that the claim holds for $k$.
  - Since $6 \mid k (k + 1) (k + 2)$, we can choose $m$ such that $k (k + 1) (k + 2) = 6 m$.
  - We have that $2 \mid (k + 1) (k + 2)$, as one of two consecutive numbers is even.
  - Therefore, we can choose $j$ such that $(k + 1) (k + 2) = 2 j$.
  - Take $c = m + j$.
  - We have $(k + 1) (k + 1 + 1) (k + 1 + 2)$ $=$ $k (k + 1) (k + 2) + 3 ((k + 1) (k + 2))$ (by algebra) $=$ $6 m + 3 (2 j)$ (since $k (k + 1) (k + 2) = 6 m$ and $(k + 1) (k + 2) = 2 j$) $=$ $6 (m + j)$ (by algebra).
    - We have $k (k + 1) (k + 2) + 3 ((k + 1) (k + 2))$ $=$ $6 m + 3 ((k + 1) (k + 2))$ (since $k (k + 1) (k + 2) = 6 m$) $=$ $6 m + 3 (2 j)$ (since $(k + 1) (k + 2) = 2 j$).
    - We have $(k + 1) (k + 1 + 1) (k + 1 + 2)$ $=$ $6 + k \cdot 11 + k^{2} \cdot 6 + k^{3}$ $=$ $k (k + 1) (k + 2) + 3 ((k + 1) (k + 2))$.
    - We have $6 m + 3 (2 j)$ $=$ $m \cdot 6 + j \cdot 6$ $=$ $6 (m + j)$.

### not_dvd_succ

```lean
theorem not_dvd_succ {n : ℕ} (hn : 2 ≤ n) (a : ℕ) (h : n ∣ a) : ¬ n ∣ a + 1 := by
  intro h'
  have h₁ : n ∣ 1 := (Nat.dvd_add_right h).mp h'
  have h₂ : n ≤ 1 := Nat.le_of_dvd one_pos h₁
  omega
```

Let $n$ be a natural number. Suppose that $2 \le n$. Let $a$ be a natural number. Suppose that $n \mid a$. Then $n \nmid a + 1$.

*Proof.*

- Suppose, for contradiction, that $n \mid a + 1$.
- Because $n \mid a$ and $n \mid a + 1$, we have that $n \mid 1$, as a number that divides a sum and one of its terms divides the other.
- Therefore, $n \le 1$, as a divisor of a positive number is at most that number.
- This contradicts the fact that $2 \le n$ by arithmetic.

### square_mod_four

```lean
theorem square_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
```

Let $n$ be an integer. Then $n^{2} \bmod 4 = 0$ or $n^{2} \bmod 4 = 1$.

*Proof.*

- We have that $n$ is even or $n$ is odd, as every number is even or odd.
- We consider two cases.
- In the case where $n = k + k$ for some $k$:
  - It suffices to show that $(k + k)^{2} \bmod 4 = 0$.
  - We have that $(k + k)^{2} = 4 k^{2}$ by algebra.
    - We have $(k + k)^{2}$ $=$ $k^{2} \cdot 4$ $=$ $4 k^{2}$.
  - Therefore, $(k + k)^{2} \bmod 4 = 0$ by arithmetic.
    - Suppose, for contradiction, that $(k + k)^{2} \bmod 4 \neq 0$.
    - We consider two cases.
    - In the case where $(k + k)^{2} \bmod 4 < 0$:
    - Because $(k + k)^{2} = 4 k^{2}$ and $4 \lfloor (k + k)^{2} / 4 \rfloor \le (k + k)^{2}$, we have that $4 \lfloor (k + k)^{2} / 4 \rfloor \le 4 k^{2}$.
    - Because $(k + k)^{2} = 4 k^{2}$ and $(k + k)^{2} \bmod 4 < 0$, we have that $4 k^{2} + 1 \le 4 \lfloor (k + k)^{2} / 4 \rfloor$.
    - Since $4 \lfloor (k + k)^{2} / 4 \rfloor \le 4 k^{2}$ and $4 k^{2} + 1 \le 4 \lfloor (k + k)^{2} / 4 \rfloor$, we have a contradiction.
    - In the case where $0 < (k + k)^{2} \bmod 4$:
    - Because $(k + k)^{2} = 4 k^{2}$ and $(k + k)^{2} \le 4 \lfloor (k + k)^{2} / 4 \rfloor + 3$, we have that $4 k^{2} \le 4 \lfloor (k + k)^{2} / 4 \rfloor + 3$.
    - Because $(k + k)^{2} = 4 k^{2}$ and $0 < (k + k)^{2} \bmod 4$, we have that $4 \lfloor (k + k)^{2} / 4 \rfloor + 1 \le 4 k^{2}$.
    - Since $4 k^{2} \le 4 \lfloor (k + k)^{2} / 4 \rfloor + 3$ and $4 \lfloor (k + k)^{2} / 4 \rfloor + 1 \le 4 k^{2}$, we have a contradiction.
- In the case where $n = 2 k + 1$ for some $k$:
  - It suffices to show that $(2 k + 1)^{2} \bmod 4 = 1$.
  - We have that $(2 k + 1)^{2} = 4 (k^{2} + k) + 1$ by algebra.
    - We have $(2 k + 1)^{2}$ $=$ $1 + k \cdot 4 + k^{2} \cdot 4$ $=$ $4 (k^{2} + k) + 1$.
  - Therefore, $(2 k + 1)^{2} \bmod 4 = 1$ by arithmetic.
    - Suppose, for contradiction, that $(2 k + 1)^{2} \bmod 4 \neq 1$.
    - We consider two cases.
    - In the case where $(2 k + 1)^{2} \bmod 4 < 1$:
    - Because $(2 k + 1)^{2} = 4 (k^{2} + k) + 1$ and $4 \lfloor (2 k + 1)^{2} / 4 \rfloor \le (2 k + 1)^{2}$, we have that $4 \lfloor (2 k + 1)^{2} / 4 \rfloor \le 4 k^{2} + 4 k + 1$.
    - Because $(2 k + 1)^{2} = 4 (k^{2} + k) + 1$ and $(2 k + 1)^{2} \bmod 4 < 1$, we have that $4 k^{2} + 4 k + 1 \le 4 \lfloor (2 k + 1)^{2} / 4 \rfloor$.
    - Since $4 \lfloor (2 k + 1)^{2} / 4 \rfloor \le 4 k^{2} + 4 k + 1$ and $4 k^{2} + 4 k + 1 \le 4 \lfloor (2 k + 1)^{2} / 4 \rfloor$, we have a contradiction.
    - In the case where $1 < (2 k + 1)^{2} \bmod 4$:
    - Because $(2 k + 1)^{2} = 4 (k^{2} + k) + 1$ and $(2 k + 1)^{2} \le 4 \lfloor (2 k + 1)^{2} / 4 \rfloor + 3$, we have that $4 k^{2} + 4 k \le 4 \lfloor (2 k + 1)^{2} / 4 \rfloor + 2$.
    - Because $(2 k + 1)^{2} = 4 (k^{2} + k) + 1$ and $1 < (2 k + 1)^{2} \bmod 4$, we have that $4 \lfloor (2 k + 1)^{2} / 4 \rfloor + 1 \le 4 k^{2} + 4 k$.
    - Since $4 k^{2} + 4 k \le 4 \lfloor (2 k + 1)^{2} / 4 \rfloor + 2$ and $4 \lfloor (2 k + 1)^{2} / 4 \rfloor + 1 \le 4 k^{2} + 4 k$, we have a contradiction.

### congruence_add

```lean
theorem congruence_add {n a b c d : ℤ} (h : n ∣ a - b) (k : n ∣ c - d) : n ∣ (a + c) - (b + d) := by
  have : (a + c) - (b + d) = (a - b) + (c - d) := by ring
  rw [this]
  exact dvd_add h k
```

Let $n$, $a$, $b$, $c$, and $d$ be integers. Suppose that $n \mid a - b$ and $n \mid c - d$. Then $n \mid a + c - (b + d)$.

*Proof.*

- We have that $a + c - (b + d) = a - b + (c - d)$ by algebra.
  - We have $a + c - (b + d)$ $=$ $a + c - b - d$ $=$ $a - b + (c - d)$.
- Since $a + c - (b + d) = a - b + (c - d)$, it suffices to show that $n \mid a - b + (c - d)$.
- Since $n \mid a - b$ and $n \mid c - d$, $n \mid a - b + (c - d)$, as a number that divides two others divides their sum.

### congruence_mul

```lean
theorem congruence_mul {n a b c d : ℤ} (h : n ∣ a - b) (k : n ∣ c - d) : n ∣ a * c - b * d := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  refine ⟨x * c + b * y, ?_⟩
  calc a * c - b * d = (a - b) * c + b * (c - d) := by ring
    _ = n * x * c + b * (n * y) := by rw [hx, hy]
    _ = n * (x * c + b * y) := by ring
```

Let $n$, $a$, $b$, $c$, and $d$ be integers. Suppose that $n \mid a - b$ and $n \mid c - d$. Then $n \mid a c - b d$.

*Proof.*

- Since $n \mid a - b$, we can choose $x$ such that $a - b = n x$.
- Since $n \mid c - d$, we can choose $y$ such that $c - d = n y$.
- By the definition of divisibility, it suffices to show that $a c - b d = n (x c + b y)$.
- We have $a c - b d$ $=$ $(a - b) c + b (c - d)$ (by algebra) $=$ $n x c + b (n y)$ (since $a - b = n x$ and $c - d = n y$) $=$ $n (x c + b y)$ (by algebra).
  - We have $(a - b) c + b (c - d)$ $=$ $n x c + b (c - d)$ (since $a - b = n x$) $=$ $n x c + b (n y)$ (since $c - d = n y$).
  - We have $a c - b d$ $=$ $(a - b) c + b (c - d)$.
  - We have $n x c + b (n y)$ $=$ $n x c + n b y$ $=$ $n (x c + b y)$.

## Primes

### exists_prime_factor'

```lean
theorem exists_prime_factor' {n : ℕ} (hn : n ≠ 1) : ∃ p, p.Prime ∧ p ∣ n := by
  exact ⟨n.minFac, Nat.minFac_prime hn, Nat.minFac_dvd n⟩
```

Let $n$ be a natural number. Suppose that $n \neq 1$. Then there exists a natural number $p$ such that $p$ is prime and $p \mid n$.

*Proof.*

- Take $p = \operatorname{lpf}(n)$.
- We show that $\operatorname{lpf}(n)$ is prime and $\operatorname{lpf}(n) \mid n$.
  - Because $n \neq 1$, we have that $\operatorname{lpf}(n)$ is prime, as every natural number other than $1$ has a smallest prime factor.
  - Therefore, $\operatorname{lpf}(n)$ is prime and $\operatorname{lpf}(n) \mid n$, as the smallest prime factor of a number divides it.

### infinitely_many_primes

```lean
theorem infinitely_many_primes (N : ℕ) : ∃ p, N ≤ p ∧ p.Prime := by
  let p := Nat.minFac (N.factorial + 1)
  have hp : p.Prime := by
    apply Nat.minFac_prime
    have := Nat.factorial_pos N
    omega
  refine ⟨p, ?_, hp⟩
  by_contra h
  push_neg at h
  have h₁ : p ∣ N.factorial := (Nat.Prime.dvd_factorial hp).mpr h.le
  have h₂ : p ∣ N.factorial + 1 := Nat.minFac_dvd _
  have h₃ : p ∣ 1 := (Nat.dvd_add_right h₁).mp h₂
  exact hp.one_lt.ne' (Nat.dvd_one.mp h₃)
```

Let $N$ be a natural number. Then there exists a natural number $p$ such that $N \le p$ and $p$ is prime.

*Proof.*

- Let $p = \operatorname{lpf}(N! + 1)$.
- We show that $p$ is prime.
  - As every natural number other than $1$ has a smallest prime factor, it suffices to show that $N! + 1 \neq 1$.
  - We have that $0 < N!$, as factorials are positive.
  - Therefore, $N! + 1 \neq 1$ by arithmetic.
    - Suppose, for contradiction, that $N! + 1 = 1$.
    - Since $N! + 1 = 1$ and $0 < N!$, we have a contradiction.
- Take $p$.
- It suffices to show that $N \le p$.
- Suppose, for contradiction, that $N > p$.
- Then $p < N$.
- Because $p$ is prime and $p < N$, we have that $p \mid N!$, as a prime $p$ divides $n!$ if and only if $p \le n$.
- We have that $p \mid N! + 1$, as the smallest prime factor of a number divides it.
- Because $p \mid N!$ and $p \mid N! + 1$, we have that $p \mid 1$, as a number that divides a sum and one of its terms divides the other.
- Because $p$ is prime, we have that $1 < p$, as a prime number is greater than $1$.
- Because $p \mid 1$, we have that $p = 1$, as only $1$ divides $1$.
- This contradicts the fact that $1 < p$.

### prime_dvd_square

```lean
theorem prime_dvd_square {p a : ℕ} (hp : p.Prime) (h : p ∣ a ^ 2) : p ∣ a := by
  exact hp.dvd_of_dvd_pow h
```

Let $p$ and $a$ be natural numbers. Suppose that $p$ is prime and $p \mid a^{2}$. Then $p \mid a$.

*Proof.*

- Since $p$ is prime and $p \mid a^{2}$, $p \mid a$, as a prime that divides a power of a number divides the number.

### sqrt_two_not_rational

```lean
theorem sqrt_two_not_rational : ¬ ∃ a b : ℕ, b ≠ 0 ∧ a.Coprime b ∧ a ^ 2 = 2 * b ^ 2 := by
  rintro ⟨a, b, hb, hab, h⟩
  have ha : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow ⟨b ^ 2, h⟩
  obtain ⟨c, rfl⟩ := ha
  have h' : b ^ 2 = 2 * c ^ 2 := by nlinarith
  have hb' : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow ⟨c ^ 2, h'⟩
  have h₂ : 2 ∣ Nat.gcd (2 * c) b := Nat.dvd_gcd (dvd_mul_right 2 c) hb'
  rw [hab] at h₂
  omega
```

There are no natural numbers $a$ and $b$ such that $b \neq 0$, $a$ and $b$ are coprime, and $a^{2} = 2 b^{2}$.

*Proof.*

- Suppose, for contradiction, that there exist natural numbers $a$ and $b$ such that $b \neq 0$, $a$ and $b$ are coprime, and $a^{2} = 2 b^{2}$.
- Let $a$ and $b$ be such that $b \neq 0$, $a$ and $b$ are coprime, and $a^{2} = 2 b^{2}$.
- Because $a^{2} = 2 b^{2}$, we have that $2 \mid a$, as a prime that divides a power of a number divides the number and $2$ is prime.
- Therefore, we can choose $c$ such that $a = 2 c$.
- Because $(2 c)^{2} = 2 b^{2}$, we have that $b^{2} = 2 c^{2}$ by nonlinear arithmetic.
  - We consider two cases.
  - In the case where $b^{2} < 2 c^{2}$:
  - Adding $(2 c)^{2} = 2 b^{2}$ and $2$ times $b^{2} < 2 c^{2}$ gives a contradiction.
  - In the case where $2 c^{2} < b^{2}$:
  - Adding $(2 c)^{2} = 2 b^{2}$ and $2$ times $2 c^{2} < b^{2}$ gives a contradiction.
- Therefore, $2 \mid b$, as a prime that divides a power of a number divides the number and $2$ is prime.
- Therefore, $2 \mid \gcd(2 c, b)$, as a common divisor of two numbers divides their greatest common divisor and every number divides its multiples.
- Because $2 c$ and $b$ are coprime and $2 \mid \gcd(2 c, b)$, we have that $2 \mid 1$.
- This is a contradiction by arithmetic.

### prime_odd

```lean
theorem prime_odd {p : ℕ} (hp : p.Prime) (h : 2 < p) : Odd p := by
  rcases Nat.even_or_odd p with he | ho
  · have h₂ : 2 ∣ p := even_iff_two_dvd.mp he
    have h₃ : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h₂
    omega
  · exact ho
```

Let $p$ be a natural number. Suppose that $p$ is prime and $2 < p$. Then $p$ is odd.

*Proof.*

- We have that $p$ is even or $p$ is odd, as every number is even or odd.
- We consider two cases.
- In the case where $p$ is even:
  - Because $p$ is even, we have that $2 \mid p$.
  - Because $p$ is prime and $2 \mid p$, we have that $2 = p$, as a prime divides another prime only if they are equal and $2$ is prime.
  - Since $2 < p$, $2 \mid p$, and $2 = p$, $p$ is odd by arithmetic.
    - Suppose, for contradiction, that $p$ is not odd.
    - Because $2 \mid p$ and $2 = p$, we have that $2 = 2 \lfloor p / 2 \rfloor$.
    - Because $2 \mid p$ and $2 < p$, we have that $3 \le 2 \lfloor p / 2 \rfloor$.
    - Since $2 = 2 \lfloor p / 2 \rfloor$ and $3 \le 2 \lfloor p / 2 \rfloor$, we have a contradiction.
- In the case where $p$ is odd:
  - We already know that $p$ is odd, which is what we needed to show.

## Induction

### sum_of_odd

```lean
theorem sum_of_odd (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring
```

Let $n$ be a natural number. Then $\sum_{i = 0}^{n - 1} (2 i + 1) = n^{2}$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By definition, $\sum_{i = 0}^{-1} (2 i + 1) = 0^{2}$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - As the last term can be taken out of the sum, since $\sum_{i = 0}^{n - 1} (2 i + 1) = n^{2}$, it suffices to show that $n^{2} + (2 n + 1) = (n + 1)^{2}$.
    - We have that $\sum_{i = 0}^{n} (2 i + 1) = (n + 1)^{2}$ if and only if $\sum_{x = 0}^{n - 1} (2 x + 1) + (2 n + 1) = (n + 1)^{2}$ (as the last term can be taken out of the sum), if and only if $n^{2} + (2 n + 1) = (n + 1)^{2}$ (since $\sum_{i = 0}^{n - 1} (2 i + 1) = n^{2}$).
  - By algebra, $n^{2} + (2 n + 1) = (n + 1)^{2}$.
    - We have $n^{2} + (2 n + 1)$ $=$ $1 + n \cdot 2 + n^{2}$ $=$ $(n + 1)^{2}$.

### sum_of_squares

```lean
theorem sum_of_squares (n : ℕ) : 6 * ∑ i ∈ range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring
```

Let $n$ be a natural number. Then $6 \sum_{i = 0}^{n} i^{2} = n (n + 1) (2 n + 1)$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By definition, $6 \sum_{i = 0}^{0} i^{2} = 0 (0 + 1) (2 \cdot 0 + 1)$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - By left distributivity, and as the last term can be taken out of the sum, since $6 \sum_{i = 0}^{n} i^{2} = n (n + 1) (2 n + 1)$, it suffices to show that $n (n + 1) (2 n + 1) + 6 (n + 1)^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$.
    - We have that $6 \sum_{i = 0}^{n + 1} i^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$ if and only if $6 (\sum_{x = 0}^{n} x^{2} + (n + 1)^{2}) = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$ (as the last term can be taken out of the sum), if and only if $6 \sum_{x = 0}^{n} x^{2} + 6 (n + 1)^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$ (by left distributivity), if and only if $n (n + 1) (2 n + 1) + 6 (n + 1)^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$ (since $6 \sum_{i = 0}^{n} i^{2} = n (n + 1) (2 n + 1)$).
  - By algebra, $n (n + 1) (2 n + 1) + 6 (n + 1)^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$.
    - We have $n (n + 1) (2 n + 1) + 6 (n + 1)^{2}$ $=$ $6 + n \cdot 13 + n^{2} \cdot 9 + n^{3} \cdot 2$ $=$ $(n + 1) (n + 1 + 1) (2 (n + 1) + 1)$.

### geometric_sum

```lean
theorem geometric_sum (r : ℝ) (n : ℕ) : (r - 1) * ∑ i ∈ range n, r ^ i = r ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring
```

Let $r$ be a real number. Let $n$ be a natural number. Then $(r - 1) \sum_{i = 0}^{n - 1} r^{i} = r^{n} - 1$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By simplification, $(r - 1) \sum_{i = 0}^{-1} r^{i} = r^{0} - 1$.
    - We have $(r - 1) \sum_{i = 0}^{-1} r^{i}$ $=$ $(r - 1) \cdot 0$ $=$ $0$ $=$ $1 - 1$ $=$ $r^{0} - 1$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - By left distributivity, and as the last term can be taken out of the sum, since $(r - 1) \sum_{i = 0}^{n - 1} r^{i} = r^{n} - 1$, it suffices to show that $r^{n} - 1 + (r - 1) r^{n} = r^{n + 1} - 1$.
    - We have that $(r - 1) \sum_{i = 0}^{n} r^{i} = r^{n + 1} - 1$ if and only if $(r - 1) (\sum_{x = 0}^{n - 1} r^{x} + r^{n}) = r^{n + 1} - 1$ (as the last term can be taken out of the sum), if and only if $(r - 1) \sum_{x = 0}^{n - 1} r^{x} + (r - 1) r^{n} = r^{n + 1} - 1$ (by left distributivity), if and only if $r^{n} - 1 + (r - 1) r^{n} = r^{n + 1} - 1$ (since $(r - 1) \sum_{i = 0}^{n - 1} r^{i} = r^{n} - 1$).
  - By algebra, $r^{n} - 1 + (r - 1) r^{n} = r^{n + 1} - 1$.
    - We have $r^{n} - 1 + (r - 1) r^{n}$ $=$ $-1 + r r^{n}$ $=$ $r^{n + 1} - 1$.

### sum_powers_of_two

```lean
theorem sum_powers_of_two (n : ℕ) : ∑ i ∈ range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega
```

Let $n$ be a natural number. Then $\sum_{i = 0}^{n - 1} 2^{i} + 1 = 2^{n}$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By definition, $\sum_{i = 0}^{-1} 2^{i} + 1 = 2^{0}$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - As the last term can be taken out of the sum, it suffices to show that $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 = 2^{n} \cdot 2$.
    - We have that $\sum_{i = 0}^{n} 2^{i} + 1 = 2^{n + 1}$ if and only if $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 = 2^{n + 1}$ (as the last term can be taken out of the sum), if and only if $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 = 2^{n} \cdot 2$.
  - Since $\sum_{i = 0}^{n - 1} 2^{i} + 1 = 2^{n}$, $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 = 2^{n} \cdot 2$ by arithmetic.
    - Suppose, for contradiction, that $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 \neq 2^{n} \cdot 2$.
    - We consider two cases.
    - In the case where $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 < 2^{n} \cdot 2$:
    - Since $\sum_{i = 0}^{n - 1} 2^{i} + 1 = 2^{n}$ and $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 < 2^{n} \cdot 2$, we have a contradiction.
    - In the case where $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 > 2^{n} \cdot 2$:
    - Since $\sum_{i = 0}^{n - 1} 2^{i} + 1 = 2^{n}$ and $\sum_{x = 0}^{n - 1} 2^{x} + 2^{n} + 1 > 2^{n} \cdot 2$, we have a contradiction.

### factorial_gt

```lean
theorem factorial_gt {n : ℕ} (hn : 4 ≤ n) : 2 ^ n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith
```

Let $n$ be a natural number. Suppose that $4 \le n$. Then $2^{n} < n!$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By computation, $2^{4} < 4!$.
- Inductive step:
  - Suppose that the claim holds for $n'$.
  - As $(n + 1)! = (n + 1) \, n!$, since $4 \le n'$, it suffices to show that $2^{n'} \cdot 2 < (n' + 1) n'!$.
    - We have that $2^{n' + 1} < (n' + 1)!$ if and only if $2^{n' + 1} < (n' + 1) n'!$ (as $(n + 1)! = (n + 1) \, n!$), if and only if $2^{n'} \cdot 2 < (n' + 1) n'!$.
  - Since $4 \le n'$ and $2^{n'} < n'!$, $2^{n'} \cdot 2 < (n' + 1) n'!$ by nonlinear arithmetic.
    - Suppose, for contradiction, that $(n' + 1) n'! \le 2^{n'} \cdot 2$.
    - Adding $8$ times $2^{n'} < n'!$, $4$ times $(n' + 1) n'! \le 2^{n'} \cdot 2$, $3$ times $0 \le (0 - n' : \mathbb{Z}) (0 - n'! : \mathbb{Z})$, and $0 \le (0 - n'! : \mathbb{Z}) (4 - n' : \mathbb{Z})$ gives a contradiction.

### three_dvd_cube_sub

```lean
theorem three_dvd_cube_sub (n : ℕ) : 3 ∣ n ^ 3 + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    use k + n ^ 2 + n + 1
    linarith [hk]
```

Let $n$ be a natural number. Then $3 \mid n^{3} + 2 n$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By simplification, $3 \mid 0^{3} + 2 \cdot 0$.
    - We have that $3 \mid 0^{3} + 2 \cdot 0$ if and only if $3 \mid 0 + 2 \cdot 0$, if and only if $3 \mid 0 + 0$, if and only if $3 \mid 0$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - Since $3 \mid n^{3} + 2 n$, we can choose $k$ such that $n^{3} + 2 n = 3 k$.
  - By the definition of divisibility, it suffices to show that $(n + 1)^{3} + 2 (n + 1) = 3 (k + n^{2} + n + 1)$.
  - Since $n^{3} + 2 n = 3 k$, $(n + 1)^{3} + 2 (n + 1) = 3 (k + n^{2} + n + 1)$ by linear arithmetic.
    - We consider two cases.
    - In the case where $(n + 1)^{3} + 2 (n + 1) < 3 (k + n^{2} + n + 1)$:
    - Adding $n^{3} + 2 n = 3 k$ and $(n + 1)^{3} + 2 (n + 1) < 3 (k + n^{2} + n + 1)$ gives a contradiction.
    - In the case where $3 (k + n^{2} + n + 1) < (n + 1)^{3} + 2 (n + 1)$:
    - Adding $n^{3} + 2 n = 3 k$ and $3 (k + n^{2} + n + 1) < (n + 1)^{3} + 2 (n + 1)$ gives a contradiction.

### sum_telescopes

```lean
theorem sum_telescopes (a : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range n, (a (i + 1) - a i) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Let $n$ be a natural number. Then $\sum_{i = 0}^{n - 1} (a(i + 1) - a(i)) = a(n) - a(0)$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By simplification, $\sum_{i = 0}^{-1} (a(i + 1) - a(i)) = a(0) - a(0)$.
    - We have $\sum_{i = 0}^{-1} (a(i + 1) - a(i))$ $=$ $\sum_{x \in \emptyset} (a(x + 1) - a(x))$ $=$ $\sum_{x \in \emptyset} a(x + 1) - \sum_{x \in \emptyset} a(x)$ (as sums can be subtracted term by term) $=$ $0 - 0$ $=$ $0$ $=$ $a(0) - a(0)$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - As the last term can be taken out of the sum, since $\sum_{i = 0}^{n - 1} (a(i + 1) - a(i)) = a(n) - a(0)$, it suffices to show that $a(n) - a(0) + (a(n + 1) - a(n)) = a(n + 1) - a(0)$.
    - We have that $\sum_{i = 0}^{n} (a(i + 1) - a(i)) = a(n + 1) - a(0)$ if and only if $\sum_{x = 0}^{n - 1} (a(x + 1) - a(x)) + (a(n + 1) - a(n)) = a(n + 1) - a(0)$ (as the last term can be taken out of the sum), if and only if $a(n) - a(0) + (a(n + 1) - a(n)) = a(n + 1) - a(0)$ (since $\sum_{i = 0}^{n - 1} (a(i + 1) - a(i)) = a(n) - a(0)$).
  - By algebra, $a(n) - a(0) + (a(n + 1) - a(n)) = a(n + 1) - a(0)$.
    - We have $a(n) - a(0) + (a(n + 1) - a(n))$ $=$ $-a(0) + a(n + 1)$ $=$ $a(n + 1) - a(0)$.

### recursion_formula

```lean
theorem recursion_formula {a : ℕ → ℕ} (h₀ : a 0 = 1) (h : ∀ n, a (n + 1) = 2 * a n + 1) (n : ℕ) :
    a n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rw [h₀]; rfl
  | succ n ih =>
    calc a (n + 1) + 1 = 2 * a n + 1 + 1 := by rw [h]
      _ = 2 * (a n + 1) := by ring
      _ = 2 * 2 ^ (n + 1) := by rw [ih]
      _ = 2 ^ (n + 1 + 1) := by ring
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{N}$. Suppose that $a(0) = 1$. Suppose that for every $y$, $a(y + 1) = 2 a(y) + 1$. Let $n$ be a natural number. Then $a(n) + 1 = 2^{n + 1}$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - Since $a(0) = 1$, it suffices to show that $1 + 1 = 2^{0 + 1}$.
  - Therefore, $1 + 1 = 2^{0 + 1}$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - We have $a(n + 1) + 1$ $=$ $2 a(n) + 1 + 1$ (since $a(y + 1) = 2 a(y) + 1$ for every $y$) $=$ $2 (a(n) + 1)$ (by algebra) $=$ $2 \cdot 2^{n + 1}$ (since $a(n) + 1 = 2^{n + 1}$) $=$ $2^{n + 1 + 1}$ (by algebra).
    - We have $2 a(n) + 1 + 1$ $=$ $2 + a(n) \cdot 2$ $=$ $2 (a(n) + 1)$.
    - We have $2 \cdot 2^{n + 1}$ $=$ $2^{n} \cdot 4$ $=$ $2^{n + 1 + 1}$.

## Quantifiers

### between_two

```lean
theorem between_two {x y : ℝ} (h : x < y) : ∃ z, x < z ∧ z < y := by
  refine ⟨(x + y) / 2, ?_, ?_⟩
  · linarith
  · linarith
```

Let $x$ and $y$ be real numbers. Suppose that $x < y$. Then there exists a real number $z$ such that $x < z$ and $z < y$.

*Proof.*

- Take $z = \frac{x + y}{2}$.
- We show both parts.
- First, we show that $x < \frac{x + y}{2}$.
  - Since $x < y$, $x < \frac{x + y}{2}$ by linear arithmetic.
    - Suppose, for contradiction, that $\frac{x + y}{2} \le x$.
    - Adding $x < y$ and $2$ times $\frac{x + y}{2} \le x$ gives a contradiction.
- Next, we show that $\frac{x + y}{2} < y$.
  - Since $x < y$, $\frac{x + y}{2} < y$ by linear arithmetic.
    - Suppose, for contradiction, that $y \le \frac{x + y}{2}$.
    - Adding $x < y$ and $2$ times $y \le \frac{x + y}{2}$ gives a contradiction.

### no_smallest_positive

```lean
theorem no_smallest_positive : ¬ ∃ x : ℝ, 0 < x ∧ ∀ y > 0, x ≤ y := by
  rintro ⟨x, hx, h⟩
  have h₁ : 0 < x / 2 := by positivity
  have h₂ := h (x / 2) h₁
  linarith
```

There is no real number $x$ such that $0 < x$ and for every real number $y > 0$, $x \le y$.

*Proof.*

- Suppose, for contradiction, that there exists a real number $x$ such that $0 < x$ and for every real number $y > 0$, $x \le y$.
- Let $x$ be such that $0 < x$ and for every $y > 0$, $x \le y$.
- Because $0 < x$, we have that $0 < \frac{x}{2}$ by positivity.
  - Since $0 < x$, $0 < \frac{x}{2}$, as a quotient of positive numbers is positive.
- Therefore, $x \le \frac{x}{2}$ by the choice of $x$.
- This contradicts the fact that $0 < x$ by linear arithmetic.
  - Adding $0 < x$ and $2$ times $x \le \frac{x}{2}$ gives a contradiction.

### unique_solution

```lean
theorem unique_solution (a b : ℝ) (ha : a ≠ 0) : ∃! x, a * x + b = 0 := by
  refine ⟨-b / a, ?_, ?_⟩
  · field_simp
    ring
  · intro y hy
    field_simp
    linarith
```

Let $a$ and $b$ be real numbers. Suppose that $a \neq 0$. Then there is exactly one $x$ such that $a x + b = 0$.

*Proof.*

- Take $x = \frac{-b}{a}$.
- We show both parts.
- First, we show that $a \frac{-b}{a} + b = 0$.
  - By clearing denominators, since $a \neq 0$, it suffices to show that $b (-1 + 1) = 0$.
  - By algebra, $b (-1 + 1) = 0$.
    - We have $b (-1 + 1)$ $=$ $0$.
- Next, we show that for every $y$, if $a y + b = 0$ then $y = \frac{-b}{a}$.
  - Let $y$ be a real number and suppose that $a y + b = 0$.
  - By clearing denominators, since $a \neq 0$, it suffices to show that $y a = -b$.
  - Since $a y + b = 0$, $y a = -b$ by linear arithmetic.
    - We consider two cases.
    - In the case where $y a < -b$:
    - Adding $a y + b = 0$ and $y a < -b$ gives a contradiction.
    - In the case where $-b < y a$:
    - Adding $a y + b = 0$ and $-b < y a$ gives a contradiction.

### square_eq_zero'

```lean
theorem square_eq_zero' {x : ℝ} (h : x ^ 2 = 0) : x = 0 := by
  by_contra hx
  have : 0 < x ^ 2 := by positivity
  linarith
```

Let $x$ be a real number. Suppose that $x^{2} = 0$. Then $x = 0$.

*Proof.*

- Suppose, for contradiction, that $x \neq 0$.
- Then $0 < x^{2}$ by positivity.
  - Since $x \neq 0$, $0 < x^{2}$, as even powers are never negative and powers of a number other than $0$ are not $0$.
- This contradicts the fact that $x^{2} = 0$ by linear arithmetic.
  - Adding $x^{2} = 0$ and $0 < x^{2}$ gives a contradiction.

### product_zero

```lean
theorem product_zero {a b : ℝ} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · left
    exact ha
  · right
    have : a⁻¹ * (a * b) = b := inv_mul_cancel_left₀ ha b
    rw [← this, h, mul_zero]
```

Let $a$ and $b$ be real numbers. Suppose that $a b = 0$. Then $a = 0$ or $b = 0$.

*Proof.*

- We consider two cases.
- In the case where $a = 0$:
  - Since $a = 0$, $a = 0$ or $b = 0$.
- In the case where $a \neq 0$:
  - It suffices to show that $b = 0$.
  - Because $a \neq 0$, we have that $a^{-1} (a b) = b$.
  - Since $a b = 0$ and $a^{-1} (a b) = b$, $b = 0$.
    - We have that $b = 0$ if and only if $a^{-1} (a b) = 0$ (since $a^{-1} (a b) = b$), if and only if $a^{-1} \cdot 0 = 0$ (since $a b = 0$), if and only if $0 = 0$.

## Sets

### union_distrib

```lean
theorem union_distrib (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext x
  constructor
  · rintro (hA | ⟨hB, hC⟩)
    · exact ⟨Or.inl hA, Or.inl hA⟩
    · exact ⟨Or.inr hB, Or.inr hC⟩
  · rintro ⟨hA | hB, hA' | hC⟩
    · exact Or.inl hA
    · exact Or.inl hA
    · exact Or.inl hA'
    · exact Or.inr ⟨hB, hC⟩
```

Let $A$, $B$, and $C$ be sets. Then $A \cup B \cap C = (A \cup B) \cap (A \cup C)$.

*Proof.*

- By extensionality, it suffices to show that for every $x$, $x \in A \cup B \cap C$ if and only if $x \in (A \cup B) \cap (A \cup C)$.
- Let $x$ be an element of $α$.
- We show both directions.
- First, we show that if $x \in A \cup B \cap C$ then $x \in (A \cup B) \cap (A \cup C)$.
  - Suppose that $x \in A \cup B \cap C$.
  - We consider two cases.
  - In the case where $x \in A$:
    - We show that $x \in (A \cup B) \cap (A \cup C)$.
      - Because $x \in A$, we have that $x \in A \cup B$ by the definition of union.
      - Similarly, because $x \in A$, we have that $x \in A \cup C$ by the definition of union.
      - Since $x \in A \cup B$ and $x \in A \cup C$, $x \in (A \cup B) \cap (A \cup C)$ by the definition of intersection.
  - In the case where $x \in B$ and $x \in C$:
    - We show that $x \in (A \cup B) \cap (A \cup C)$.
      - Because $x \in B$, we have that $x \in A \cup B$ by the definition of union.
      - Similarly, because $x \in C$, we have that $x \in A \cup C$ by the definition of union.
      - Since $x \in A \cup B$ and $x \in A \cup C$, $x \in (A \cup B) \cap (A \cup C)$ by the definition of intersection.
- Next, we show that if $x \in (A \cup B) \cap (A \cup C)$ then $x \in A \cup B \cap C$.
  - Suppose that $x \in (A \cup B) \cap (A \cup C)$.
  - We consider four cases.
  - In the case where $x \in A$:
    - Since $x \in A$, $x \in A \cup B \cap C$ by the definition of union.
  - In the case where $x \in A$ and $x \in C$:
    - Since $x \in A$, $x \in A \cup B \cap C$ by the definition of union.
  - In the case where $x \in B$ and $x \in A$:
    - Since $x \in A$, $x \in A \cup B \cap C$ by the definition of union.
  - In the case where $x \in B$ and $x \in C$:
    - Since $x \in B$ and $x \in C$, $x \in A \cup B \cap C$ by the definition of union.

### de_morgan

```lean
theorem de_morgan (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  constructor
  · intro h
    exact ⟨fun hA => h (Or.inl hA), fun hB => h (Or.inr hB)⟩
  · rintro ⟨hA, hB⟩ (h | h)
    · exact hA h
    · exact hB h
```

Let $A$ and $B$ be sets. Then $(A \cup B)^{c} = A^{c} \cap B^{c}$.

*Proof.*

- By extensionality, it suffices to show that for every $x$, $x \in (A \cup B)^{c}$ if and only if $x \in A^{c} \cap B^{c}$.
- Let $x$ be an element of $α$.
- We show both directions.
- First, we show that if $x \in (A \cup B)^{c}$ then $x \in A^{c} \cap B^{c}$.
  - Suppose that $x \in (A \cup B)^{c}$.
  - We show that $x \in A^{c} \cap B^{c}$.
    - Because $x \in (A \cup B)^{c}$, we have that $x \in A^{c}$.
    - Because $x \in (A \cup B)^{c}$, we have that $x \in B^{c}$.
    - Since $x \in A^{c}$ and $x \in B^{c}$, $x \in A^{c} \cap B^{c}$ by the definition of intersection.
- Next, we show that if $x \in A^{c} \cap B^{c}$ then $x \in (A \cup B)^{c}$.
  - Suppose that $x \in A^{c} \cap B^{c}$.
  - We consider two cases.
  - In the case where $x \in A^{c}$, $x \in B^{c}$, and $x \in A$:
    - Since $x \in A^{c}$ and $x \in A$, we have a contradiction.
  - In the case where $x \in A^{c}$, $x \in B^{c}$, and $x \in B$:
    - Since $x \in B^{c}$ and $x \in B$, we have a contradiction.

### subset_iff_inter

```lean
theorem subset_iff_inter (A B : Set α) : A ⊆ B ↔ A ∩ B = A := by
  constructor
  · intro h
    apply Subset.antisymm
    · exact inter_subset_left
    · intro x hx
      exact ⟨hx, h hx⟩
  · intro h x hx
    rw [← h] at hx
    exact hx.2
```

Let $A$ and $B$ be sets. Then $A \subseteq B$ if and only if $A \cap B = A$.

*Proof.*

- We show both directions.
- First, we show that if $A \subseteq B$ then $A \cap B = A$.
  - Suppose that $A \subseteq B$.
  - By extensionality, we show both parts: $A \cap B \subseteq A$ and $A \subseteq A \cap B$.
  - First, we show that $A \cap B \subseteq A$.
    - Therefore, $A \cap B \subseteq A$.
  - Next, we show that $A \subseteq A \cap B$.
    - Let $x \in A$.
      - By the definition of subset, it suffices to show that for every $x \in A$, $x \in A \cap B$.
    - We show that $x \in A \cap B$.
      - Because $A \subseteq B$ and $x \in A$, we have that $x \in B$ by the definition of subset.
      - Since $x \in A$ and $x \in B$, $x \in A \cap B$ by the definition of intersection.
- Next, we show that if $A \cap B = A$ then $A \subseteq B$.
  - Suppose that $A \cap B = A$. Let $x \in A$.
  - Because $A \cap B = A$ and $x \in A$, we have that $x \in A \cap B$.
  - Therefore, $x \in B$ by the definition of intersection.

### subset_union_of_subset

```lean
theorem subset_union_of_subset {A B C : Set α} (h : A ⊆ B) : A ⊆ B ∪ C := by
  intro x hx
  left
  exact h hx
```

Let $A$, $B$, and $C$ be sets. Suppose that $A \subseteq B$. Then $A \subseteq B \cup C$.

*Proof.*

- Let $x \in A$.
  - By the definition of subset, it suffices to show that for every $x \in A$, $x \in B \cup C$.
- By the definition of union, it suffices to show that $x \in B$.
- Since $A \subseteq B$ and $x \in A$, $x \in B$ by the definition of subset.

### union_subset'

```lean
theorem union_subset' {A B C : Set α} (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C := by
  rintro x (hx | hx)
  · exact hA hx
  · exact hB hx
```

Let $A$, $B$, and $C$ be sets. Suppose that $A \subseteq C$ and $B \subseteq C$. Then $A \cup B \subseteq C$.

*Proof.*

- Let $x \in A \cup B$.
- We consider two cases.
- In the case where $x \in A$:
  - Since $A \subseteq C$ and $x \in A$, $x \in C$ by the definition of subset.
- In the case where $x \in B$:
  - Since $B \subseteq C$ and $x \in B$, $x \in C$ by the definition of subset.

### diff_as_inter

```lean
theorem diff_as_inter (A B : Set α) : A \ B = A ∩ Bᶜ := by
  ext x
  constructor
  · intro h
    exact ⟨h.1, h.2⟩
  · intro h
    exact ⟨h.1, h.2⟩
```

Let $A$ and $B$ be sets. Then $A \setminus B = A \cap B^{c}$.

*Proof.*

- By extensionality, it suffices to show that for every $x$, $x \in A \setminus B$ if and only if $x \in A \cap B^{c}$.
- Let $x$ be an element of $α$.
- We show both directions.
- First, we show that if $x \in A \setminus B$ then $x \in A \cap B^{c}$.
  - Suppose that $x \in A \setminus B$.
  - We show that $x \in A \cap B^{c}$.
    - Because $x \in A \setminus B$, we have that $x \in A$ by the definition of set difference.
    - Similarly, because $x \in A \setminus B$, we have that $x \in B^{c}$ by the definition of set difference.
    - Since $x \in A$ and $x \in B^{c}$, $x \in A \cap B^{c}$ by the definition of intersection.
- Next, we show that if $x \in A \cap B^{c}$ then $x \in A \setminus B$.
  - Suppose that $x \in A \cap B^{c}$.
  - We show that $x \in A \setminus B$.
    - Because $x \in A \cap B^{c}$, we have that $x \in A$ by the definition of intersection.
    - Similarly, because $x \in A \cap B^{c}$, we have that $x \notin B$ by the definition of intersection.
    - Since $x \in A$ and $x \notin B$, $x \in A \setminus B$ by the definition of set difference.

### diff_diff'

```lean
theorem diff_diff' (A B C : Set α) : (A \ B) \ C ⊆ A \ C := by
  rintro x ⟨⟨hA, hB⟩, hC⟩
  exact ⟨hA, hC⟩
```

Let $A$, $B$, and $C$ be sets. Then $A \setminus B \setminus C \subseteq A \setminus C$.

*Proof.*

- Let $x \in A \setminus B \setminus C$.
- Then $x \notin C$, $x \in A$, and $x \notin B$.
- Since $x \notin C$ and $x \in A$, $x \in A \setminus C$ by the definition of set difference.

### compl_subset

```lean
theorem compl_subset {A B : Set α} (h : A ⊆ B) : Bᶜ ⊆ Aᶜ := by
  intro x hx hA
  exact hx (h hA)
```

Let $A$ and $B$ be sets. Suppose that $A \subseteq B$. Then $B^{c} \subseteq A^{c}$.

*Proof.*

- Let $x \in B^{c}$.
  - By the definition of subset, it suffices to show that for every $x \in B^{c}$, $x \in A^{c}$.
- Suppose, for contradiction, that $x \in A$.
- Because $A \subseteq B$ and $x \in A$, we have that $x \in B$ by the definition of subset.
- This contradicts the fact that $x \in B^{c}$.

### powerset_mono

```lean
theorem powerset_mono {A B : Set α} (h : A ⊆ B) : 𝒫 A ⊆ 𝒫 B := by
  intro C hC x hx
  exact h (hC hx)
```

Let $A$ and $B$ be sets. Suppose that $A \subseteq B$. Then $\mathcal{P}(A) \subseteq \mathcal{P}(B)$.

*Proof.*

- Let $C \in \mathcal{P}(A)$. Let $x \in C$.
  - By the definition of subset, it suffices to show that for every $C \in \mathcal{P}(A)$, $C \in \mathcal{P}(B)$.
- We show that $x \in B$.
  - Because $C \in \mathcal{P}(A)$ and $x \in C$, we have that $x \in A$ by the definition of power set.
  - Since $A \subseteq B$ and $x \in A$, $x \in B$ by the definition of subset.

### inter_iUnion'

```lean
theorem inter_iUnion' (A : Set α) (B : ℕ → Set α) : A ∩ ⋃ n, B n = ⋃ n, A ∩ B n := by
  ext x
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hB
    exact mem_iUnion.mpr ⟨n, hA, hn⟩
  · intro h
    obtain ⟨n, hA, hn⟩ := mem_iUnion.mp h
    exact ⟨hA, mem_iUnion.mpr ⟨n, hn⟩⟩
```

Let $A$ be a set. Let $B$ be a function from $\mathbb{N}$ to sets of elements of $α$. Then $A \cap (\bigcup_{n} B(n)) = \bigcup_{n} A \cap B(n)$.

*Proof.*

- By extensionality, it suffices to show that for every $x$, $x \in A \cap (\bigcup_{n} B(n))$ if and only if $x \in \bigcup_{n} A \cap B(n)$.
- Let $x$ be an element of $α$.
- We show both directions.
- First, we show that if $x \in A \cap (\bigcup_{n} B(n))$ then $x \in \bigcup_{n} A \cap B(n)$.
  - Suppose that $x \in A \cap (\bigcup_{n} B(n))$.
  - Then $x \in A$ and $x \in \bigcup_{n} B(n)$.
  - Since $x \in \bigcup_{n} B(n)$, we can choose $n$ such that $x \in B(n)$.
  - We show that $x \in \bigcup_{n} A \cap B(n)$.
    - Because $x \in A$ and $x \in B(n)$, we have that there exists $i$ such that $x \in A \cap B(i)$.
    - Therefore, $x \in \bigcup_{n} A \cap B(n)$.
- Next, we show that if $x \in \bigcup_{n} A \cap B(n)$ then $x \in A \cap (\bigcup_{n} B(n))$.
  - Suppose that $x \in \bigcup_{n} A \cap B(n)$.
  - Then we can choose $n$ such that $x \in A$ and $x \in B(n)$.
  - We show that $x \in A \cap (\bigcup_{n} B(n))$.
    - We show that $x \in \bigcup_{n} B(n)$.
      - Because $x \in B(n)$, we have that there exists $i$ such that $x \in B(i)$.
      - Therefore, $x \in \bigcup_{n} B(n)$.
    - Since $x \in A$ and $x \in \bigcup_{n} B(n)$, $x \in A \cap (\bigcup_{n} B(n))$ by the definition of intersection.

### product_subset

```lean
theorem product_subset {A B : Set α} {C D : Set β} (h : A ⊆ B) (k : C ⊆ D) : A ×ˢ C ⊆ B ×ˢ D := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨h hx, k hy⟩
```

Let $A$ and $B$ be sets of elements of $α$. Let $C$ and $D$ be sets of elements of $β$. Suppose that $A \subseteq B$ and $C \subseteq D$. Then $A \times C \subseteq B \times D$.

*Proof.*

- Let $a$ be an element of $α \times β$.
- Let $x$ and $y$ be such that $a = (x, y)$, $x \in A$, and $y \in C$.
- We show that $(x, y) \in B \times D$.
  - Because $A \subseteq B$ and $x \in A$, we have that $x \in B$ by the definition of subset.
  - Similarly, because $C \subseteq D$ and $y \in C$, we have that $y \in D$ by the definition of subset.
  - Since $x \in B$ and $y \in D$, $(x, y) \in B \times D$ by the definition of product.

### empty_of_subset_compl

```lean
theorem empty_of_subset_compl {A : Set α} (h : A ⊆ Aᶜ) : A = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hne
  exact h hx hx
```

Let $A$ be a set. Suppose that $A \subseteq A^{c}$. Then $A = \emptyset$.

*Proof.*

- Suppose, for contradiction, that $A \neq \emptyset$.
- Then we can choose $x \in A$.
- This contradicts the fact that $A \subseteq A^{c}$ by the definition of subset.

## Functions

### injective_of_comp

```lean
theorem injective_of_comp {f : α → β} {g : β → γ} (h : Injective (g ∘ f)) : Injective f := by
  intro x y hxy
  apply h
  rw [comp_apply, comp_apply, hxy]
```

Let $f$ be a function from $α$ to $β$. Let $g$ be a function from $β$ to $γ$. Suppose that $g \circ f$ is injective. Then $f$ is injective.

*Proof.*

- Let $x$ and $y$ be elements of $α$ and suppose that $f(x) = f(y)$.
  - By the definition of injective, it suffices to show that for every $x$ and $y$, if $f(x) = f(y)$ then $x = y$.
- Since $g \circ f$ is injective, it suffices to show that $(g \circ f)(x) = (g \circ f)(y)$.
- We have $(g \circ f)(x)$ $=$ $g(f(x))$ $=$ $g(f(y))$ (since $f(x) = f(y)$) $=$ $(g \circ f)(y)$.

### surjective_of_comp

```lean
theorem surjective_of_comp {f : α → β} {g : β → γ} (h : Surjective (g ∘ f)) : Surjective g := by
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨f x, hx⟩
```

Let $f$ be a function from $α$ to $β$. Let $g$ be a function from $β$ to $γ$. Suppose that $g \circ f$ is surjective. Then $g$ is surjective.

*Proof.*

- Let $z$ be an element of $γ$.
  - By the definition of surjective, it suffices to show that for every $z$, there exists $a$ such that $g(a) = z$.
- Since $g \circ f$ is surjective, we can choose $x$ such that $(g \circ f)(x) = z$.
- Take $a = f(x)$.
- Since $(g \circ f)(x) = z$, $g(f(x)) = z$ by the definition of composition.

### linear_injective

```lean
theorem linear_injective {a b : ℝ} (ha : a ≠ 0) : Injective fun x => a * x + b := by
  intro x y h
  have h₁ : a * x = a * y := by
    have h₂ : a * x + b = a * y + b := h
    linarith
  exact mul_left_cancel₀ ha h₁
```

Let $a$ and $b$ be real numbers. Suppose that $a \neq 0$. Then the function $x \mapsto a x + b$ is injective.

*Proof.*

- Let $x$ and $y$ be real numbers and suppose that $a x + b = a y + b$.
  - By the definition of injective, it suffices to show that for every $x$ and $y$, if $a x + b = a y + b$ then $x = y$.
- We show that $a x = a y$.
  - Since $a x + b = a y + b$, $a x = a y$ by linear arithmetic.
    - We consider two cases.
    - In the case where $a x < a y$:
    - Adding $a x + b = a y + b$ and $a x < a y$ gives a contradiction.
    - In the case where $a y < a x$:
    - Adding $a x + b = a y + b$ and $a y < a x$ gives a contradiction.
- Since $a \neq 0$ and $a x = a y$, $x = y$, as a factor other than $0$ can be cancelled.

### linear_surjective

```lean
theorem linear_surjective {a b : ℝ} (ha : a ≠ 0) : Surjective fun x => a * x + b := by
  intro y
  use (y - b) / a
  field_simp
  ring
```

Let $a$ and $b$ be real numbers. Suppose that $a \neq 0$. Then the function $x \mapsto a x + b$ is surjective.

*Proof.*

- Let $y$ be a real number.
  - By the definition of surjective, it suffices to show that for every $y$, there exists a real number $z$ such that $a z + b = y$.
- Take $\frac{y - b}{a}$.
- By clearing denominators, since $a \neq 0$, it suffices to show that $y - b + b = y$.
- By algebra, $y - b + b = y$.

### square_not_injective

```lean
theorem square_not_injective : ¬ Injective fun x : ℝ => x ^ 2 := by
  intro h
  have h₁ : (1 : ℝ) = -1 := by
    apply h
    norm_num
  norm_num at h₁
```

The function $x \mapsto x^{2}$ is not injective.

*Proof.*

- Suppose, for contradiction, that the function $x \mapsto x^{2}$ is injective.
- We show that $1 = -1$.
  - Since the function $x \mapsto x^{2}$ is injective, it suffices to show that $1^{2} = (-1)^{2}$.
  - By numerical computation, $1^{2} = (-1)^{2}$.
- This contradicts the fact that $1 = -1$ by numerical computation.

### image_inter_subset'

```lean
theorem image_inter_subset' (f : α → β) (A B : Set α) : f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
  rintro y ⟨x, ⟨hA, hB⟩, rfl⟩
  exact ⟨⟨x, hA, rfl⟩, ⟨x, hB, rfl⟩⟩
```

Let $f$ be a function from $α$ to $β$. Let $A$ and $B$ be sets of elements of $α$. Then $f(A \cap B) \subseteq f(A) \cap f(B)$.

*Proof.*

- Let $y \in f(A \cap B)$.
- Then we can choose $x \in A$ such that $x \in B$ and $f(x) = y$.
- We show that $f(x) \in f(A) \cap f(B)$.
  - Because $x \in A$, we have that $f(x) \in f(A)$ by the definition of image.
  - Similarly, because $x \in B$, we have that $f(x) \in f(B)$ by the definition of image.
  - Since $f(x) \in f(A)$ and $f(x) \in f(B)$, $f(x) \in f(A) \cap f(B)$ by the definition of intersection.

### image_inter_of_injective

```lean
theorem image_inter_of_injective {f : α → β} (hf : Injective f) (A B : Set α) :
    f '' A ∩ f '' B ⊆ f '' (A ∩ B) := by
  rintro y ⟨⟨a, ha, rfl⟩, ⟨b, hb, h⟩⟩
  have : b = a := hf h
  rw [this] at hb
  exact ⟨a, ⟨ha, hb⟩, rfl⟩
```

Let $f$ be a function from $α$ to $β$. Suppose that $f$ is injective. Let $A$ and $B$ be sets of elements of $α$. Then $f(A) \cap f(B) \subseteq f(A \cap B)$.

*Proof.*

- Let $y \in f(A) \cap f(B)$.
- Then we can choose $a$ and $b$ such that $a \in A$, $b \in B$, $f(b) = f(a)$, $f(a) = y$, and $f(b) = y$.
- Because $f$ is injective and $f(b) = f(a)$, we have that $b = a$ by the definition of injective.
- Because $b \in B$, we have that $a \in B$.
- Since $a \in A$ and $a \in B$, $f(a) \in f(A \cap B)$ by the definition of image.

### preimage_inter'

```lean
theorem preimage_inter' (f : α → β) (A B : Set β) : f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B := by
  ext x
  constructor
  · intro h
    exact ⟨h.1, h.2⟩
  · intro h
    exact ⟨h.1, h.2⟩
```

Let $f$ be a function from $α$ to $β$. Let $A$ and $B$ be sets of elements of $β$. Then $f^{-1}(A \cap B) = f^{-1}(A) \cap f^{-1}(B)$.

*Proof.*

- By extensionality, it suffices to show that for every $x$, $x \in f^{-1}(A \cap B)$ if and only if $x \in f^{-1}(A) \cap f^{-1}(B)$.
- Let $x$ be an element of $α$.
- We show both directions.
- First, we show that if $x \in f^{-1}(A \cap B)$ then $x \in f^{-1}(A) \cap f^{-1}(B)$.
  - Suppose that $x \in f^{-1}(A \cap B)$.
  - We show that $x \in f^{-1}(A) \cap f^{-1}(B)$.
    - Because $x \in f^{-1}(A \cap B)$, we have that $x \in f^{-1}(A)$ by the definition of preimage.
    - Similarly, because $x \in f^{-1}(A \cap B)$, we have that $x \in f^{-1}(B)$ by the definition of preimage.
    - Since $x \in f^{-1}(A)$ and $x \in f^{-1}(B)$, $x \in f^{-1}(A) \cap f^{-1}(B)$ by the definition of intersection.
- Next, we show that if $x \in f^{-1}(A) \cap f^{-1}(B)$ then $x \in f^{-1}(A \cap B)$.
  - Suppose that $x \in f^{-1}(A) \cap f^{-1}(B)$.
  - We show that $x \in f^{-1}(A \cap B)$.
    - Because $x \in f^{-1}(A) \cap f^{-1}(B)$, we have that $f(x) \in A$ by the definition of preimage.
    - Similarly, because $x \in f^{-1}(A) \cap f^{-1}(B)$, we have that $f(x) \in B$ by the definition of preimage.
    - Since $f(x) \in A$ and $f(x) \in B$, $x \in f^{-1}(A \cap B)$ by the definition of preimage.

### image_preimage_of_surjective

```lean
theorem image_preimage_of_surjective {f : α → β} (hf : Surjective f) (B : Set β) : f '' (f ⁻¹' B) = B := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hx
  · intro y hy
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, hy, rfl⟩
```

Let $f$ be a function from $α$ to $β$. Suppose that $f$ is surjective. Let $B$ be a set of elements of $β$. Then $f(f^{-1}(B)) = B$.

*Proof.*

- By extensionality, we show both parts: $f(f^{-1}(B)) \subseteq B$ and $B \subseteq f(f^{-1}(B))$.
- First, we show that $f(f^{-1}(B)) \subseteq B$.
  - Let $y \in f(f^{-1}(B))$.
  - Then we can choose $x \in f^{-1}(B)$ such that $f(x) = y$.
  - We already know that $f(x) \in B$, which is what we needed to show.
- Next, we show that $B \subseteq f(f^{-1}(B))$.
  - Let $y \in B$.
    - By the definition of subset, it suffices to show that for every $y \in B$, $y \in f(f^{-1}(B))$.
  - Since $f$ is surjective, we can choose $x$ such that $f(x) = y$.
  - Since $f(x) \in B$, $f(x) \in f(f^{-1}(B))$ by the definition of image.

### inverse_of_bijective

```lean
theorem inverse_of_bijective {f : α → β} (hf : Bijective f) : ∃ g : β → α, (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y := by
  choose g hg using hf.2
  refine ⟨g, ?_, hg⟩
  intro x
  apply hf.1
  rw [hg]
```

Let $f$ be a function from $α$ to $β$. Suppose that $f$ is bijective. Then there exists a function $g$ from $β$ to $α$ such that $g(f(x)) = x$ for every $x$, and $f(g(y)) = y$ for every $y$.

*Proof.*

- Let $g$ be a function from $β$ to $α$ and suppose that for every $b$, $f(g(b)) = b$.
- Take $g$.
- It suffices to show that for every $x$, $g(f(x)) = x$.
- Let $x$ be an element of $α$.
- Since $f$ is bijective, it suffices to show that $f(g(f(x))) = f(x)$.
- Since $f(g(b)) = b$ for every $b$, $f(g(f(x))) = f(x)$.

### left_inverse_injective

```lean
theorem left_inverse_injective {f : α → β} {g : β → α} (h : ∀ x, g (f x) = x) : Injective f := by
  intro x y hxy
  calc x = g (f x) := (h x).symm
    _ = g (f y) := by rw [hxy]
    _ = y := h y
```

Let $f$ be a function from $α$ to $β$. Let $g$ be a function from $β$ to $α$. Suppose that for every $x$, $g(f(x)) = x$. Then $f$ is injective.

*Proof.*

- Let $x$ and $y$ be elements of $α$ and suppose that $f(x) = f(y)$.
  - By the definition of injective, it suffices to show that for every $x$ and $y$, if $f(x) = f(y)$ then $x = y$.
- We have $x$ $=$ $g(f(x))$ $=$ $g(f(y))$ (since $f(x) = f(y)$) $=$ $y$ (since $g(f(z)) = z$ for every $z$).
  - We show that $x = g(f(x))$.
    - Because $g(f(z)) = z$ for every $z$, we have that $g(f(x)) = x$.
    - Therefore, $x = g(f(x))$.

## Relations

### same_image_equivalence

```lean
theorem same_image_equivalence (f : α → β) : Equivalence fun x y => f x = f y := by
  constructor
  · intro x
    rfl
  · intro x y h
    exact h.symm
  · intro x y z h k
    exact h.trans k
```

Let $f$ be a function from $α$ to $β$. Then the relation $\{(x, y) \mid f(x) = f(y)\}$ is an equivalence relation.

*Proof.*

- We show all parts.
- First, we show that for every $x$, $f(x) = f(x)$.
  - Let $x$ be an element of $α$.
  - Therefore, $f(x) = f(x)$.
- Next, we show that for every $x$ and $y$, if $f(x) = f(y)$ then $f(y) = f(x)$.
  - Let $x$ and $y$ be elements of $α$ and suppose that $f(x) = f(y)$.
  - Then $f(y) = f(x)$.
- Next, we show that for every $x$, $y$, and $z$, if $f(x) = f(y)$ and $f(y) = f(z)$, then $f(x) = f(z)$.
  - Let $x$, $y$, and $z$ be elements of $α$ and suppose that $f(x) = f(y)$ and $f(y) = f(z)$.
  - We have $f(x)$ $=$ $f(y)$ (by assumption) $=$ $f(z)$ (by assumption).

### congruence_equivalence

```lean
theorem congruence_equivalence (n : ℤ) : Equivalence fun a b => n ∣ a - b := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp
  · intro a b h
    rw [← neg_sub]
    exact (dvd_neg.mpr h)
  · intro a b c h k
    have := dvd_add h k
    rwa [sub_add_sub_cancel] at this
```

Let $n$ be an integer. Then the relation $\{(a, b) \mid n \mid a - b\}$ is an equivalence relation.

*Proof.*

- We show all parts.
- First, we show that for every $x$, $n \mid x - x$.
  - Let $a$ be an integer.
  - By simplification, $n \mid a - a$.
- Next, we show that for every $x$ and $y$, if $n \mid x - y$ then $n \mid y - x$.
  - Let $a$ and $b$ be integers and suppose that $n \mid a - b$.
  - It suffices to show that $n \mid -(a - b)$.
  - Since $n \mid a - b$, $n \mid -(a - b)$, as a divisor of a number divides its negative.
- Next, we show that for every $x$, $y$, and $z$, if $n \mid x - y$ and $n \mid y - z$, then $n \mid x - z$.
  - Let $a$, $b$, and $c$ be integers and suppose that $n \mid a - b$ and $n \mid b - c$.
  - Because $n \mid a - b$ and $n \mid b - c$, we have that $n \mid a - b + (b - c)$, as a number that divides two others divides their sum.
  - We show that $n \mid a - c$.
    - Because $a - b + (b - c) = a - c$ and $n \mid a - b + (b - c)$, we have that $n \mid a - c$.
    - Therefore, $n \mid a - c$.

### classes_equal

```lean
theorem classes_equal {R : α → α → Prop} (hR : Equivalence R) {a b : α} (h : R a b) :
    {x | R a x} = {x | R b x} := by
  ext x
  constructor
  · intro hx
    exact hR.trans (hR.symm h) hx
  · intro hx
    exact hR.trans h hx
```

Let $R$ be a relation on $α$. Suppose that $R$ is an equivalence relation. Let $a$ and $b$ be elements of $α$. Suppose that $R(a, b)$. Then $\{x \mid R(a, x)\} = \{x \mid R(b, x)\}$.

*Proof.*

- By extensionality, it suffices to show that for every $x$, $x \in \{x \mid R(a, x)\}$ if and only if $x \in \{x \mid R(b, x)\}$.
- Let $x$ be an element of $α$.
- We show both directions.
- First, we show that if $x \in \{x \mid R(a, x)\}$ then $x \in \{x \mid R(b, x)\}$.
  - Suppose that $x \in \{x \mid R(a, x)\}$.
  - We show that $x \in \{x \mid R(b, x)\}$.
    - Because $R$ is an equivalence relation and $R(a, b)$, we have that $R(b, a)$ by symmetry.
    - Since $R$ is an equivalence relation, $x \in \{x \mid R(a, x)\}$, and $R(b, a)$, $x \in \{x \mid R(b, x)\}$ by transitivity.
- Next, we show that if $x \in \{x \mid R(b, x)\}$ then $x \in \{x \mid R(a, x)\}$.
  - Suppose that $x \in \{x \mid R(b, x)\}$.
  - Since $R$ is an equivalence relation, $R(a, b)$, and $x \in \{x \mid R(b, x)\}$, $x \in \{x \mid R(a, x)\}$ by transitivity.

## Logic

### contrapositive'

```lean
theorem contrapositive' (P Q : Prop) (h : ¬ Q → ¬ P) : P → Q := by
  intro hP
  by_contra hQ
  exact h hQ hP
```

Let $P$ and $Q$ be propositions. Suppose that if $Q$ is false then $P$ is false. Then if $P$ then $Q$.

*Proof.*

- Suppose that $P$.
- Suppose, for contradiction, that $Q$ is false.
- Since $P$, and if $Q$ is false then $P$ is false, we have a contradiction.

### implication_as_or

```lean
theorem implication_as_or (P Q : Prop) : (P → Q) ↔ ¬ P ∨ Q := by
  constructor
  · intro h
    by_cases hP : P
    · right
      exact h hP
    · left
      exact hP
  · rintro (h | h) hP
    · exact absurd hP h
    · exact h
```

Let $P$ and $Q$ be propositions. Then $P \Rightarrow Q \iff \neg P \lor Q$.

*Proof.*

- We show both directions.
- First, we show that if $P$ implies $Q$, then $P$ is false or $Q$.
  - Suppose that if $P$ then $Q$.
  - We consider two cases.
  - In the case where $P$:
    - It suffices to show that $Q$.
    - Since $P$, and if $P$ then $Q$, $Q$.
  - In the case where $P$ is false:
    - Since $P$ is false, $P$ is false or $Q$.
- Next, we show that if $P$ is false or $Q$, then if $P$ then $Q$.
  - Suppose that $P$ is false or $Q$.
  - We consider two cases.
  - In the case where $P$ is false and $P$:
    - Since $P$ and $P$ is false, we have a contradiction.
  - In the case where $Q$ and $P$:
    - We already know that $Q$, which is what we needed to show.

### exists_or'

```lean
theorem exists_or' (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ ∃ x, Q x := by
  constructor
  · rintro ⟨x, hP | hQ⟩
    · exact Or.inl ⟨x, hP⟩
    · exact Or.inr ⟨x, hQ⟩
  · rintro (⟨x, hP⟩ | ⟨x, hQ⟩)
    · exact ⟨x, Or.inl hP⟩
    · exact ⟨x, Or.inr hQ⟩
```

Let $P$ and $Q$ be predicates on $α$. Then there exists $x$ such that $P(x)$ or $Q(x)$, if and only if either there exists $x$ such that $P(x)$, or there exists $x$ such that $Q(x)$.

*Proof.*

- We show both directions.
- First, we show that if there exists $x$ such that $P(x)$ or $Q(x)$, then either there exists $x$ such that $P(x)$, or there exists $x$ such that $Q(x)$.
  - Suppose that there exists $x$ such that $P(x)$ or $Q(x)$.
  - We consider two cases.
  - In the case where $P(x)$ for some $x$:
    - We show that either there exists $y$ such that $P(y)$, or there exists $y$ such that $Q(y)$.
      - Because $P(x)$, we have that there exists $y$ such that $P(y)$.
      - Therefore, either there exists $y$ such that $P(y)$, or there exists $y$ such that $Q(y)$.
  - In the case where $Q(x)$ for some $x$:
    - We show that either there exists $y$ such that $P(y)$, or there exists $y$ such that $Q(y)$.
      - Because $Q(x)$, we have that there exists $y$ such that $Q(y)$.
      - Therefore, either there exists $y$ such that $P(y)$, or there exists $y$ such that $Q(y)$.
- Next, we show that if either there exists $x$ such that $P(x)$, or there exists $x$ such that $Q(x)$, then there exists $x$ such that $P(x)$ or $Q(x)$.
  - Suppose that either there exists $x$ such that $P(x)$, or there exists $x$ such that $Q(x)$.
  - We consider two cases.
  - In the case where $P(x)$ for some $x$:
    - Take $x$.
    - Since $P(x)$, $P(x)$ or $Q(x)$.
  - In the case where $Q(x)$ for some $x$:
    - Take $x$.
    - Since $Q(x)$, $P(x)$ or $Q(x)$.

### forall_and'

```lean
theorem forall_and' (P Q : α → Prop) : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ ∀ x, Q x := by
  constructor
  · intro h
    exact ⟨fun x => (h x).1, fun x => (h x).2⟩
  · intro h x
    exact ⟨h.1 x, h.2 x⟩
```

Let $P$ and $Q$ be predicates on $α$. Then for every $x$, $P(x)$ and $Q(x)$, if and only if $P(x)$ for every $x$, and $Q(x)$ for every $x$.

*Proof.*

- We show both directions.
- First, we show that if for every $x$, $P(x)$ and $Q(x)$, then $P(x)$ for every $x$, and $Q(x)$ for every $x$.
  - Suppose that for every $x$, $P(x)$ and $Q(x)$.
  - We show that $P(x)$ for every $x$, and $Q(x)$ for every $x$.
    - Because for every $x$, $P(x)$ and $Q(x)$, we have that for every $x$, $P(x)$.
    - Because for every $x$, $P(x)$ and $Q(x)$, we have that for every $x$, $Q(x)$.
    - Therefore, $P(x)$ for every $x$, and $Q(x)$ for every $x$.
- Next, we show that if $P(x)$ for every $x$, and $Q(x)$ for every $x$, then for every $x$, $P(x)$ and $Q(x)$.
  - Suppose that $P(y)$ for every $y$, and $Q(y)$ for every $y$. Let $x$ be an element of $α$.
  - We show that $P(x)$ and $Q(x)$.
    - We have that $P(x)$ by assumption.
    - We have that $Q(x)$ by assumption.
    - Therefore, $P(x)$ and $Q(x)$.

## Finite sets

### finite_union

```lean
theorem finite_union {A B : Set α} (hA : A.Finite) (hB : B.Finite) : (A ∪ B).Finite := by
  exact hA.union hB
```

Let $A$ and $B$ be sets. Suppose that $A$ and $B$ are finite. Then $A \cup B$ is finite.

*Proof.*

- Since $A$ and $B$ are finite, $A \cup B$ is finite, as the union of two finite sets is finite.

### infinite_of_superset

```lean
theorem infinite_of_superset {A B : Set α} (h : A ⊆ B) (hA : A.Infinite) : B.Infinite := by
  intro hB
  exact hA (hB.subset h)
```

Let $A$ and $B$ be sets. Suppose that $A \subseteq B$ and $A$ is infinite. Then $B$ is infinite.

*Proof.*

- Suppose, for contradiction, that $B$ is finite.
- Because $A \subseteq B$ and $B$ is finite, we have that $A$ is finite, as a subset of a finite set is finite.
- This contradicts the fact that $A$ is infinite by the definition of infinite.

### card_two_subsets

```lean
theorem card_two_subsets (A B : Finset α) [DecidableEq α] : (A ∪ B).card ≤ A.card + B.card := by
  have h := Finset.card_union_add_card_inter A B
  omega
```

Let $A$ and $B$ be finite sets of elements of $α$. Then $|A \cup B| \le |A| + |B|$.

*Proof.*

- We have that $|A \cup B| + |A \cap B| = |A| + |B|$, as $|A| + |B|$ counts the elements of $A \cap B$ twice.
- Therefore, $|A \cup B| \le |A| + |B|$ by arithmetic.
  - Suppose, for contradiction, that $|A \cup B| > |A| + |B|$.
  - Because $|A \cup B| + |A \cap B| = |A| + |B|$ and $|A \cup B| > |A| + |B|$, we have that $|A \cap B| + 1 \le 0$.
  - This contradicts the fact that $|A \cap B| + 1 \le 0$.

### pigeonhole

```lean
theorem pigeonhole {n : ℕ} (f : Fin (n + 1) → Fin n) : ∃ i j, i ≠ j ∧ f i = f j := by
  by_contra h
  push_neg at h
  have hf : Injective f := by
    intro i j hij
    by_contra hne
    exact h i j hne hij
  have := Fintype.card_le_of_injective f hf
  simp at this
```

Let $n$ be a natural number. Let $f$ be a function from $\{0, \dots, n\}$ to $\{0, \dots, n - 1\}$. Then there exist $i$ and $j$ such that $i \neq j$ and $f(i) = f(j)$.

*Proof.*

- Suppose, for contradiction, that there are no $i$ and $j$ such that $i \neq j$ and $f(i) = f(j)$.
- Then for every $i$ and $j$, if $i \neq j$ then $f(i) \neq f(j)$.
- We show that $f$ is injective.
  - Let $i$ and $j$ be elements of $\{0, \dots, n\}$ and suppose that $f(i) = f(j)$.
    - By the definition of injective, it suffices to show that for every $i$ and $j$, if $f(i) = f(j)$ then $i = j$.
  - Suppose, for contradiction, that $i \neq j$.
  - Since $f(i) = f(j)$, and for every $y$ and $z$, if $y \neq z$ then $f(y) \neq f(z)$, we have a contradiction.
- Therefore, $|\{0, \dots, n\}| \le |\{0, \dots, n - 1\}|$, as an injective function goes to a set with at least as many elements.
- This is a contradiction by simplification.

## Suprema

### sup_unique

```lean
theorem sup_unique {A : Set ℝ} {s t : ℝ} (hs : IsLUB A s) (ht : IsLUB A t) : s = t := by
  apply le_antisymm
  · exact hs.2 ht.1
  · exact ht.2 hs.1
```

Let $A$ be a set of real numbers. Let $s$ and $t$ be real numbers. Suppose that $s$ and $t$ are the least upper bound of $A$. Then $s = t$.

*Proof.*

- By antisymmetry, it suffices to show (1) $s \le t$ and (2) $t \le s$.
- First, we show that $s \le t$.
  - Because $t$ is the least upper bound of $A$, we have that $t$ is an upper bound of $A$ by the definition of least upper bound.
  - Since $s$ is the least upper bound of $A$ and $t$ is an upper bound of $A$, $s \le t$ by the definition of least upper bound.
- Next, we show that $t \le s$.
  - Because $s$ is the least upper bound of $A$, we have that $s$ is an upper bound of $A$ by the definition of least upper bound.
  - Since $t$ is the least upper bound of $A$ and $s$ is an upper bound of $A$, $t \le s$ by the definition of least upper bound.

### near_sup

```lean
theorem near_sup {A : Set ℝ} {s : ℝ} (hs : IsLUB A s) {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ A, s - ε < a := by
  by_contra h
  push_neg at h
  have h₁ : s - ε ∈ upperBounds A := h
  have h₂ : s ≤ s - ε := hs.2 h₁
  linarith
```

Let $A$ be a set of real numbers. Let $s$ be a real number. Suppose that $s$ is the least upper bound of $A$. Let $ε$ be a real number. Suppose that $0 < ε$. Then there exists $a \in A$ such that $s - ε < a$.

*Proof.*

- Suppose, for contradiction, that there is no $a \in A$ such that $s - ε < a$.
- Then for every $a \in A$, $a \le s - ε$.
- Therefore, $s - ε$ is an upper bound of $A$ by the definition of upper bound.
- Because $s$ is the least upper bound of $A$ and $s - ε$ is an upper bound of $A$, we have that $s \le s - ε$ by the definition of least upper bound.
- This contradicts the fact that $0 < ε$ by linear arithmetic.
  - Adding $0 < ε$ and $s \le s - ε$ gives a contradiction.

### sup_mono

```lean
theorem sup_mono {A B : Set ℝ} {s t : ℝ} (h : A ⊆ B) (hs : IsLUB A s) (ht : IsLUB B t) : s ≤ t := by
  apply hs.2
  intro a ha
  exact ht.1 (h ha)
```

Let $A$ and $B$ be sets of real numbers. Let $s$ and $t$ be real numbers. Suppose that $A \subseteq B$, $s$ is the least upper bound of $A$, and $t$ is the least upper bound of $B$. Then $s \le t$.

*Proof.*

- Since $s$ is the least upper bound of $A$, it suffices to show that $t$ is an upper bound of $A$.
- Let $a \in A$.
- We show that $a \le t$.
  - Because $A \subseteq B$ and $a \in A$, we have that $a \in B$ by the definition of subset.
  - Since $t$ is the least upper bound of $B$ and $a \in B$, $a \le t$ by the definition of least upper bound.

### archimedean

```lean
theorem archimedean (x : ℝ) : ∃ n : ℕ, x < n := by
  exact exists_nat_gt x
```

Let $x$ be a real number. Then there exists a natural number $n$ such that $x < n$.

*Proof.*

- By the Archimedean property, there exists a natural number $n$ such that $x < n$.

### one_over_n

```lean
theorem one_over_n {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have h₁ : 0 < 1 / ε := by positivity
  have h₂ : (0 : ℝ) < n := h₁.trans hn
  refine ⟨n, by exact_mod_cast h₂, ?_⟩
  rw [div_lt_iff₀ h₂]
  rw [div_lt_iff₀ hε] at hn
  linarith
```

Let $ε$ be a real number. Suppose that $0 < ε$. Then there exists a natural number $n$ such that $0 < n$ and $\frac{1}{n} < ε$.

*Proof.*

- By the Archimedean property, we can choose $n$ such that $\frac{1}{ε} < n$.
- Because $0 < ε$, we have that $0 < \frac{1}{ε}$ by positivity.
  - Since $0 < ε$, $0 < \frac{1}{ε}$, as a quotient of positive numbers is positive.
- Because $\frac{1}{ε} < n$ and $0 < \frac{1}{ε}$, we have that $0 < n$.
- Take $n$.
- It suffices to show that $\frac{1}{n} < ε$.
- Since $0 < n$, it suffices to show that $1 < ε n$.
- Because $\frac{1}{ε} < n$ and $0 < ε$, we have that $1 < n ε$.
- Therefore, $1 < ε n$ by linear arithmetic.
  - Suppose, for contradiction, that $ε n \le 1$.
  - Adding $1 < n ε$ and $ε n \le 1$ gives a contradiction.

## Sequences

### limit_const

```lean
theorem limit_const (c : ℝ) : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |c - c| < ε := by
  intro ε hε
  use 0
  intro n hn
  rw [sub_self, abs_zero]
  exact hε
```

Let $c$ be a real number. Then for every real number $ε > 0$, there exists a natural number $N$ such that for every natural number $n \ge N$, $|c - c| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- Take $N = 0$.
- Let $n \ge 0$ be a natural number.
- Since $0 < ε$, $|c - c| < ε$.

### limit_scaled

```lean
theorem limit_scaled {a : ℕ → ℝ} {L c : ℝ} (hc : c ≠ 0) (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |c * a n - c * L| < ε := by
  intro ε hε
  have hc' : 0 < |c| := abs_pos.mpr hc
  obtain ⟨N, hN⟩ := h (ε / |c|) (by positivity)
  use N
  intro n hn
  calc |c * a n - c * L| = |c| * |a n - L| := by rw [← mul_sub, abs_mul]
    _ < |c| * (ε / |c|) := by gcongr; exact hN n hn
    _ = ε := by field_simp
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ and $c$ be real numbers. Suppose that $c \neq 0$. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Then for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|c a(n) - c L| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- Because $c \neq 0$, we have that $0 < |c|$, as $|x| > 0$ for every $x \neq 0$.
- By assumption, since $c \neq 0$ and $ε > 0$, we can choose $N$ such that for every $n \ge N$, $|a(n) - L| < \frac{ε}{|c|}$.
- Take $N$.
- Let $n \ge N$ be a natural number.
- We have $|c a(n) - c L|$ $=$ $|c| |a(n) - L|$ (as multiplication distributes over subtraction and $|a b| = |a| \, |b|$) $<$ $|c| \frac{ε}{|c|}$ (as an inequality can be multiplied by a positive number, since $c \neq 0$ and $n \ge N$) $=$ $ε$ (by clearing denominators, since $c \neq 0$ and $ε > 0$).
  - We have $|c a(n) - c L|$ $=$ $|c (a(n) - L)|$ (as multiplication distributes over subtraction) $=$ $|c| |a(n) - L|$ (as $|a b| = |a| \, |b|$).
  - We show that $|c| |a(n) - L| < |c| \frac{ε}{|c|}$.
    - Because $n \ge N$, we have that $|a(n) - L| < \frac{ε}{|c|}$ by the choice of $N$.
    - Because $c \neq 0$, we have that $0 < |c|$.
    - Since $|a(n) - L| < \frac{ε}{|c|}$ and $0 < |c|$, $|c| |a(n) - L| < |c| \frac{ε}{|c|}$, as an inequality can be multiplied by a positive number.

### convergent_bounded

```lean
theorem convergent_bounded {a : ℕ → ℝ} {L : ℝ} (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    ∃ N, ∀ n ≥ N, |a n| < |L| + 1 := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  use N
  intro n hn
  have h₁ := hN n hn
  calc |a n| = |(a n - L) + L| := by rw [sub_add_cancel]
    _ ≤ |a n - L| + |L| := abs_add_le _ _
    _ < |L| + 1 := by linarith
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ be a real number. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Then there exists a natural number $N$ such that for every $n \ge N$, $|a(n)| < |L| + 1$.

*Proof.*

- By assumption, we can choose $N$ such that for every $n \ge N$, $|a(n) - L| < 1$.
- Take $N$.
- Let $n \ge N$ be a natural number.
- Then $|a(n) - L| < 1$ by the choice of $N$.
- We have $|a(n)|$ $=$ $|a(n) - L + L|$ $\le$ $|a(n) - L| + |L|$ (by the triangle inequality) $<$ $|L| + 1$ (by linear arithmetic, since $|a(n) - L| < 1$).
  - Suppose, for contradiction, that $|L| + 1 \le |a(n) - L| + |L|$.
  - Adding $|a(n) - L| < 1$ and $|L| + 1 \le |a(n) - L| + |L|$ gives a contradiction.

### squeeze

```lean
theorem squeeze {a b c : ℕ → ℝ} {L : ℝ} (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, |c n - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |b n - L| < ε := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha ε hε
  obtain ⟨N₂, h₂⟩ := hc ε hε
  use max N₁ N₂
  intro n hn
  have h₃ := abs_lt.mp (h₁ n (le_of_max_le_left hn))
  have h₄ := abs_lt.mp (h₂ n (le_of_max_le_right hn))
  rw [abs_lt]
  constructor
  · linarith [hab n]
  · linarith [hbc n]
```

Let $a$, $b$, and $c$ be functions from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ be a real number. Suppose that for every $n$, $a(n) \le b(n)$. Suppose that for every $n$, $b(n) \le c(n)$. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|c(n) - L| < ε$. Then for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|b(n) - L| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- By assumption, since $ε > 0$, we can choose $N_{1}$ such that for every $n \ge N_{1}$, $|a(n) - L| < ε$.
- By assumption, since $ε > 0$, we can choose $N_{2}$ such that for every $n \ge N_{2}$, $|c(n) - L| < ε$.
- Take $N = \max(N_{1}, N_{2})$.
- Let $n \ge \max(N_{1}, N_{2})$ be a natural number.
- Then $-ε < a(n) - L$ and $a(n) - L < ε$ by the choice of $N_{1}$, as $|x| < a$ means that $-a < x < a$.
- Because $n \ge \max(N_{1}, N_{2})$, we have that $-ε < c(n) - L$ and $c(n) - L < ε$ by the choice of $N_{2}$, as $|x| < a$ means that $-a < x < a$.
- As $|x| < a$ means that $-a < x < a$, it suffices to show that $-ε < b(n) - L$ and $b(n) - L < ε$.
- We show both parts.
- First, we show that $-ε < b(n) - L$.
  - Since $-ε < a(n) - L$ and $a(n) - L < ε$, and for every $y$, $a(y) \le b(y)$, $-ε < b(n) - L$ by linear arithmetic.
    - Suppose, for contradiction, that $b(n) - L \le -ε$.
    - Adding $-ε < a(n) - L$, $b(n) - L \le -ε$, and $a(n) \le b(n)$ gives a contradiction.
- Next, we show that $b(n) - L < ε$.
  - Since $-ε < c(n) - L$ and $c(n) - L < ε$, and for every $y$, $b(y) \le c(y)$, $b(n) - L < ε$ by linear arithmetic.
    - Suppose, for contradiction, that $ε \le b(n) - L$.
    - Adding $c(n) - L < ε$, $ε \le b(n) - L$, and $b(n) \le c(n)$ gives a contradiction.

### limit_nonneg

```lean
theorem limit_nonneg {a : ℕ → ℝ} {L : ℝ} (ha : ∀ n, 0 ≤ a n) (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    0 ≤ L := by
  by_contra hL
  push_neg at hL
  obtain ⟨N, hN⟩ := h (-L) (by linarith)
  have h₁ := hN N le_rfl
  rw [abs_lt] at h₁
  linarith [ha N]
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ be a real number. Suppose that for every $n$, $0 \le a(n)$. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Then $0 \le L$.

*Proof.*

- Suppose, for contradiction, that $L < 0$.
- By assumption, since $L < 0$, we can choose $N$ such that for every $n \ge N$, $|a(n) - L| < -L$.
- We have that $|a(N) - L| < -L$ by the choice of $N$.
- Therefore, $-(-L) < a(N) - L$ and $a(N) - L < -L$, as $|x| < a$ means that $-a < x < a$.
  - We have that $|a(N) - L| < -L$ if and only if $-(-L) < a(N) - L$ and $a(N) - L < -L$ (as $|x| < a$ means that $-a < x < a$).
- This contradicts the fact that $0 \le a(n)$ for every $n$ by linear arithmetic.
  - Adding $a(N) - L < -L$ and $0 \le a(N)$ gives a contradiction.

### cauchy_of_convergent

```lean
theorem cauchy_of_convergent {a : ℕ → ℝ} {L : ℝ} (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h₁ := hN m hm
  have h₂ := hN n hn
  calc |a m - a n| = |(a m - L) - (a n - L)| := by ring_nf
    _ ≤ |a m - L| + |a n - L| := abs_sub _ _
    _ < ε := by linarith
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ be a real number. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Then for every $ε > 0$, there exists a natural number $N$ such that for every $m \ge N$, for every $n \ge N$, $|a(m) - a(n)| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- By assumption, since $ε > 0$, we can choose $N$ such that for every $n \ge N$, $|a(n) - L| < \frac{ε}{2}$.
- Take $N$.
- Let $m \ge N$. Let $n \ge N$.
- Because $m \ge N$, we have that $|a(m) - L| < \frac{ε}{2}$ by the choice of $N$.
- Because $n \ge N$, we have that $|a(n) - L| < \frac{ε}{2}$ by the choice of $N$.
- We have $|a(m) - a(n)|$ $=$ $|a(m) - L - (a(n) - L)|$ (by algebra) $\le$ $|a(m) - L| + |a(n) - L|$ (as $|a - b| \le |a| + |b|$) $<$ $ε$ (by linear arithmetic, since $|a(m) - L| < \frac{ε}{2}$ and $|a(n) - L| < \frac{ε}{2}$).
  - We have $|a(m) - a(n)|$ $=$ $|a(m) - a(n) + 0|$ $=$ $|a(m) + (-a(n)) + 0|$ $=$ $|a(m) + (-(a(n) \cdot 1)) + 0|$ $=$ $|a(m) + a(n) (-1) + 0|$ $=$ $|a(m) - L - (a(n) - L)|$.
  - Suppose, for contradiction, that $ε \le |a(m) - L| + |a(n) - L|$.
  - Adding $2$ times $|a(m) - L| < \frac{ε}{2}$, $2$ times $|a(n) - L| < \frac{ε}{2}$, and $2$ times $ε \le |a(m) - L| + |a(n) - L|$ gives a contradiction.

### limit_of_sum

```lean
theorem limit_of_sum {a b : ℕ → ℝ} {L M : ℝ} (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n => a n + b n) atTop (𝓝 (L + M)) := by
  exact ha.add hb
```

Let $a$ and $b$ be functions from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ and $M$ be real numbers. Suppose that $a$ converges to $L$ and $b$ converges to $M$. Then the sequence $a + b$ converges to $L + M$.

*Proof.*

- Since $a$ converges to $L$ and $b$ converges to $M$, the sequence $a + b$ converges to $L + M$ by the sum rule for limits.

### monotone_converges

```lean
theorem monotone_converges {a : ℕ → ℝ} (ha : Monotone a) (hb : BddAbove (range a)) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  use ⨆ n, a n
  exact tendsto_atTop_ciSup ha hb
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Suppose that $a$ is monotone and bounded above. Then there exists a real number $L$ such that $a$ converges to $L$.

*Proof.*

- Take $L = \sup_{n} a(n)$.
- Since $a$ is monotone and bounded above, $a$ converges to $\sup_{n} a(n)$ by the monotone convergence theorem.

## Continuity

### linear_continuous

```lean
theorem linear_continuous (a b x₀ : ℝ) : ∀ ε > 0, ∃ δ > 0, ∀ x, |x - x₀| < δ → |(a * x + b) - (a * x₀ + b)| < ε := by
  intro ε hε
  refine ⟨ε / (|a| + 1), by positivity, ?_⟩
  intro x hx
  have h : (a * x + b) - (a * x₀ + b) = a * (x - x₀) := by ring
  rw [h, abs_mul]
  calc |a| * |x - x₀| ≤ |a| * (ε / (|a| + 1)) := by gcongr
    _ < (|a| + 1) * (ε / (|a| + 1)) := by gcongr; linarith
    _ = ε := by field_simp
```

Let $a$, $b$, and $x_{0}$ be real numbers. Then for every $ε > 0$, there exists a real number $δ > 0$ such that for every $x$, if $|x - x_{0}| < δ$ then $|a x + b - (a x_{0} + b)| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- Take $δ = \frac{ε}{|a| + 1}$.
- Because $ε > 0$, we have that $\frac{ε}{|a| + 1} > 0$ by positivity.
- It suffices to show that for every $x$, if $|x - x_{0}| < \frac{ε}{|a| + 1}$ then $|a x + b - (a x_{0} + b)| < ε$.
- Let $x$ be a real number and suppose that $|x - x_{0}| < \frac{ε}{|a| + 1}$.
- We have that $a x + b - (a x_{0} + b) = a (x - x_{0})$ by algebra.
  - We have $a x + b - (a x_{0} + b)$ $=$ $a x - a x_{0}$ $=$ $a (x - x_{0})$.
- As $|a b| = |a| \, |b|$, since $a x + b - (a x_{0} + b) = a (x - x_{0})$, it suffices to show that $|a| |x - x_{0}| < ε$.
  - We have that $|a x + b - (a x_{0} + b)| < ε$ if and only if $|a (x - x_{0})| < ε$ (since $a x + b - (a x_{0} + b) = a (x - x_{0})$), if and only if $|a| |x - x_{0}| < ε$ (as $|a b| = |a| \, |b|$).
- We have $|a| |x - x_{0}|$ $\le$ $|a| \frac{ε}{|a| + 1}$ (by monotonicity, since $|x - x_{0}| < \frac{ε}{|a| + 1}$) $<$ $(|a| + 1) \frac{ε}{|a| + 1}$ (as an inequality can be multiplied by a positive number, a quotient of positive numbers is positive, and an absolute value is never negative, since $ε > 0$) $=$ $ε$ (by clearing denominators, since $ε > 0$).
  - We show that $|a| \frac{ε}{|a| + 1} < (|a| + 1) \frac{ε}{|a| + 1}$.
    - We have that $|a| < |a| + 1$ by linear arithmetic.
      - Suppose, for contradiction, that $|a| + 1 \le |a|$.
      - This contradicts $|a| + 1 \le |a|$.
    - We show that $0 < \frac{ε}{|a| + 1}$.
      - We show that $0 < |a| + 1$.
        - We have that $0 \le |a|$, as an absolute value is never negative.
        - Therefore, $0 < |a| + 1$.
      - Since $ε > 0$ and $0 < |a| + 1$, $0 < \frac{ε}{|a| + 1}$, as a quotient of positive numbers is positive.
    - Since $|a| < |a| + 1$ and $0 < \frac{ε}{|a| + 1}$, $|a| \frac{ε}{|a| + 1} < (|a| + 1) \frac{ε}{|a| + 1}$, as an inequality can be multiplied by a positive number.
  - Since $|x - x_{0}| < \frac{ε}{|a| + 1}$, $|a| |x - x_{0}| \le |a| \frac{ε}{|a| + 1}$, as an inequality can be multiplied by a number that is not negative and an absolute value is never negative.

### continuous_sum

```lean
theorem continuous_sum {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x + g x := by
  exact hf.add hg
```

Let $f$ and $g$ be functions from $\mathbb{R}$ to $\mathbb{R}$. Suppose that $f$ and $g$ are continuous. Then the function $f + g$ is continuous.

*Proof.*

- Since $f$ and $g$ are continuous, the function $f + g$ is continuous, as a sum of continuous functions is continuous.

### fixed_point

```lean
theorem fixed_point {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h₀ : 0 ≤ f 0) (h₁ : f 1 ≤ 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, f x = x := by
  have hg : ContinuousOn (fun x => f x - x) (Icc 0 1) := hf.sub continuousOn_id
  have h : (0 : ℝ) ∈ Icc (f 1 - 1) (f 0 - 0) := by
    constructor
    · linarith
    · linarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' zero_le_one hg h
  refine ⟨x, hx, ?_⟩
  have : f x - x = 0 := hfx
  linarith
```

Let $f$ be a function from $\mathbb{R}$ to $\mathbb{R}$. Suppose that $f$ is continuous on $[0, 1]$, $0 \le f(0)$, and $f(1) \le 1$. Then there exists $x \in [0, 1]$ such that $f(x) = x$.

*Proof.*

- Because $f$ is continuous on $[0, 1]$, we have that the function $x \mapsto f(x) - x$ is continuous on $[0, 1]$, as a difference of continuous functions is continuous.
- We show that $0 \in [f(1) - 1, f(0) - 0]$.
  - We show both parts.
  - First, we show that $f(1) - 1 \le 0$.
    - Since $f(1) \le 1$, $f(1) - 1 \le 0$ by linear arithmetic.
      - Suppose, for contradiction, that $0 < f(1) - 1$.
      - Adding $f(1) \le 1$ and $0 < f(1) - 1$ gives a contradiction.
  - Next, we show that $0 \le f(0) - 0$.
    - Since $0 \le f(0)$, $0 \le f(0) - 0$ by linear arithmetic.
      - Suppose, for contradiction, that $f(0) - 0 < 0$.
      - Adding $0 \le f(0)$ and $f(0) - 0 < 0$ gives a contradiction.
- By the intermediate value theorem, since the function $x \mapsto f(x) - x$ is continuous on $[0, 1]$ and $0 \in [f(1) - 1, f(0) - 0]$, we can choose $x \in [0, 1]$ such that $f(x) - x = 0$.
- Take $x$.
- It suffices to show that $f(x) = x$.
- Since $f(x) - x = 0$, $f(x) = x$ by linear arithmetic.
  - We consider two cases.
  - In the case where $f(x) < x$:
  - Adding $f(x) - x = 0$ and $f(x) < x$ gives a contradiction.
  - In the case where $x < f(x)$:
  - Adding $f(x) - x = 0$ and $x < f(x)$ gives a contradiction.

### lipschitz_uniform

```lean
theorem lipschitz_uniform {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (h : ∀ x y, |f x - f y| ≤ C * |x - y|) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |f x - f y| < ε := by
  intro ε hε
  refine ⟨ε / C, div_pos hε hC, ?_⟩
  intro x y hxy
  calc |f x - f y| ≤ C * |x - y| := h x y
    _ < C * (ε / C) := by gcongr
    _ = ε := by field_simp
```

Let $f$ be a function from $\mathbb{R}$ to $\mathbb{R}$. Let $C$ be a real number. Suppose that $0 < C$. Suppose that for every $x$ and $y$, $|f(x) - f(y)| \le C |x - y|$. Then for every $ε > 0$, there exists a real number $δ > 0$ such that for every $x$ and $y$, if $|x - y| < δ$ then $|f(x) - f(y)| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- Take $δ = \frac{ε}{C}$.
- Because $0 < C$ and $ε > 0$, we have that $\frac{ε}{C} > 0$, as a quotient of positive numbers is positive.
- It suffices to show that for every $x$ and $y$, if $|x - y| < \frac{ε}{C}$ then $|f(x) - f(y)| < ε$.
- Let $x$ and $y$ be real numbers and suppose that $|x - y| < \frac{ε}{C}$.
- We have $|f(x) - f(y)|$ $\le$ $C |x - y|$ (since $|f(z) - f(w)| \le C |z - w|$ for every $z$ and $w$) $<$ $C \frac{ε}{C}$ (by monotonicity, since $0 < C$ and $|x - y| < \frac{ε}{C}$) $=$ $ε$ (by clearing denominators, since $0 < C$ and $ε > 0$).
  - Since $0 < C$ and $|x - y| < \frac{ε}{C}$, $C |x - y| < C \frac{ε}{C}$, as an inequality can be multiplied by a positive number.

### positive_near

```lean
theorem positive_near {f : ℝ → ℝ} {a : ℝ} (hf : ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε)
    (ha : 0 < f a) : ∃ δ > 0, ∀ x, |x - a| < δ → 0 < f x := by
  obtain ⟨δ, hδ, h⟩ := hf (f a) ha
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  have h₁ := h x hx
  rw [abs_lt] at h₁
  linarith
```

Let $f$ be a function from $\mathbb{R}$ to $\mathbb{R}$. Let $a$ be a real number. Suppose that for every $ε > 0$, there exists a real number $δ > 0$ such that for every $x$, if $|x - a| < δ$ then $|f(x) - f(a)| < ε$. Suppose that $0 < f(a)$. Then there exists a real number $δ > 0$ such that for every $x$, if $|x - a| < δ$ then $0 < f(x)$.

*Proof.*

- By assumption, since $0 < f(a)$, we can choose $δ$ such that $δ > 0$ and for every $x$, if $|x - a| < δ$ then $|f(x) - f(a)| < f(a)$.
- Take $δ$.
- It suffices to show that for every $x$, if $|x - a| < δ$ then $0 < f(x)$.
- Let $x$ be a real number and suppose that $|x - a| < δ$.
- Then $|f(x) - f(a)| < f(a)$ by the choice of $δ$.
- Therefore, $-f(a) < f(x) - f(a)$ and $f(x) - f(a) < f(a)$, as $|x| < a$ means that $-a < x < a$.
  - We have that $|f(x) - f(a)| < f(a)$ if and only if $-f(a) < f(x) - f(a)$ and $f(x) - f(a) < f(a)$ (as $|x| < a$ means that $-a < x < a$).
- Therefore, $0 < f(x)$ by linear arithmetic.
  - Suppose, for contradiction, that $f(x) \le 0$.
  - Adding $-f(a) < f(x) - f(a)$ and $f(x) \le 0$ gives a contradiction.

## Derivatives

### deriv_square

```lean
theorem deriv_square (x : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * x) x := by
  have h := hasDerivAt_pow 2 x
  simpa using h
```

Let $x$ be a real number. Then the function $x \mapsto x^{2}$ has the derivative $2 x$ at $x$.

*Proof.*

- We have that the function $x \mapsto x^{2}$ has the derivative $2 x^{2 - 1}$ at $x$ by the power rule.
- Therefore, the function $x \mapsto x^{2}$ has the derivative $2 x$ at $x$ by simplification.

### constant_of_deriv_zero

```lean
theorem constant_of_deriv_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h : ∀ x, deriv f x = 0) (x y : ℝ) :
    f x = f y := by
  exact is_const_of_deriv_eq_zero hf h x y
```

Let $f$ be a function from $\mathbb{R}$ to $\mathbb{R}$. Suppose that $f$ is differentiable. Suppose that for every $z$, $f'(z) = 0$. Let $x$ and $y$ be real numbers. Then $f(x) = f(y)$.

*Proof.*

- Since $f$ is differentiable, and for every $z$, $f'(z) = 0$, $f(x) = f(y)$, as a function whose derivative is $0$ everywhere is constant.

### same_derivative

```lean
theorem same_derivative {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ x, deriv f x = deriv g x) : ∃ c, ∀ x, f x = g x + c := by
  use f 0 - g 0
  intro x
  have hd : ∀ x, deriv (fun x => f x - g x) x = 0 := by
    intro x
    rw [deriv_fun_sub (hf x) (hg x), h x, sub_self]
  have := is_const_of_deriv_eq_zero (hf.sub hg) hd x 0
  simp only [Pi.sub_apply] at this
  linarith
```

Let $f$ and $g$ be functions from $\mathbb{R}$ to $\mathbb{R}$. Suppose that $f$ and $g$ are differentiable. Suppose that for every $x$, $f'(x) = g'(x)$. Then there exists a real number $c$ such that for every $x$, $f(x) = g(x) + c$.

*Proof.*

- Take $c = f(0) - g(0)$.
- Let $x$ be a real number.
- We show that for every $y$, $(f - g)'(y) = 0$.
  - Let $x'$ be a real number.
  - We have $(f - g)'(x')$ $=$ $f'(x') - g'(x')$ (as derivatives can be subtracted, since $f$ and $g$ are differentiable) $=$ $g'(x') - g'(x')$ (since $f'(y) = g'(y)$ for every $y$) $=$ $0$.
- Because $f$ and $g$ are differentiable, and for every $y$, $(f - g)'(y) = 0$, we have that $(f - g)(x) = (f - g)(0)$, as a function whose derivative is $0$ everywhere is constant and a difference of differentiable functions is differentiable.
- Therefore, $f(x) - g(x) = f(0) - g(0)$.
- Therefore, $f(x) = g(x) + (f(0) - g(0))$ by linear arithmetic.
  - We consider two cases.
  - In the case where $f(x) < g(x) + (f(0) - g(0))$:
  - Adding $f(x) - g(x) = f(0) - g(0)$ and $f(x) < g(x) + (f(0) - g(0))$ gives a contradiction.
  - In the case where $g(x) + (f(0) - g(0)) < f(x)$:
  - Adding $f(x) - g(x) = f(0) - g(0)$ and $g(x) + (f(0) - g(0)) < f(x)$ gives a contradiction.

## Inequalities

### am_gm_roots

```lean
theorem am_gm_roots {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √x * √y ≤ (x + y) / 2 := by
  have h : 0 ≤ (√x - √y) ^ 2 := sq_nonneg _
  have hx' : √x ^ 2 = x := Real.sq_sqrt hx
  have hy' : √y ^ 2 = y := Real.sq_sqrt hy
  nlinarith
```

Let $x$ and $y$ be real numbers. Suppose that $0 \le x$ and $0 \le y$. Then $\sqrt{x} \sqrt{y} \le \frac{x + y}{2}$.

*Proof.*

- We have that $0 \le (\sqrt{x} - \sqrt{y})^{2}$, as squares are never negative.
- Because $0 \le x$, we have that $\sqrt{x}^{2} = x$.
- Because $0 \le y$, we have that $\sqrt{y}^{2} = y$.
- Since $\sqrt{x}^{2} = x$ and $\sqrt{y}^{2} = y$, $\sqrt{x} \sqrt{y} \le \frac{x + y}{2}$ by nonlinear arithmetic.
  - Suppose, for contradiction, that $\frac{x + y}{2} < \sqrt{x} \sqrt{y}$.
  - Adding $0 \le (\sqrt{x} - \sqrt{y})^{2}$, $\sqrt{x}^{2} = x$, $\sqrt{y}^{2} = y$, and $2$ times $\frac{x + y}{2} < \sqrt{x} \sqrt{y}$ gives a contradiction.

### reverse_triangle

```lean
theorem reverse_triangle (x y : ℝ) : |x| - |y| ≤ |x - y| := by
  have h : |x| ≤ |x - y| + |y| := by
    calc |x| = |(x - y) + y| := by rw [sub_add_cancel]
      _ ≤ |x - y| + |y| := abs_add_le _ _
  linarith
```

Let $x$ and $y$ be real numbers. Then $|x| - |y| \le |x - y|$.

*Proof.*

- We have that $|x| \le |x - y| + |y|$.
  - We have $|x|$ $=$ $|x - y + y|$ $\le$ $|x - y| + |y|$ (by the triangle inequality).
- Therefore, $|x| - |y| \le |x - y|$ by linear arithmetic.
  - Suppose, for contradiction, that $|x - y| < |x| - |y|$.
  - Adding $|x| \le |x - y| + |y|$ and $|x - y| < |x| - |y|$ gives a contradiction.

### cauchy_schwarz_two

```lean
theorem cauchy_schwarz_two (a b c d : ℝ) : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  have h : 0 ≤ (a * d - b * c) ^ 2 := sq_nonneg _
  linarith [show (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * c + b * d) ^ 2 = (a * d - b * c) ^ 2 by ring]
```

Let $a$, $b$, $c$, and $d$ be real numbers. Then $(a c + b d)^{2} \le (a^{2} + b^{2}) (c^{2} + d^{2})$.

*Proof.*

- We have that $0 \le (a d - b c)^{2}$, as squares are never negative.
- Therefore, $(a c + b d)^{2} \le (a^{2} + b^{2}) (c^{2} + d^{2})$ by linear arithmetic.
  - Suppose, for contradiction, that $(a^{2} + b^{2}) (c^{2} + d^{2}) < (a c + b d)^{2}$.
  - Adding $0 \le (a d - b c)^{2}$ and $(a^{2} + b^{2}) (c^{2} + d^{2}) < (a c + b d)^{2}$ gives a contradiction.

### square_mono

```lean
theorem square_mono {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : x ^ 2 < y ^ 2 := by
  have hy : 0 < y := lt_of_le_of_lt hx h
  calc x ^ 2 = x * x := by ring
    _ ≤ x * y := by gcongr
    _ < y * y := by gcongr
    _ = y ^ 2 := by ring
```

Let $x$ and $y$ be real numbers. Suppose that $0 \le x$ and $x < y$. Then $x^{2} < y^{2}$.

*Proof.*

- Because $0 \le x$ and $x < y$, we have that $0 < y$.
- We have $x^{2}$ $=$ $x \cdot x$ (by algebra) $\le$ $x y$ (by monotonicity, since $0 \le x$ and $x < y$) $<$ $y \cdot y$ (by monotonicity, since $x < y$ and $0 < y$) $=$ $y^{2}$ (by algebra).
  - We have $x^{2}$ $=$ $x \cdot x$.
  - Since $0 \le x$ and $x < y$, $x \cdot x \le x y$, as an inequality can be multiplied by a number that is not negative.
  - Since $x < y$ and $0 < y$, $x y < y \cdot y$, as an inequality can be multiplied by a positive number.
  - We have $y \cdot y$ $=$ $y^{2}$.

### le_of_forall_small

```lean
theorem le_of_forall_small {x y : ℝ} (h : ∀ ε > 0, x ≤ y + ε) : x ≤ y := by
  by_contra hxy
  push_neg at hxy
  have := h ((x - y) / 2) (by linarith)
  linarith
```

Let $x$ and $y$ be real numbers. Suppose that for every $ε > 0$, $x \le y + ε$. Then $x \le y$.

*Proof.*

- Suppose, for contradiction, that $x > y$.
- Then $y < x$.
- Because $y < x$, and for every $ε > 0$, $x \le y + ε$, we have that $x \le y + \frac{x - y}{2}$.
  - Since $y < x$, $\frac{x - y}{2} > 0$ by linear arithmetic.
    - Suppose, for contradiction, that $\frac{x - y}{2} \le 0$.
    - Adding $y < x$ and $2$ times $\frac{x - y}{2} \le 0$ gives a contradiction.
- This contradicts the fact that $y < x$ by linear arithmetic.
  - Adding $y < x$ and $2$ times $x \le y + \frac{x - y}{2}$ gives a contradiction.

## Groups

### identity_unique

```lean
theorem identity_unique {e : G} (h : ∀ g : G, e * g = g) : e = 1 := by
  have h₁ := h 1
  rwa [mul_one] at h₁
```

Let $G$ be a group. Let $e$ be an element of $G$. Suppose that for every $g$, $e g = g$. Then $e = 1$.

*Proof.*

- Because $e g = g$ for every $g$, we have that $e \cdot 1 = 1$.
- Therefore, $e = 1$.

### cancel_left

```lean
theorem cancel_left {a b c : G} (h : a * b = a * c) : b = c := by
  calc b = a⁻¹ * (a * b) := by group
    _ = a⁻¹ * (a * c) := by rw [h]
    _ = c := by group
```

Let $G$ be a group. Let $a$, $b$, and $c$ be elements of $G$. Suppose that $a b = a c$. Then $b = c$.

*Proof.*

- We have $b$ $=$ $a^{-1} (a b)$ (by the group axioms) $=$ $a^{-1} (a c)$ (since $a b = a c$) $=$ $c$ (by the group axioms).
  - We have $b$ $=$ $1 b$ $=$ $a^{0} b$ $=$ $a^{-1 + 1} b$ $=$ $a^{-1} a b$ $=$ $a^{-1} (a b)$ (by associativity).
  - We have $a^{-1} (a c)$ $=$ $a^{-1} a c$ (by associativity) $=$ $a^{-1 + 1} c$ $=$ $a^{0} c$ $=$ $1 c$ $=$ $c$.

### inverse_of_product

```lean
theorem inverse_of_product (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  calc a * b * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by group
    _ = 1 := by group
```

Let $G$ be a group. Let $a$ and $b$ be elements of $G$. Then $(a b)^{-1} = b^{-1} a^{-1}$.

*Proof.*

- As $a b = 1$ means that $a$ and $b$ are inverse to each other, it suffices to show that $a b (b^{-1} a^{-1}) = 1$.
- We have $a b (b^{-1} a^{-1})$ $=$ $a (b b^{-1}) a^{-1}$ (by the group axioms) $=$ $1$ (by the group axioms).
  - We have $a b (b^{-1} a^{-1})$ $=$ $a b b^{-1} a^{-1}$ (by associativity) $=$ $a b^{-1 + 1} a^{-1}$ $=$ $a b^{0} a^{-1}$ $=$ $a \cdot 1 a^{-1}$ $=$ $a a^{-1}$ $=$ $a^{1 + (-1)}$.
  - The rest is long and is not shown.
  - We have $a (b b^{-1}) a^{-1}$ $=$ $a b^{1 + (-1)} a^{-1}$ $=$ $a b^{0} a^{-1}$ $=$ $a \cdot 1 a^{-1}$ $=$ $a a^{-1}$ $=$ $a^{1 + (-1)}$ $=$ $a^{0}$.
  - The rest is long and is not shown.

### hom_one

```lean
theorem hom_one (f : G →* H) : f 1 = 1 := by
  have h : f 1 * f 1 = f 1 * 1 := by
    rw [← map_mul, mul_one, mul_one]
  exact mul_left_cancel h
```

Let $G$ and $H$ be groups. Let $f$ be a homomorphism from $G$ to $H$. Then $f(1) = 1$.

*Proof.*

- We have that $f(1) \cdot f(1) = f(1) \cdot 1$, as homomorphisms preserve products.
  - We have $f(1) \cdot f(1)$ $=$ $f(1 \cdot 1)$ (as homomorphisms preserve products) $=$ $f(1)$ $=$ $f(1) \cdot 1$.
- Therefore, $f(1) = 1$ by left cancellation.

### hom_inv

```lean
theorem hom_inv (f : G →* H) (g : G) : f g⁻¹ = (f g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, inv_mul_cancel, map_one]
```

Let $G$ and $H$ be groups. Let $f$ be a homomorphism from $G$ to $H$. Let $g$ be an element of $G$. Then $f(g^{-1}) = (f(g))^{-1}$.

*Proof.*

- As $a b = 1$ means that $a$ and $b$ are inverse to each other, it suffices to show that $f(g^{-1}) f(g) = 1$.
- We have $f(g^{-1}) f(g)$ $=$ $f(g^{-1} g)$ (as homomorphisms preserve products) $=$ $f(1)$ $=$ $1$ (as homomorphisms map $1$ to $1$).

### injective_iff_ker

```lean
theorem injective_iff_ker (f : G →* H) (hf : Injective f) : f.ker = ⊥ := by
  ext g
  constructor
  · intro hg
    rw [MonoidHom.mem_ker] at hg
    have h : f g = f 1 := by rw [hg, map_one]
    exact hf h
  · intro hg
    rw [Subgroup.mem_bot] at hg
    rw [hg]
    exact one_mem _
```

Let $G$ and $H$ be groups. Let $f$ be a homomorphism from $G$ to $H$. Suppose that $f$ is injective. Then $\ker f = \{1\}$.

*Proof.*

- By extensionality, it suffices to show that for every $g \in G$, $g \in \ker f$ if and only if $g \in \{1\}$.
- Let $g$ be an element of $G$.
- We show both directions.
- First, we show that if $g \in \ker f$ then $g \in \{1\}$.
  - Suppose that $g \in \ker f$.
  - Then $f(g) = 1$.
  - Therefore, $f(g) = f(1)$, as homomorphisms map $1$ to $1$.
    - We have $f(g)$ $=$ $1$ (by assumption) $=$ $f(1)$ (as homomorphisms map $1$ to $1$).
  - Since $f$ is injective and $f(g) = f(1)$, $g \in \{1\}$ by the definition of injective.
- Next, we show that if $g \in \{1\}$ then $g \in \ker f$.
  - Suppose that $g \in \{1\}$.
  - Then $g = 1$.
  - Since $g = 1$, it suffices to show that $1 \in \ker f$.
  - As a subgroup contains $1$, $1 \in \ker f$.

### ker_normal

```lean
theorem ker_normal (f : G →* H) {k : G} (hk : k ∈ f.ker) (g : G) : g * k * g⁻¹ ∈ f.ker := by
  rw [MonoidHom.mem_ker] at *
  calc f (g * k * g⁻¹) = f g * f k * (f g)⁻¹ := by rw [map_mul, map_mul, map_inv]
    _ = f g * (f g)⁻¹ := by rw [hk, mul_one]
    _ = 1 := mul_inv_cancel _
```

Let $G$ and $H$ be groups. Let $f$ be a homomorphism from $G$ to $H$. Let $k$ be an element of $G$. Suppose that $k \in \ker f$. Let $g$ be an element of $G$. Then $g k g^{-1} \in \ker f$.

*Proof.*

- Because $k \in \ker f$, we have that $f(k) = 1$.
- It suffices to show that $f(g k g^{-1}) = 1$.
- We have $f(g k g^{-1})$ $=$ $f(g) f(k) (f(g))^{-1}$ (as homomorphisms preserve products and inverses) $=$ $f(g) (f(g))^{-1}$ (since $f(k) = 1$) $=$ $1$.
  - We have $f(g k g^{-1})$ $=$ $f(g k) f(g^{-1})$ (as homomorphisms preserve products) $=$ $f(g) f(k) f(g^{-1})$ (as homomorphisms preserve products) $=$ $f(g) f(k) (f(g))^{-1}$ (as homomorphisms preserve inverses).
  - We have $f(g) f(k) (f(g))^{-1}$ $=$ $f(g) \cdot 1 (f(g))^{-1}$ (since $f(k) = 1$) $=$ $f(g) (f(g))^{-1}$.

### abelian_iff_square

```lean
theorem abelian_iff_square (h : ∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2) (a b : G) : a * b = b * a := by
  have h₁ := h a b
  rw [pow_two, pow_two, pow_two] at h₁
  have h₂ : a * (b * a) * b = a * (a * b) * b := by
    calc a * (b * a) * b = a * b * (a * b) := by group
      _ = a * a * (b * b) := h₁
      _ = a * (a * b) * b := by group
  have h₃ : a * (b * a) = a * (a * b) := mul_right_cancel h₂
  exact (mul_left_cancel h₃).symm
```

Let $G$ be a group. Suppose that for every $y \in G$ and every $z \in G$, $(y z)^{2} = y^{2} z^{2}$. Let $a$ and $b$ be elements of $G$. Then $a b = b a$.

*Proof.*

- We have that $(a b)^{2} = a^{2} b^{2}$ by assumption.
- Therefore, $a b (a b) = a \cdot a (b \cdot b)$.
  - We have that $(a b)^{2} = a^{2} b^{2}$ if and only if $a b (a b) = a^{2} b^{2}$, if and only if $a b (a b) = a \cdot a b^{2}$, if and only if $a b (a b) = a \cdot a (b \cdot b)$.
- Therefore, $a (b a) b = a (a b) b$.
  - We have $a (b a) b$ $=$ $a b (a b)$ (by the group axioms) $=$ $a \cdot a (b \cdot b)$ (by assumption) $=$ $a (a b) b$ (by the group axioms).
    - We have $a (b a) b$ $=$ $a b a b$ (by associativity) $=$ $a b (a b)$ (by associativity).
    - We have $a \cdot a (b \cdot b)$ $=$ $a \cdot a b b$ (by associativity) $=$ $a (a b) b$ (by associativity).
- Therefore, $a (b a) = a (a b)$ by right cancellation.
- We show that $a b = b a$.
  - Because $a (b a) = a (a b)$, we have that $b a = a b$ by left cancellation.
  - Therefore, $a b = b a$.

### center_closed

```lean
theorem center_closed {x y : G} (hx : ∀ g, g * x = x * g) (hy : ∀ g, g * y = y * g) (g : G) :
    g * (x * y) = x * y * g := by
  calc g * (x * y) = g * x * y := (mul_assoc _ _ _).symm
    _ = x * g * y := by rw [hx]
    _ = x * (g * y) := mul_assoc _ _ _
    _ = x * (y * g) := by rw [hy]
    _ = x * y * g := (mul_assoc _ _ _).symm
```

Let $G$ be a group. Let $x$ and $y$ be elements of $G$. Suppose that for every $z$, $z x = x z$. Suppose that for every $z$, $z y = y z$. Let $g$ be an element of $G$. Then $g (x y) = x y g$.

*Proof.*

- We have $g (x y)$ $=$ $g x y$ (by associativity) $=$ $x g y$ (since $z x = x z$ for every $z$) $=$ $x (g y)$ (by associativity) $=$ $x (y g)$ (since $z y = y z$ for every $z$) $=$ $x y g$ (by associativity).

### subgroup_by_one_test

```lean
theorem subgroup_by_one_test {S : Set G} (hne : S.Nonempty) (h : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) :
    1 ∈ S ∧ ∀ x ∈ S, x⁻¹ ∈ S := by
  obtain ⟨a, ha⟩ := hne
  have h₁ : (1 : G) ∈ S := by
    have := h a ha a ha
    rwa [mul_inv_cancel] at this
  refine ⟨h₁, ?_⟩
  intro x hx
  have := h 1 h₁ x hx
  rwa [one_mul] at this
```

Let $G$ be a group. Let $S$ be a set of elements of $G$. Suppose that $S$ is nonempty. Suppose that for every $x \in S$, for every $y \in S$, $x y^{-1} \in S$. Then $1 \in S$ and for every $x \in S$, $x^{-1} \in S$.

*Proof.*

- Since $S$ is nonempty, we can choose $a \in S$.
- We show that $1 \in S$.
  - Because $a \in S$, we have that $a a^{-1} \in S$ by assumption.
  - Therefore, $1 \in S$.
- It suffices to show that for every $x \in S$, $x^{-1} \in S$.
- Let $x \in S$.
- Because $1 \in S$ and $x \in S$, we have that $1 x^{-1} \in S$ by assumption.
- Therefore, $x^{-1} \in S$.

### order_divides

```lean
theorem order_divides [Finite G] (g : G) : orderOf g ∣ Nat.card G := by
  exact orderOf_dvd_natCard g
```

Let $G$ be a group. Let $g$ be an element of $G$. Then $|g| \mid |G|$.

*Proof.*

- As the order of an element divides the order of the group, $|g| \mid |G|$.

### coset_eq

```lean
theorem coset_eq (K : Subgroup G) {a b : G} (h : a⁻¹ * b ∈ K) {x : G} (hx : b⁻¹ * x ∈ K) : a⁻¹ * x ∈ K := by
  have : a⁻¹ * x = (a⁻¹ * b) * (b⁻¹ * x) := by group
  rw [this]
  exact K.mul_mem h hx
```

Let $G$ be a group. Let $K$ be a subgroup of $G$. Let $a$ and $b$ be elements of $G$. Suppose that $a^{-1} b \in K$. Let $x$ be an element of $G$. Suppose that $b^{-1} x \in K$. Then $a^{-1} x \in K$.

*Proof.*

- We have that $a^{-1} x = a^{-1} b (b^{-1} x)$ by the group axioms.
  - We have $a^{-1} x$ $=$ $a^{-1} \cdot 1 x$ $=$ $a^{-1} b^{0} x$ $=$ $a^{-1} b^{-1 + 1} x$ $=$ $a^{-1} b b^{-1} x$ $=$ $a^{-1} b (b^{-1} x)$ (by associativity).
- Since $a^{-1} x = a^{-1} b (b^{-1} x)$, it suffices to show that $a^{-1} b (b^{-1} x) \in K$.
- Since $a^{-1} b \in K$ and $b^{-1} x \in K$, $a^{-1} b (b^{-1} x) \in K$, as subgroups are closed under products.

### hom_comp_injective

```lean
theorem hom_comp_injective {K : Type*} [Group K] (f : G →* H) (g : H →* K) (hf : Injective f) (hg : Injective g) :
    Injective (g.comp f) := by
  intro x y h
  exact hf (hg h)
```

Let $G$, $H$, and $K$ be groups. Let $f$ be a homomorphism from $G$ to $H$. Let $g$ be a homomorphism from $H$ to $K$. Suppose that $f$ and $g$ are injective. Then $(g \circ f)$ is injective.

*Proof.*

- Let $x$ and $y$ be elements of $G$ and suppose that $(g \circ f)(x) = (g \circ f)(y)$.
  - By the definition of injective, it suffices to show that for every $x$ and $y$, if $(g \circ f)(x) = (g \circ f)(y)$ then $x = y$.
- We show that $x = y$.
  - Because $g$ is injective and $(g \circ f)(x) = (g \circ f)(y)$, we have that $f(x) = f(y)$ by the definition of injective.
  - Since $f$ is injective and $f(x) = f(y)$, $x = y$ by the definition of injective.

## Rings

### mul_zero'

```lean
theorem mul_zero' (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← mul_add, add_zero, add_zero]
  exact add_left_cancel h
```

Let $R$ be a commutative ring. Let $a$ be an element of $R$. Then $a \cdot 0 = 0$.

*Proof.*

- We have that $a \cdot 0 + a \cdot 0 = a \cdot 0 + 0$ by left distributivity.
  - We have $a \cdot 0 + a \cdot 0$ $=$ $a (0 + 0)$ (by left distributivity) $=$ $a \cdot 0$ $=$ $a \cdot 0 + 0$.
- Therefore, $a \cdot 0 = 0$, as equal terms can be cancelled.

### neg_times_neg

```lean
theorem neg_times_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]
```

Let $R$ be a commutative ring. Let $a$ and $b$ be elements of $R$. Then $(-a) (-b) = a b$.

*Proof.*

- We have $(-a) (-b)$ $=$ $-(a (-b))$ $=$ $-(-(a b))$ $=$ $a b$.

### square_difference

```lean
theorem square_difference (a b : R) : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by
  ring
```

Let $R$ be a commutative ring. Let $a$ and $b$ be elements of $R$. Then $(a - b) (a + b) = a^{2} - b^{2}$.

*Proof.*

- By algebra, $(a - b) (a + b) = a^{2} - b^{2}$.

### ideal_with_one

```lean
theorem ideal_with_one (I : Ideal R) (h : 1 ∈ I) (r : R) : r ∈ I := by
  have := I.mul_mem_left r h
  rwa [mul_one] at this
```

Let $R$ be a commutative ring. Let $I$ be an ideal of $R$. Suppose that $1 \in I$. Let $r$ be an element of $R$. Then $r \in I$.

*Proof.*

- Because $1 \in I$, we have that $r \cdot 1 \in I$, as an ideal contains the multiples of its elements.
- Therefore, $r \in I$.

### ideal_inter

```lean
theorem ideal_inter (I J : Ideal R) {x r : R} (hx : x ∈ I ∧ x ∈ J) : r * x ∈ I ∧ r * x ∈ J := by
  exact ⟨I.mul_mem_left r hx.1, J.mul_mem_left r hx.2⟩
```

Let $R$ be a commutative ring. Let $I$ and $J$ be ideals of $R$. Let $x$ and $r$ be elements of $R$. Suppose that $x \in I$ and $x \in J$. Then $r x \in I$ and $r x \in J$.

*Proof.*

- We show that $r x \in I$ and $r x \in J$.
  - We show that $r x \in I$.
    - Therefore, $r x \in I$, as an ideal contains the multiples of its elements.
  - We show that $r x \in J$.
    - Therefore, $r x \in J$, as an ideal contains the multiples of its elements.
  - Therefore, $r x \in I$ and $r x \in J$.

### nilpotent_mul

```lean
theorem nilpotent_mul {a : R} (h : IsNilpotent a) (b : R) : IsNilpotent (a * b) := by
  obtain ⟨n, hn⟩ := h
  use n
  rw [mul_pow, hn, zero_mul]
```

Let $R$ be a commutative ring. Let $a$ be an element of $R$. Suppose that $a$ is nilpotent. Let $b$ be an element of $R$. Then $a b$ is nilpotent.

*Proof.*

- Since $a$ is nilpotent, we can choose $n$ such that $a^{n} = 0$.
- By the definition of nilpotent, it suffices to show that $(a b)^{n} = 0$.
- We have $(a b)^{n}$ $=$ $a^{n} b^{n}$ (as $(a b)^n = a^n b^n$) $=$ $0 b^{n}$ (since $a^{n} = 0$) $=$ $0$.

### cancel_in_domain

```lean
theorem cancel_in_domain [IsDomain R] {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h₁ : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero.mp h₁ with h₂ | h₂
  · exact absurd h₂ ha
  · exact sub_eq_zero.mp h₂
```

Let $R$ be an integral domain. Let $a$, $b$, and $c$ be elements of $R$. Suppose that $a \neq 0$ and $a b = a c$. Then $b = c$.

*Proof.*

- Because $a b = a c$, we have that $a (b - c) = 0$, as multiplication distributes over subtraction.
  - We have $a (b - c)$ $=$ $a b - a c$ (as multiplication distributes over subtraction) $=$ $a c - a c$ (since $a b = a c$) $=$ $0$.
- Therefore, $a = 0$ or $b - c = 0$ by the zero product property.
- We consider two cases.
- In the case where $a = 0$:
  - Since $a = 0$ and $a \neq 0$, we have a contradiction.
- In the case where $b - c = 0$:
  - Since $b - c = 0$, $b = c$.

### unit_mul

```lean
theorem unit_mul {a b : R} (ha : IsUnit a) (hb : IsUnit b) : IsUnit (a * b) := by
  exact ha.mul hb
```

Let $R$ be a commutative ring. Let $a$ and $b$ be elements of $R$. Suppose that $a$ is a unit and $b$ is a unit. Then $a b$ is a unit.

*Proof.*

- Since $a$ is a unit and $b$ is a unit, $a b$ is a unit, as a product of units is a unit.

## Linear algebra

### linear_zero

```lean
theorem linear_zero (f : V →ₗ[K] W) : f 0 = 0 := by
  exact map_zero f
```

Let $K$ be a field. Let $V$ and $W$ be vector spaces over $K$. Let $f$ be a linear map from $V$ to $W$. Then $f(0) = 0$.

*Proof.*

- As homomorphisms map $0$ to $0$, $f(0) = 0$.

### kernel_closed

```lean
theorem kernel_closed (f : V →ₗ[K] W) {x y : V} (hx : f x = 0) (hy : f y = 0) (a : K) : f (a • x + y) = 0 := by
  rw [map_add, map_smul, hx, hy, smul_zero, add_zero]
```

Let $K$ be a field. Let $V$ and $W$ be vector spaces over $K$. Let $f$ be a linear map from $V$ to $W$. Let $x$ and $y$ be elements of $V$. Suppose that $f(x) = 0$ and $f(y) = 0$. Let $a$ be an element of $K$. Then $f(a x + y) = 0$.

*Proof.*

- We have $f(a x + y)$ $=$ $f(a x) + f(y)$ (by additivity) $=$ $a f(x) + f(y)$ (as linear maps preserve scalar multiples) $=$ $a \cdot 0 + f(y)$ (since $f(x) = 0$) $=$ $a \cdot 0 + 0$ (since $f(y) = 0$) $=$ $0 + 0$ $=$ $0$.

### injective_of_kernel

```lean
theorem injective_of_kernel (f : V →ₗ[K] W) (h : ∀ x, f x = 0 → x = 0) : Injective f := by
  intro x y hxy
  have h₁ : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h₂ : x - y = 0 := h _ h₁
  exact sub_eq_zero.mp h₂
```

Let $K$ be a field. Let $V$ and $W$ be vector spaces over $K$. Let $f$ be a linear map from $V$ to $W$. Suppose that for every $x$, if $f(x) = 0$ then $x = 0$. Then $f$ is injective.

*Proof.*

- Let $x$ and $y$ be elements of $V$ and suppose that $f(x) = f(y)$.
  - By the definition of injective, it suffices to show that for every $x$ and $y$, if $f(x) = f(y)$ then $x = y$.
- Then $f(x - y) = 0$, as homomorphisms preserve differences.
  - We have $f(x - y)$ $=$ $f(x) - f(y)$ (as homomorphisms preserve differences) $=$ $f(y) - f(y)$ (since $f(x) = f(y)$) $=$ $0$.
- Because $f(x - y) = 0$, and for every $z$, if $f(z) = 0$ then $z = 0$, we have that $x - y = 0$.
- Therefore, $x = y$.

### subspace_inter

```lean
theorem subspace_inter (U U' : Submodule K V) {x y : V} (hx : x ∈ U ⊓ U') (hy : y ∈ U ⊓ U') : x + y ∈ U ⊓ U' := by
  constructor
  · exact U.add_mem hx.1 hy.1
  · exact U'.add_mem hx.2 hy.2
```

Let $K$ be a field. Let $V$ be a vector space over $K$. Let $U$ and $U'$ be subspaces. Let $x$ and $y$ be elements of $V$. Suppose that $x \in U \cap U'$ and $y \in U \cap U'$. Then $x + y \in U \cap U'$.

*Proof.*

- We show both parts.
- First, we show that $x + y \in U$.
  - Because $x \in U \cap U'$, we have that $x \in U$.
  - Because $y \in U \cap U'$, we have that $y \in U$.
  - Since $x \in U$ and $y \in U$, $x + y \in U$, as subspaces are closed under sums.
- Next, we show that $x + y \in U'$.
  - Because $x \in U \cap U'$, we have that $x \in U'$.
  - Because $y \in U \cap U'$, we have that $y \in U'$.
  - Since $x \in U'$ and $y \in U'$, $x + y \in U'$, as subspaces are closed under sums.

### eigenvectors_scale

```lean
theorem eigenvectors_scale (f : V →ₗ[K] V) {x : V} {a : K} (h : f x = a • x) (c : K) : f (c • x) = a • (c • x) := by
  calc f (c • x) = c • f x := map_smul f c x
    _ = c • (a • x) := by rw [h]
    _ = a • (c • x) := smul_comm c a x
```

Let $K$ be a field. Let $V$ be a vector space over $K$. Let $f$ be a linear map from $V$ to $V$. Let $x$ be an element of $V$. Let $a$ be an element of $K$. Suppose that $f(x) = a x$. Let $c$ be an element of $K$. Then $f(c x) = a (c x)$.

*Proof.*

- We have $f(c x)$ $=$ $c f(x)$ (as linear maps preserve scalar multiples) $=$ $c (a x)$ (since $f(x) = a x$) $=$ $a (c x)$.

### scalar_zero

```lean
theorem scalar_zero {a : K} {x : V} (h : a • x = 0) (ha : a ≠ 0) : x = 0 := by
  calc x = a⁻¹ • (a • x) := (inv_smul_smul₀ ha x).symm
    _ = 0 := by rw [h, smul_zero]
```

Let $K$ be a field. Let $V$ be a vector space over $K$. Let $a$ be an element of $K$. Let $x$ be an element of $V$. Suppose that $a x = 0$ and $a \neq 0$. Then $x = 0$.

*Proof.*

- We have $x$ $=$ $a^{-1} (a x)$ (since $a \neq 0$) $=$ $0$ (since $a x = 0$).
  - We show that $x = a^{-1} (a x)$.
    - Because $a \neq 0$, we have that $a^{-1} (a x) = x$.
    - Therefore, $x = a^{-1} (a x)$.
  - We have $a^{-1} (a x)$ $=$ $a^{-1} \cdot 0$ (since $a x = 0$) $=$ $0$.

## Open and closed sets

### open_union

```lean
theorem open_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) : IsOpen (A ∪ B) := by
  exact hA.union hB
```

Let $X$ be a topological space. Let $A$ and $B$ be sets. Suppose that $A$ and $B$ are open. Then $A \cup B$ is open.

*Proof.*

- Since $A$ and $B$ are open, $A \cup B$ is open, as the union of two open sets is open.

### open_diff

```lean
theorem open_diff {A B : Set X} (hA : IsOpen A) (hB : IsClosed B) : IsOpen (A \ B) := by
  rw [diff_eq]
  exact hA.inter hB.isOpen_compl
```

Let $X$ be a topological space. Let $A$ and $B$ be sets. Suppose that $A$ is open and $B$ is closed. Then $A \setminus B$ is open.

*Proof.*

- It suffices to show that $A \cap B^{c}$ is open.
- Because $B$ is closed, we have that $B^{c}$ is open, as a set is closed if and only if its complement is open.
- Since $A$ and $B^{c}$ are open, $A \cap B^{c}$ is open, as the intersection of two open sets is open.

### open_of_neighborhoods

```lean
theorem open_of_neighborhoods {A : Set X} (h : ∀ x ∈ A, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ A) : IsOpen A := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hxU, hUA⟩ := h x hx
  exact Filter.mem_of_superset (hU.mem_nhds hxU) hUA
```

Let $X$ be a topological space. Let $A$ be a set of elements of $X$. Suppose that for every $x \in A$, there exists $U$ such that $U$ is open, $x \in U$, and $U \subseteq A$. Then $A$ is open.

*Proof.*

- As a set is open if and only if it is a neighborhood of each of its points, it suffices to show that for every $x \in A$, $A$ is a neighborhood of $x$.
- Let $x \in A$.
- By assumption, since $x \in A$, we can choose $U$ such that $U$ is open, $x \in U$, and $U \subseteq A$.
- We show that $A$ is a neighborhood of $x$.
  - Because $U$ is open and $x \in U$, we have that $U$ is a neighborhood of $x$, as an open set is a neighborhood of each of its points.
  - Since $U \subseteq A$ and $U$ is a neighborhood of $x$, $A$ is a neighborhood of $x$.

### closure_union'

```lean
theorem closure_union' (A B : Set X) : closure A ∪ closure B ⊆ closure (A ∪ B) := by
  apply union_subset
  · exact closure_mono subset_union_left
  · exact closure_mono subset_union_right
```

Let $X$ be a topological space. Let $A$ and $B$ be sets. Then $\overline{A} \cup \overline{B} \subseteq \overline{A \cup B}$.

*Proof.*

- It suffices to show (1) $\overline{A} \subseteq \overline{A \cup B}$ and (2) $\overline{B} \subseteq \overline{A \cup B}$.
- First, we show that $\overline{A} \subseteq \overline{A \cup B}$.
  - As a larger set has a larger closure, $\overline{A} \subseteq \overline{A \cup B}$.
- Next, we show that $\overline{B} \subseteq \overline{A \cup B}$.
  - As a larger set has a larger closure, $\overline{B} \subseteq \overline{A \cup B}$.

### interior_inter'

```lean
theorem interior_inter' (A B : Set X) : interior (A ∩ B) ⊆ interior A ∩ interior B := by
  intro x hx
  constructor
  · exact interior_mono inter_subset_left hx
  · exact interior_mono inter_subset_right hx
```

Let $X$ be a topological space. Let $A$ and $B$ be sets. Then $(A \cap B)^{\circ} \subseteq A^{\circ} \cap B^{\circ}$.

*Proof.*

- Let $x \in (A \cap B)^{\circ}$.
  - By the definition of subset, it suffices to show that for every $x \in (A \cap B)^{\circ}$, $x \in A^{\circ} \cap B^{\circ}$.
- We show both parts.
- First, we show that $x \in A^{\circ}$.
  - Since $x \in (A \cap B)^{\circ}$, $x \in A^{\circ}$, as a larger set has a larger interior.
- Next, we show that $x \in B^{\circ}$.
  - Since $x \in (A \cap B)^{\circ}$, $x \in B^{\circ}$, as a larger set has a larger interior.

### closed_iff_closure

```lean
theorem closed_iff_closure (A : Set X) : IsClosed A ↔ closure A = A := by
  constructor
  · intro h
    exact h.closure_eq
  · intro h
    rw [← h]
    exact isClosed_closure
```

Let $X$ be a topological space. Let $A$ be a set. Then $A$ is closed if and only if $\overline{A} = A$.

*Proof.*

- We show both directions.
- First, we show that if $A$ is closed then $\overline{A} = A$.
  - Suppose that $A$ is closed.
  - Then $\overline{A} = A$, as a closed set is its own closure.
- Next, we show that if $\overline{A} = A$ then $A$ is closed.
  - Suppose that $\overline{A} = A$.
  - Since $\overline{A} = A$, it suffices to show that $\overline{A}$ is closed.
  - As closures are closed, $\overline{A}$ is closed.

## Continuity

### closed_preimage

```lean
theorem closed_preimage {f : X → Y} (hf : Continuous f) {C : Set Y} (hC : IsClosed C) : IsClosed (f ⁻¹' C) := by
  rw [← isOpen_compl_iff, ← preimage_compl]
  exact hC.isOpen_compl.preimage hf
```

Let $X$ and $Y$ be topological spaces. Let $f$ be a function from $X$ to $Y$. Suppose that $f$ is continuous. Let $C$ be a set of elements of $Y$. Suppose that $C$ is closed. Then $f^{-1}(C)$ is closed.

*Proof.*

- As a set is closed if and only if its complement is open and $f^{-1}(A^{c}) = f^{-1}(A)^{c}$, it suffices to show that $f^{-1}(C^{c})$ is open.
  - We have that $f^{-1}(C)$ is closed if and only if $(f^{-1}(C))^{c}$ is open (as a set is closed if and only if its complement is open), if and only if $f^{-1}(C^{c})$ is open (as $f^{-1}(A^{c}) = f^{-1}(A)^{c}$).
- Because $C$ is closed, we have that $C^{c}$ is open, as a set is closed if and only if its complement is open.
- Since $f$ is continuous and $C^{c}$ is open, $f^{-1}(C^{c})$ is open, as the preimage of an open set under a continuous function is open.

### continuous_closure

```lean
theorem continuous_closure {f : X → Y} (hf : Continuous f) (A : Set X) : f '' closure A ⊆ closure (f '' A) := by
  rw [image_subset_iff]
  apply closure_minimal
  · intro x hx
    exact subset_closure ⟨x, hx, rfl⟩
  · exact isClosed_closure.preimage hf
```

Let $X$ and $Y$ be topological spaces. Let $f$ be a function from $X$ to $Y$. Suppose that $f$ is continuous. Let $A$ be a set of elements of $X$. Then $f(\overline{A}) \subseteq \overline{f(A)}$.

*Proof.*

- It suffices to show that $\overline{A} \subseteq f^{-1}(\overline{f(A)})$.
- As the closure is the smallest closed set that contains the set, it suffices to show (1) $A \subseteq f^{-1}(\overline{f(A)})$ and (2) $f^{-1}(\overline{f(A)})$ is closed.
- First, we show that $A \subseteq f^{-1}(\overline{f(A)})$.
  - Let $x \in A$.
    - By the definition of subset, it suffices to show that for every $x \in A$, $x \in f^{-1}(\overline{f(A)})$.
  - We show that $x \in f^{-1}(\overline{f(A)})$.
    - Because $x \in A$, we have that there exists $a \in A$ such that $f(a) = f(x)$.
    - Therefore, $x \in f^{-1}(\overline{f(A)})$, as every set is contained in its closure.
- Next, we show that $f^{-1}(\overline{f(A)})$ is closed.
  - Since $f$ is continuous, $f^{-1}(\overline{f(A)})$ is closed, as the preimage of a closed set under a continuous function is closed and closures are closed.

### equal_on_dense

```lean
theorem equal_on_dense [T2Space Y] {f g : X → Y} (hf : Continuous f) (hg : Continuous g) {A : Set X} (hA : Dense A)
    (h : ∀ x ∈ A, f x = g x) : f = g := by
  exact hf.ext_on hA hg h
```

Let $X$ be a topological space. Let $Y$ be a Hausdorff space. Let $f$ and $g$ be functions from $X$ to $Y$. Suppose that $f$ and $g$ are continuous. Let $A$ be a set of elements of $X$. Suppose that $A$ is dense. Suppose that for every $x \in A$, $f(x) = g(x)$. Then $f = g$.

*Proof.*

- Since $Y$ is a Hausdorff space, $f$ and $g$ are continuous, and $A$ is dense, and for every $x \in A$, $f(x) = g(x)$, $f = g$, as continuous functions to a Hausdorff space that agree on a dense set are equal.

## Compact and connected sets

### compact_image

```lean
theorem compact_image {f : X → Y} (hf : Continuous f) {A : Set X} (hA : IsCompact A) : IsCompact (f '' A) := by
  exact hA.image hf
```

Let $X$ and $Y$ be topological spaces. Let $f$ be a function from $X$ to $Y$. Suppose that $f$ is continuous. Let $A$ be a set of elements of $X$. Suppose that $A$ is compact. Then $f(A)$ is compact.

*Proof.*

- Since $f$ is continuous and $A$ is compact, $f(A)$ is compact, as the image of a compact set under a continuous function is compact.

### compact_closed

```lean
theorem compact_closed [T2Space X] {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) : IsCompact (A ∩ B) := by
  exact hA.inter_right hB.isClosed
```

Let $X$ be a Hausdorff space. Let $A$ and $B$ be sets. Suppose that $A$ and $B$ are compact. Then $A \cap B$ is compact.

*Proof.*

- We show that $A \cap B$ is compact.
  - Because $X$ is a Hausdorff space and $B$ is compact, we have that $B$ is closed, as compact sets in a Hausdorff space are closed.
  - Since $A$ is compact and $B$ is closed, $A \cap B$ is compact, as the intersection of a compact set and a closed set is compact.

### maximum_attained

```lean
theorem maximum_attained {f : X → ℝ} (hf : Continuous f) {A : Set X} (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, f y ≤ f x := by
  exact hA.exists_isMaxOn hne hf.continuousOn
```

Let $X$ be a topological space. Let $f$ be a function from $X$ to $\mathbb{R}$. Suppose that $f$ is continuous. Let $A$ be a set of elements of $X$. Suppose that $A$ is compact and nonempty. Then there exists $x \in A$ such that for every $y \in A$, $f(y) \le f(x)$.

*Proof.*

- We show that there exists $x \in A$ such that for every $y \in A$, $f(y) \le f(x)$.
  - Because $f$ is continuous, we have that $f$ is continuous on $A$.
  - Since $A$ is compact and nonempty and $f$ is continuous on $A$, there exists $x \in A$ such that for every $y \in A$, $f(y) \le f(x)$ by the extreme value theorem.

### connected_image

```lean
theorem connected_image {f : X → Y} (hf : Continuous f) {A : Set X} (hA : IsConnected A) : IsConnected (f '' A) := by
  exact hA.image f hf.continuousOn
```

Let $X$ and $Y$ be topological spaces. Let $f$ be a function from $X$ to $Y$. Suppose that $f$ is continuous. Let $A$ be a set of elements of $X$. Suppose that $A$ is connected. Then $f(A)$ is connected.

*Proof.*

- We show that $f(A)$ is connected.
  - Because $f$ is continuous, we have that $f$ is continuous on $A$.
  - Since $A$ is connected and $f$ is continuous on $A$, $f(A)$ is connected, as the image of a connected set under a continuous function is connected.

## Metric spaces

### ball_open

```lean
theorem ball_open {x y : X} {r : ℝ} (hy : dist y x < r) : ∃ s > 0, Metric.ball y s ⊆ Metric.ball x r := by
  refine ⟨r - dist y x, by linarith, ?_⟩
  intro z hz
  rw [Metric.mem_ball] at *
  calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
    _ < r := by linarith
```

Let $X$ be a metric space. Let $x$ and $y$ be elements of $X$. Let $r$ be a real number. Suppose that $d(y, x) < r$. Then there exists a real number $s > 0$ such that $B(y, s) \subseteq B(x, r)$.

*Proof.*

- Take $s = r - d(y, x)$.
- Because $d(y, x) < r$, we have that $r - d(y, x) > 0$ by linear arithmetic.
- It suffices to show that $B(y, r - d(y, x)) \subseteq B(x, r)$.
- Let $z \in B(y, r - d(y, x))$.
- Then $d(z, y) < r - d(y, x)$.
- It suffices to show that $d(z, x) < r$.
- We have $d(z, x)$ $\le$ $d(z, y) + d(y, x)$ (by the triangle inequality) $<$ $r$ (by linear arithmetic, since $d(z, y) < r - d(y, x)$).
  - Suppose, for contradiction, that $r \le d(z, y) + d(y, x)$.
  - Adding $d(z, y) < r - d(y, x)$ and $r \le d(z, y) + d(y, x)$ gives a contradiction.

### disjoint_balls

```lean
theorem disjoint_balls {x y : X} (h : x ≠ y) : ∃ r > 0, Metric.ball x r ∩ Metric.ball y r = ∅ := by
  have hd : 0 < dist x y := dist_pos.mpr h
  refine ⟨dist x y / 2, by linarith, ?_⟩
  by_contra hne
  obtain ⟨z, hx, hy⟩ := nonempty_iff_ne_empty.mpr hne
  rw [Metric.mem_ball] at hx hy
  have h₁ : dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
  rw [dist_comm x z] at h₁
  linarith
```

Let $X$ be a metric space. Let $x$ and $y$ be elements of $X$. Suppose that $x \neq y$. Then there exists a real number $r > 0$ such that $B(x, r) \cap B(y, r) = \emptyset$.

*Proof.*

- Because $x \neq y$, we have that $0 < d(x, y)$, as different points have a positive distance.
- Take $r = \frac{d(x, y)}{2}$.
- Because $0 < d(x, y)$, we have that $\frac{d(x, y)}{2} > 0$ by linear arithmetic.
- It suffices to show that $B(x, \frac{d(x, y)}{2}) \cap B(y, \frac{d(x, y)}{2}) = \emptyset$.
- Suppose, for contradiction, that $B(x, \frac{d(x, y)}{2}) \cap B(y, \frac{d(x, y)}{2}) \neq \emptyset$.
- Then we can choose $z \in B(x, \frac{d(x, y)}{2})$ such that $z \in B(y, \frac{d(x, y)}{2})$.
- Because $z \in B(x, \frac{d(x, y)}{2})$ and $z \in B(y, \frac{d(x, y)}{2})$, we have that $d(z, x) < \frac{d(x, y)}{2}$ and $d(z, y) < \frac{d(x, y)}{2}$.
- We have that $d(x, y) \le d(x, z) + d(z, y)$ by the triangle inequality.
- Therefore, $d(x, y) \le d(z, x) + d(z, y)$ by symmetry of the distance.
  - We have that $d(x, y) \le d(x, z) + d(z, y)$ if and only if $d(x, y) \le d(z, x) + d(z, y)$ (by symmetry of the distance).
- Since $d(z, x) < \frac{d(x, y)}{2}$ and $d(z, y) < \frac{d(x, y)}{2}$, we have a contradiction by linear arithmetic.
  - Adding $2$ times $d(z, x) < \frac{d(x, y)}{2}$, $2$ times $d(z, y) < \frac{d(x, y)}{2}$, and $2$ times $d(x, y) \le d(z, x) + d(z, y)$ gives a contradiction.

### limit_unique_metric

```lean
theorem limit_unique_metric {a : ℕ → X} {x y : X} (hx : ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (a n) x < ε)
    (hy : ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (a n) y < ε) : x = y := by
  by_contra h
  have hd : 0 < dist x y / 2 := by
    have := dist_pos.mpr h
    linarith
  obtain ⟨N₁, h₁⟩ := hx _ hd
  obtain ⟨N₂, h₂⟩ := hy _ hd
  have h₃ := h₁ (max N₁ N₂) (le_max_left _ _)
  have h₄ := h₂ (max N₁ N₂) (le_max_right _ _)
  have h₅ := dist_triangle_left x y (a (max N₁ N₂))
  linarith
```

Let $X$ be a metric space. Let $a$ be a function from $\mathbb{N}$ to $X$. Let $x$ and $y$ be elements of $X$. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $d(a(n), x) < ε$. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $d(a(n), y) < ε$. Then $x = y$.

*Proof.*

- Suppose, for contradiction, that $x \neq y$.
- We show that $0 < \frac{d(x, y)}{2}$.
  - Because $x \neq y$, we have that $0 < d(x, y)$, as different points have a positive distance.
  - Therefore, $0 < \frac{d(x, y)}{2}$ by linear arithmetic.
    - Suppose, for contradiction, that $\frac{d(x, y)}{2} \le 0$.
    - Adding $0 < d(x, y)$ and $2$ times $\frac{d(x, y)}{2} \le 0$ gives a contradiction.
- By assumption, since $0 < \frac{d(x, y)}{2}$, we can choose $N_{1}$ such that for every $n \ge N_{1}$, $d(a(n), x) < \frac{d(x, y)}{2}$.
- By assumption, since $0 < \frac{d(x, y)}{2}$, we can choose $N_{2}$ such that for every $n \ge N_{2}$, $d(a(n), y) < \frac{d(x, y)}{2}$.
- We have that $d(a(\max(N_{1}, N_{2})), x) < \frac{d(x, y)}{2}$ by the choice of $N_{1}$.
- We have that $d(a(\max(N_{1}, N_{2})), y) < \frac{d(x, y)}{2}$ by the choice of $N_{2}$.
- We have that $d(x, y) \le d(a(\max(N_{1}, N_{2})), x) + d(a(\max(N_{1}, N_{2})), y)$, as distances satisfy the triangle inequality.
- Since $d(a(\max(N_{1}, N_{2})), x) < \frac{d(x, y)}{2}$ and $d(a(\max(N_{1}, N_{2})), y) < \frac{d(x, y)}{2}$, we have a contradiction by linear arithmetic.
  - Adding $2$ times $d(a(\max(N_{1}, N_{2})), x) < \frac{d(x, y)}{2}$, $2$ times $d(a(\max(N_{1}, N_{2})), y) < \frac{d(x, y)}{2}$, and $2$ times $d(x, y) \le d(a(\max(N_{1}, N_{2})), x) + d(a(\max(N_{1}, N_{2})), y)$ gives a contradiction.

### isometry_injective

```lean
theorem isometry_injective {Y : Type*} [MetricSpace Y] {f : X → Y} (h : ∀ x y, dist (f x) (f y) = dist x y) :
    Injective f := by
  intro x y hxy
  have : dist x y = 0 := by rw [← h, hxy, dist_self]
  exact dist_eq_zero.mp this
```

Let $X$ and $Y$ be metric spaces. Let $f$ be a function from $X$ to $Y$. Suppose that for every $x$ and $y$, $d(f(x), f(y)) = d(x, y)$. Then $f$ is injective.

*Proof.*

- Let $x$ and $y$ be elements of $X$ and suppose that $f(x) = f(y)$.
  - By the definition of injective, it suffices to show that for every $x$ and $y$, if $f(x) = f(y)$ then $x = y$.
- Then $d(x, y) = 0$ by assumption, as every point has the distance $0$ from itself.
  - We have $d(x, y)$ $=$ $d(f(x), f(y))$ (since $d(f(z), f(w)) = d(z, w)$ for every $z$ and $w$) $=$ $d(f(y), f(y))$ (since $f(x) = f(y)$) $=$ $0$ (as every point has the distance $0$ from itself).
- Therefore, $x = y$, as only equal points have the distance $0$.

## Homework in analysis

### upper_bound_in_set

```lean
theorem upper_bound_in_set {A : Set ℝ} {a : ℝ} (ha : a ∈ A) (h : a ∈ upperBounds A) : IsLUB A a := by
  constructor
  · exact h
  · intro b hb
    exact hb ha
```

Let $A$ be a set of real numbers. Let $a$ be a real number. Suppose that $a \in A$ and $a$ is an upper bound of $A$. Then $a$ is the least upper bound of $A$.

*Proof.*

- We show both parts.
- First, we show that $a$ is an upper bound of $A$.
  - We already know that $a$ is an upper bound of $A$, which is what we needed to show.
- Next, we show that $a$ is at most every upper bound of $A$.
  - Let $b$ be an upper bound of $A$.
  - Since $a \in A$ and $b$ is an upper bound of $A$, $a \le b$ by the definition of upper bound.

### bound_from_larger_sup

```lean
theorem bound_from_larger_sup {A B : Set ℝ} {s t : ℝ} (hA : IsLUB A s) (hB : IsLUB B t) (hst : s < t) :
    ∃ b ∈ B, b ∈ upperBounds A := by
  by_contra h
  push_neg at h
  have hs : s ∈ upperBounds B := by
    intro b hb
    by_contra hsb
    push_neg at hsb
    apply h b hb
    intro a ha
    have : a ≤ s := hA.1 ha
    linarith
  have : t ≤ s := hB.2 hs
  linarith
```

Let $A$ and $B$ be sets of real numbers. Let $s$ and $t$ be real numbers. Suppose that $s$ is the least upper bound of $A$, $t$ is the least upper bound of $B$, and $s < t$. Then there exists $b \in B$ such that $b$ is an upper bound of $A$.

*Proof.*

- Suppose, for contradiction, that there is no $b \in B$ such that $b$ is an upper bound of $A$.
- Then for every $b \in B$, $b$ is not an upper bound of $A$.
- We show that $s$ is an upper bound of $B$.
  - Let $b \in B$.
  - Suppose, for contradiction, that $b > s$.
  - Then $s < b$.
  - Since $b \in B$, and for every $y \in B$, $y$ is not an upper bound of $A$, it suffices to show that $b$ is an upper bound of $A$.
  - Let $a \in A$.
  - Because $s$ is the least upper bound of $A$ and $a \in A$, we have that $a \le s$ by the definition of least upper bound.
  - Since $s < b$ and $a \le s$, $a \le b$ by linear arithmetic.
    - Suppose, for contradiction, that $b < a$.
    - Adding $s < b$, $a \le s$, and $b < a$ gives a contradiction.
- Because $t$ is the least upper bound of $B$ and $s$ is an upper bound of $B$, we have that $t \le s$ by the definition of least upper bound.
- This contradicts the fact that $s < t$ by linear arithmetic.
  - Adding $s < t$ and $t \le s$ gives a contradiction.

### sup_of_rationals

```lean
theorem sup_of_rationals {a b : ℝ} (hab : a < b) : IsLUB {x : ℝ | x ∈ Set.range ((↑) : ℚ → ℝ) ∧ a ≤ x ∧ x ≤ b} b := by
  constructor
  · rintro x ⟨-, -, hx⟩
    exact hx
  · intro c hc
    by_contra hcb
    push_neg at hcb
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (max_lt hab hcb)
    have haq : a < q := lt_of_le_of_lt (le_max_left a c) hq₁
    have hcq : c < q := lt_of_le_of_lt (le_max_right a c) hq₁
    have : (q : ℝ) ≤ c := hc ⟨⟨q, rfl⟩, haq.le, hq₂.le⟩
    linarith
```

Let $a$ and $b$ be real numbers. Suppose that $a < b$. Then $b$ is the least upper bound of $\{x \mid x \in \mathbb{Q} \land a \le x \land x \le b\}$.

*Proof.*

- We show both parts.
- First, we show that $b$ is an upper bound of $\{x \mid x \in \mathbb{Q} \land a \le x \land x \le b\}$.
  - Let $x \in \{x \mid x \in \mathbb{Q} \land a \le x \land x \le b\}$.
  - Then $x \le b$.
- Next, we show that $b$ is at most every upper bound of $\{x \mid x \in \mathbb{Q} \land a \le x \land x \le b\}$.
  - Let $c$ be an upper bound of $\{x \mid x \in \mathbb{Q} \land a \le x \land x \le b\}$.
  - Suppose, for contradiction, that $b > c$.
  - Then $c < b$.
  - As there is a rational number between any two different real numbers, since $a < b$ and $c < b$, we can choose $q$ such that $\max(a, c) < q$ and $q < b$.
  - Because $\max(a, c) < q$, we have that $a < q$.
  - Because $\max(a, c) < q$, we have that $c < q$.
  - Because $c$ is an upper bound of $\{x \mid x \in \mathbb{Q} \land a \le x \land x \le b\}$, $q < b$, and $a < q$, we have that $q \le c$ by the definition of upper bound.
  - This contradicts the fact that $c < q$ by linear arithmetic.
    - Adding $c < q$ and $q \le c$ gives a contradiction.

### root_sequence_bounded

```lean
theorem root_sequence_bounded {x : ℕ → ℝ} (h₀ : x 0 = 0) (h : ∀ n, x (n + 1) = √(2 + x n)) (n : ℕ) :
    0 ≤ x n ∧ x n ≤ 2 := by
  induction n with
  | zero =>
    rw [h₀]
    norm_num
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    rw [h n]
    constructor
    · exact Real.sqrt_nonneg _
    · rw [Real.sqrt_le_left (by norm_num)]
      linarith
```

Let $x$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Suppose that $x(0) = 0$. Suppose that for every $y$, $x(y + 1) = \sqrt{2 + x(y)}$. Let $n$ be a natural number. Then $0 \le x(n)$ and $x(n) \le 2$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - Since $x(0) = 0$, it suffices to show that $0 \le 0$ and $0 \le 2$.
  - By numerical computation, $0 \le 0$ and $0 \le 2$.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - Since $x(y + 1) = \sqrt{2 + x(y)}$ for every $y$, it suffices to show that $0 \le \sqrt{2 + x(n)}$ and $\sqrt{2 + x(n)} \le 2$.
  - We show both parts.
  - First, we show that $0 \le \sqrt{2 + x(n)}$.
    - As a square root is never negative, $0 \le \sqrt{2 + x(n)}$.
  - Next, we show that $\sqrt{2 + x(n)} \le 2$.
    - As squaring keeps the order of numbers that are not negative, it suffices to show that $2 + x(n) \le 2^{2}$.
    - Since $x(n) \le 2$, $2 + x(n) \le 2^{2}$ by linear arithmetic.
      - Suppose, for contradiction, that $2^{2} < 2 + x(n)$.
      - Adding $x(n) \le 2$ and $2^{2} < 2 + x(n)$ gives a contradiction.

### root_sequence_increasing

```lean
theorem root_sequence_increasing {x : ℕ → ℝ} (h : ∀ n, x (n + 1) = √(2 + x n)) (hx : ∀ n, 0 ≤ x n ∧ x n ≤ 2) :
    Monotone x := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨h₁, h₂⟩ := hx n
  rw [h n]
  apply Real.le_sqrt_of_sq_le
  nlinarith
```

Let $x$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Suppose that for every $n$, $x(n + 1) = \sqrt{2 + x(n)}$. Suppose that for every $n$, $0 \le x(n)$ and $x(n) \le 2$. Then $x$ is monotone.

*Proof.*

- As a sequence is monotone if no term is larger than the next one, it suffices to show that for every $n$, $x(n) \le x(n + 1)$.
- Let $n$ be a natural number.
- Because for every $y$, $0 \le x(y)$ and $x(y) \le 2$, we have that $0 \le x(n)$ and $x(n) \le 2$.
- Since $x(y + 1) = \sqrt{2 + x(y)}$ for every $y$, it suffices to show that $x(n) \le \sqrt{2 + x(n)}$.
- As squaring keeps the order of numbers that are not negative, it suffices to show that $x(n)^{2} \le 2 + x(n)$.
- Since $0 \le x(n)$ and $x(n) \le 2$, $x(n)^{2} \le 2 + x(n)$ by nonlinear arithmetic.
  - Suppose, for contradiction, that $2 + x(n) < x(n)^{2}$.
  - Adding $x(n) \le 2$, $2 + x(n) < x(n)^{2}$, and $0 \le (0 - x(n)) (x(n) - 2)$ gives a contradiction.

### subsequence_converges

```lean
theorem subsequence_converges {a : ℕ → ℝ} {L : ℝ} (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a (φ n) - L| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  use N
  intro n hn
  apply hN
  calc φ n ≥ n := hφ.id_le n
    _ ≥ N := hn
```

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ be a real number. Suppose that for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Let $φ$ be a function from $\mathbb{N}$ to $\mathbb{N}$. Suppose that $φ$ is strictly increasing. Then for every $ε > 0$, there exists a natural number $N$ such that for every $n \ge N$, $|a(φ(n)) - L| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- By assumption, since $ε > 0$, we can choose $N$ such that for every $n \ge N$, $|a(n) - L| < ε$.
- Take $N$.
- Let $n \ge N$ be a natural number.
- By the choice of $N$, it suffices to show that $φ(n) \ge N$.
- We have $φ(n)$ $\ge$ $n$ (as a strictly increasing function on $\mathbb{N}$ has a value of at least $n$ at each $n$, since $φ$ is strictly increasing) $\ge$ $N$ (by assumption).

## Homework in algebra

### dvd_refl'

```lean
theorem dvd_refl' (a : ℤ) : a ∣ a := by
  use 1
  ring
```

Let $a$ be an integer. Then $a \mid a$.

*Proof.*

- By the definition of divisibility, it suffices to show that $a = a \cdot 1$.
- By algebra, $a = a \cdot 1$.

### dvd_not_symmetric

```lean
theorem dvd_not_symmetric : ¬ ∀ a b : ℤ, a ∣ b → b ∣ a := by
  intro h
  have h₁ : (1 : ℤ) ∣ 2 := by
    use 2
    norm_num
  have h₂ : (2 : ℤ) ∣ 1 := h 1 2 h₁
  omega
```

It is not the case that for all integers $a$ and $b$, if $a \mid b$ then $b \mid a$.

*Proof.*

- Suppose, for contradiction, that for all integers $a$ and $b$, if $a \mid b$ then $b \mid a$.
- We show that $1 \mid 2$.
  - By the definition of divisibility, it suffices to show that $2 = 1 \cdot 2$.
  - By numerical computation, $2 = 1 \cdot 2$.
- Because $1 \mid 2$, and for all integers $a$ and $b$, if $a \mid b$ then $b \mid a$, we have that $2 \mid 1$.
- This is a contradiction by arithmetic.

### trivial_of_coprime_powers

```lean
theorem trivial_of_coprime_powers {g : G} {m n : ℕ} (hm : g ^ m = 1) (hn : g ^ n = 1) (h : m.Coprime n) : g = 1 := by
  have h₁ : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hm
  have h₂ : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hn
  have h₃ : orderOf g ∣ m.gcd n := Nat.dvd_gcd h₁ h₂
  rw [h] at h₃
  rw [← orderOf_eq_one_iff]
  exact Nat.dvd_one.mp h₃

/-- The elements that commute with `a` form a subgroup. -/
```

Let $G$ be a group. Let $g$ be an element of $G$. Let $m$ and $n$ be natural numbers. Suppose that $g^{m} = 1$, $g^{n} = 1$, and $m$ and $n$ are coprime. Then $g = 1$.

*Proof.*

- Because $g^{m} = 1$, we have that $|g| \mid m$, as the order of an element divides every exponent that gives $1$.
- Because $g^{n} = 1$, we have that $|g| \mid n$, as the order of an element divides every exponent that gives $1$.
- Because $|g| \mid m$ and $|g| \mid n$, we have that $|g| \mid \gcd(m, n)$, as a common divisor of two numbers divides their greatest common divisor.
- Because $m$ and $n$ are coprime and $|g| \mid \gcd(m, n)$, we have that $|g| \mid 1$.
- As only $1$ has the order $1$, it suffices to show that $|g| = 1$.
- Since $|g| \mid 1$, $|g| = 1$, as only $1$ divides $1$.

### centralizer_closed

```lean
theorem centralizer_closed (a : G) :
    a * 1 = 1 * a ∧ (∀ x y, a * x = x * a → a * y = y * a → a * (x * y) = x * y * a) ∧
      ∀ x, a * x = x * a → a * x⁻¹ = x⁻¹ * a := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x y hx hy
    calc a * (x * y) = a * x * y := by rw [mul_assoc]
      _ = x * a * y := by rw [hx]
      _ = x * (a * y) := by rw [mul_assoc]
      _ = x * (y * a) := by rw [hy]
      _ = x * y * a := by rw [mul_assoc]
  · intro x hx
    calc a * x⁻¹ = x⁻¹ * (x * a) * x⁻¹ := by group
      _ = x⁻¹ * (a * x) * x⁻¹ := by rw [hx]
      _ = x⁻¹ * a := by group
```

Let $G$ be a group. Let $a$ be an element of $G$. Then $a \cdot 1 = 1 a$; for every $x$ and $y$, if $a x = x a$ and $a y = y a$, then $a (x y) = x y a$; and for every $x$, if $a x = x a$ then $a x^{-1} = x^{-1} a$.

*Proof.*

- We have that $a \cdot 1 = 1 a$ by simplification.
- We show the other parts.
- First, we show that for every $x$ and $y$, if $a x = x a$ and $a y = y a$, then $a (x y) = x y a$.
  - Let $x$ and $y$ be elements of $G$ and suppose that $a x = x a$ and $a y = y a$.
  - We have $a (x y)$ $=$ $a x y$ (by associativity) $=$ $x a y$ (since $a x = x a$) $=$ $x (a y)$ (by associativity) $=$ $x (y a)$ (since $a y = y a$) $=$ $x y a$ (by associativity).
- Next, we show that for every $x$, if $a x = x a$ then $a x^{-1} = x^{-1} a$.
  - Let $x$ be an element of $G$ and suppose that $a x = x a$.
  - We have $a x^{-1}$ $=$ $x^{-1} (x a) x^{-1}$ (by the group axioms) $=$ $x^{-1} (a x) x^{-1}$ (since $a x = x a$) $=$ $x^{-1} a$ (by the group axioms).
    - We have $a x^{-1}$ $=$ $1 a x^{-1}$ $=$ $x^{0} a x^{-1}$ $=$ $x^{-1 + 1} a x^{-1}$ $=$ $x^{-1} x a x^{-1}$ $=$ $x^{-1} (x a) x^{-1}$ (by associativity).
    - We have $x^{-1} (a x) x^{-1}$ $=$ $x^{-1} a x x^{-1}$ (by associativity) $=$ $x^{-1} a x^{-1 + 1}$ $=$ $x^{-1} a x^{0}$ $=$ $x^{-1} a \cdot 1$ $=$ $x^{-1} a$.

### cyclic_inter_trivial

```lean
theorem cyclic_inter_trivial {a b : G} (h : (orderOf a).Coprime (orderOf b)) :
    Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have h₁ : orderOf x ∣ orderOf a := orderOf_dvd_of_mem_zpowers hx.1
  have h₂ : orderOf x ∣ orderOf b := orderOf_dvd_of_mem_zpowers hx.2
  have h₃ : orderOf x ∣ (orderOf a).gcd (orderOf b) := Nat.dvd_gcd h₁ h₂
  rw [h] at h₃
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h₃)
```

Let $G$ be a group. Let $a$ and $b$ be elements of $G$. Suppose that $|a|$ and $|b|$ are coprime. Then $\langle a \rangle \cap \langle b \rangle = \{1\}$.

*Proof.*

- As a subgroup is trivial if $1$ is its only element, it suffices to show that for every $x \in \langle a \rangle \cap \langle b \rangle$, $x = 1$.
- Let $x \in \langle a \rangle \cap \langle b \rangle$.
- Then $|x| \mid |a|$, as the order of an element of a cyclic group divides the order of a generator.
- Because $x \in \langle a \rangle \cap \langle b \rangle$, we have that $|x| \mid |b|$, as the order of an element of a cyclic group divides the order of a generator.
- Because $|x| \mid |a|$ and $|x| \mid |b|$, we have that $|x| \mid \gcd(|a|, |b|)$, as a common divisor of two numbers divides their greatest common divisor.
- Because $|a|$ and $|b|$ are coprime and $|x| \mid \gcd(|a|, |b|)$, we have that $|x| \mid 1$.
- We show that $x = 1$.
  - Because $|x| \mid 1$, we have that $|x| = 1$, as only $1$ divides $1$.
  - Therefore, $x = 1$, as only $1$ has the order $1$.

## Homework in linear algebra

### trace_add'

```lean
theorem trace_add' (A B : Matrix (Fin n) (Fin n) ℝ) : (A + B).trace = A.trace + B.trace := by
  calc (A + B).trace = ∑ i, (A i i + B i i) := rfl
    _ = ∑ i, A i i + ∑ i, B i i := Finset.sum_add_distrib
    _ = A.trace + B.trace := rfl
```

Let $n$ be a natural number. Let $A$ and $B$ be square matrices of size $n$ over $\mathbb{R}$. Then $\operatorname{tr} (A + B) = \operatorname{tr} A + \operatorname{tr} B$.

*Proof.*

- We have $\operatorname{tr} (A + B)$ $=$ $\sum_{i} (A(i, i) + B(i, i))$ $=$ $\sum_{i} A(i, i) + \sum_{i} B(i, i)$ (as sums can be added term by term) $=$ $\operatorname{tr} A + \operatorname{tr} B$.

### trace_comm

```lean
theorem trace_comm (A B : Matrix (Fin n) (Fin n) ℝ) : (A * B).trace = (B * A).trace := by
  calc (A * B).trace = ∑ i, ∑ j, A i j * B j i := rfl
    _ = ∑ j, ∑ i, A i j * B j i := Finset.sum_comm
    _ = ∑ j, ∑ i, B j i * A i j := by simp only [mul_comm]
    _ = (B * A).trace := rfl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
```

Let $n$ be a natural number. Let $A$ and $B$ be square matrices of size $n$ over $\mathbb{R}$. Then $\operatorname{tr} (A B) = \operatorname{tr} (B A)$.

*Proof.*

- We have $\operatorname{tr} (A B)$ $=$ $\sum_{i} \sum_{j} A(i, j) B(j, i)$ $=$ $\sum_{j} \sum_{i} A(i, j) B(j, i)$ (as the order of two finite sums can be changed) $=$ $\sum_{j} \sum_{i} B(j, i) A(i, j)$ (by simplification) $=$ $\operatorname{tr} (B A)$.
  - We have $\sum_{j} \sum_{i} A(i, j) B(j, i)$ $=$ $\sum_{j} \sum_{i} B(j, i) A(i, j)$ (by commutativity).

### subspace_criterion

```lean
theorem subspace_criterion {S : Set V} (hne : S.Nonempty) (h : ∀ x ∈ S, ∀ y ∈ S, ∀ c : K, c • x + y ∈ S) :
    (0 : V) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ ∀ x ∈ S, ∀ c : K, c • x ∈ S := by
  obtain ⟨v, hv⟩ := hne
  have h₀ : (0 : V) ∈ S := by
    have := h v hv v hv (-1)
    rwa [neg_one_smul, neg_add_cancel] at this
  refine ⟨h₀, ?_, ?_⟩
  · intro x hx y hy
    have := h x hx y hy 1
    rwa [one_smul] at this
  · intro x hx c
    have := h x hx 0 h₀ c
    rwa [add_zero] at this
```

Let $K$ be a field. Let $V$ be a vector space over $K$. Let $S$ be a set of elements of $V$. Suppose that $S$ is nonempty. Suppose that for every $x \in S$, every $y \in S$, and every $c \in K$, $c x + y \in S$. Then $0 \in S$, and $x + y \in S$ for every $x \in S$, for every $y \in S$, and $c x \in S$ for every $x \in S$, for every $c \in K$.

*Proof.*

- Since $S$ is nonempty, we can choose $v \in S$.
- We show that $0 \in S$.
  - Because $v \in S$, we have that $(-1) v + v \in S$ by assumption.
  - Therefore, $-v + v \in S$.
  - Therefore, $0 \in S$.
- We show the other parts.
- First, we show that for every $x \in S$, for every $y \in S$, $x + y \in S$.
  - Let $x \in S$. Let $y \in S$.
  - Because $x \in S$ and $y \in S$, we have that $1 x + y \in S$ by assumption.
  - Therefore, $x + y \in S$.
- Next, we show that for every $x \in S$, for every $c \in K$, $c x \in S$.
  - Let $x \in S$. Let $c$ be an element of $K$.
  - Because $0 \in S$ and $x \in S$, we have that $c x + 0 \in S$ by assumption.
  - Therefore, $c x \in S$.

## Homework in discrete mathematics

### odd_product_iff

```lean
theorem odd_product_iff (a b : ℤ) : Odd (a * b) ↔ Odd a ∧ Odd b := by
  constructor
  · intro h
    by_contra hab
    rw [not_and_or, Int.not_odd_iff_even, Int.not_odd_iff_even] at hab
    rcases hab with ha | hb
    · have : Even (a * b) := ha.mul_right b
      exact Int.not_even_iff_odd.mpr h this
    · have : Even (a * b) := hb.mul_left a
      exact Int.not_even_iff_odd.mpr h this
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    use 2 * k * l + k + l
    rw [hk, hl]
    ring
```

Let $a$ and $b$ be integers. Then $a b$ is odd if and only if $a$ and $b$ are odd.

*Proof.*

- We show both directions.
- First, we show that if $a b$ is odd then $a$ and $b$ are odd.
  - Suppose that $a b$ is odd.
  - Suppose, for contradiction, that it is not the case that $a$ and $b$ are odd.
  - Then $a$ is even or $b$ is even.
  - We consider two cases.
  - In the case where $a$ is even:
    - Because $a$ is even, we have that $a b$ is even, as a multiple of an even number is even.
    - This contradicts the fact that $a b$ is odd.
  - In the case where $b$ is even:
    - Because $b$ is even, we have that $a b$ is even, as a multiple of an even number is even.
    - This contradicts the fact that $a b$ is odd.
- Next, we show that if $a$ and $b$ are odd then $a b$ is odd.
  - Suppose that $a$ and $b$ are odd.
  - Then we can choose $k$ and $l$ such that $a = 2 k + 1$ and $b = 2 l + 1$.
  - By the definition of odd, it suffices to show that $a b = 2 (2 k l + k + l) + 1$.
  - Since $a = 2 k + 1$ and $b = 2 l + 1$, it suffices to show that $(2 k + 1) (2 l + 1) = 2 (2 k l + k + l) + 1$.
    - We have that $a b = 2 (2 k l + k + l) + 1$ if and only if $(2 k + 1) b = 2 (2 k l + k + l) + 1$ (since $a = 2 k + 1$), if and only if $(2 k + 1) (2 l + 1) = 2 (2 k l + k + l) + 1$ (since $b = 2 l + 1$).
  - By algebra, $(2 k + 1) (2 l + 1) = 2 (2 k l + k + l) + 1$.
    - We have $(2 k + 1) (2 l + 1)$ $=$ $1 + k \cdot 2 + k l \cdot 4 + l \cdot 2$ $=$ $2 (2 k l + k + l) + 1$.

### irrational_add_rational

```lean
theorem irrational_add_rational {x y : ℝ} (hx : Irrational x) (hy : ¬ Irrational y) : Irrational (x + y) := by
  intro h
  rw [irrational_iff_ne_rational] at hy
  push_neg at hy
  obtain ⟨a, b, hb, hy⟩ := hy
  obtain ⟨q, hq⟩ := h
  apply hx
  use q - a / b
  push_cast
  linarith
```

Let $x$ and $y$ be real numbers. Suppose that $x$ is irrational and $y$ is rational. Then $x + y$ is irrational.

*Proof.*

- Suppose, for contradiction, that $x + y$ is rational.
- Because $y$ is rational, we have that it is not the case that for all integers $a$ and $b$, if $b \neq 0$ then $y \neq \frac{a}{b}$, as the rational numbers are the quotients of integers.
- Therefore, there exist integers $a$ and $b$ such that $b \neq 0$ and $y = \frac{a}{b}$.
- Let $a$ and $b$ be such that $b \neq 0$ and $y = \frac{a}{b}$.
- Since $x + y$ is rational, we can choose $q$ such that $q = x + y$.
- Since $x$ is irrational, it suffices to show that $x$ is rational.
- Take $q - \frac{a}{b}$.
- By simplification, it suffices to show that $q - \frac{a}{b} = x$.
- Since $y = \frac{a}{b}$ and $q = x + y$, $q - \frac{a}{b} = x$ by linear arithmetic.
  - We consider two cases.
  - In the case where $q - \frac{a}{b} < x$:
  - Adding $y = \frac{a}{b}$, $q = x + y$, and $q - \frac{a}{b} < x$ gives a contradiction.
  - In the case where $x < q - \frac{a}{b}$:
  - Adding $y = \frac{a}{b}$, $q = x + y$, and $x < q - \frac{a}{b}$ gives a contradiction.

### sum_of_squares_formula

```lean
theorem sum_of_squares_formula (n : ℕ) : 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring
```

Let $n$ be a natural number. Then $6 \sum_{i = 0}^{n} i^{2} = n (n + 1) (2 n + 1)$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - By simplification, $6 \sum_{i = 0}^{0} i^{2} = 0 (0 + 1) (2 \cdot 0 + 1)$.
    - We have $6 \sum_{i = 0}^{0} i^{2}$ $=$ $6 \sum_{x \in \{ 0 \}} x^{2}$ $=$ $6 \cdot 0^{2}$ (as a sum with one term is that term) $=$ $6 \cdot 0$ $=$ $0$ $=$ $0 \cdot 1$ $=$ $0 (0 + 1)$ $=$ $0 (2 \cdot 0 + 1)$.
    - The rest is long and is not shown.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - By left distributivity, and as the last term can be taken out of the sum, since $6 \sum_{i = 0}^{n} i^{2} = n (n + 1) (2 n + 1)$, it suffices to show that $n (n + 1) (2 n + 1) + 6 (n + 1)^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$.
    - We have that $6 \sum_{i = 0}^{n + 1} i^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$ if and only if $6 (\sum_{x = 0}^{n} x^{2} + (n + 1)^{2}) = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$ (as the last term can be taken out of the sum), if and only if $6 \sum_{x = 0}^{n} x^{2} + 6 (n + 1)^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$ (by left distributivity), if and only if $n (n + 1) (2 n + 1) + 6 (n + 1)^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$ (since $6 \sum_{i = 0}^{n} i^{2} = n (n + 1) (2 n + 1)$).
  - By algebra, $n (n + 1) (2 n + 1) + 6 (n + 1)^{2} = (n + 1) (n + 1 + 1) (2 (n + 1) + 1)$.
    - We have $n (n + 1) (2 n + 1) + 6 (n + 1)^{2}$ $=$ $6 + n \cdot 13 + n^{2} \cdot 9 + n^{3} \cdot 2$ $=$ $(n + 1) (n + 1 + 1) (2 (n + 1) + 1)$.
