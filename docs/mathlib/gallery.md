# A gallery of ordinary proofs

Written by `lean/mathlib/gallery.py` from `DistillMathlib/Gallery.lean`; do not edit. The Lean is what a
person wrote, and the English is what Distill shows for it. 30 of 30 are explained in full.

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
  - Since $a m n = a (m n)$, $a \mid a m n$ by the definition of divisibility.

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

Let $n$ be a natural number. Then either there exists $k$ such that $n = 2 k$, or there exists $k$ such that $n = 2 k + 1$.

*Proof.*

- We proceed by induction on $n$.
- Base case:
  - It suffices to show that there exists $k$ such that $0 = 2 k$.
  - We claim that $k = 0$ works.
- Inductive step:
  - Suppose that the claim holds for $n$.
  - Since either there exists $k$ such that $n = 2 k$, or there exists $k$ such that $n = 2 k + 1$, we consider two cases.
  - In the case where $n = 2 k$ for some $k$:
    - It suffices to show that there exists $y$ such that $n + 1 = 2 y + 1$.
    - Take $k$.
    - Since $n = 2 k$, $n + 1 = 2 k + 1$ by arithmetic.
  - In the case where $n = 2 k + 1$ for some $k$:
    - It suffices to show that there exists $y$ such that $n + 1 = 2 y$.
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
    - Suppose that $2^{k} + 1 \le k + 1$.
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
- Because $n$ is not even, we have that $n$ is odd.
- Because $n$ is odd, we have that $n^{2}$ is odd, as powers of an odd number are odd.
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
  - Suppose that it is not the case that $n \bmod 3 = 0$, $n \bmod 3 = 1$, or $n \bmod 3 = 2$.
  - Suppose that $n \bmod 3 < 2$.
  - Suppose that $n \bmod 3 < 1$.
  - Suppose that $n \bmod 3 < 0$.
  - Because $3 (n / 3) \le n$ and $n \bmod 3 < 2$, we have that $n \le 3 (n / 3) + 1$.
  - Because $n \bmod 3 < 1$, $3 (n / 3) \le n$, and $n \le 3 (n / 3) + 1$, we have that $n = 3 (n / 3)$.
  - Since $n = 3 (n / 3)$ and $n \bmod 3 < 0$, we have a contradiction.
  - Suppose that $0 < n \bmod 3$.
  - Since $n = 3 (n / 3)$ and $0 < n \bmod 3$, we have a contradiction.
  - Suppose that $1 < n \bmod 3$.
  - Since $1 < n \bmod 3$, $3 (n / 3) \le n$, and $n \le 3 (n / 3) + 1$, we have a contradiction.
  - Suppose that $2 < n \bmod 3$.
  - The rest is long and is not shown.
- Since $n \bmod 3 = 0$, $n \bmod 3 = 1$, or $n \bmod 3 = 2$, we consider three cases.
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
  - Since $x \in A \cap (B \cup C)$, we consider two cases.
  - In the case where $x \in A$ and $x \in B$:
    - It suffices to show that $x \in A \cap B$.
    - Since $x \in A$ and $x \in B$, $x \in A \cap B$ by the definition of intersection.
  - In the case where $x \in A$ and $x \in C$:
    - It suffices to show that $x \in A \cap C$.
    - Since $x \in A$ and $x \in C$, $x \in A \cap C$ by the definition of intersection.
- Next, we show that if $x \in A \cap B \cup A \cap C$ then $x \in A \cap (B \cup C)$.
  - Suppose that $x \in A \cap B \cup A \cap C$.
  - Since $x \in A \cap B \cup A \cap C$, we consider two cases.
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
  - Since $y \in f(A \cup B)$, we consider two cases.
  - In the case where $x \in A$ and $y = f(x)$ for some $x$:
    - We show that $f(x) \in f(A) \cup f(B)$.
      - Because $x \in A$, we have that $f(x) \in f(A)$ by the definition of image.
      - Since $f(x) \in f(A)$, $f(x) \in f(A) \cup f(B)$ by the definition of union.
  - In the case where $x \in B$ and $y = f(x)$ for some $x$:
    - We show that $f(x) \in f(A) \cup f(B)$.
      - Because $x \in B$, we have that $f(x) \in f(B)$ by the definition of image.
      - Since $f(x) \in f(B)$, $f(x) \in f(A) \cup f(B)$ by the definition of union.
- Next, we show that if $y \in f(A) \cup f(B)$ then $y \in f(A \cup B)$.
  - Suppose that $y \in f(A) \cup f(B)$.
  - Since $y \in f(A) \cup f(B)$, we consider two cases.
  - In the case where $x \in A$ and $f(x) = y$ for some $x$:
    - We show that $f(x) \in f(A \cup B)$.
      - Because $x \in A$, we have that $x \in A \cup B$ by the definition of union.
      - Since $x \in A \cup B$, $f(x) \in f(A \cup B)$ by the definition of image.
  - In the case where $x \in B$ and $f(x) = y$ for some $x$:
    - We show that $f(x) \in f(A \cup B)$.
      - Because $x \in B$, we have that $x \in A \cup B$ by the definition of union.
      - Since $x \in A \cup B$, $f(x) \in f(A \cup B)$ by the definition of image.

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
- Since $x \in A$, $x \in f^{-1}(f(A))$ by the definition of preimage.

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

Let $f$ be a function from $α$ to $\mathcal{P}(α)$. Then $f$ is not surjective.

*Proof.*

- Suppose, for contradiction, that $f$ is surjective.
- Since $f$ is surjective, we can choose $a$ such that $f(a) = \{x \mid x \notin f(x)\}$.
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
  - Since $a \in f(a)$ if and only if $a \notin f(a)$, we have a contradiction since $a \in f(a)$ if and only if $a \notin f(a)$, if and only if $a \in f(a) \land a \notin f(a) \lor a \notin f(a) \land \neg (a \notin f(a))$.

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
- Since $A \cap C \neq \emptyset$, we can choose $x \in A$ such that $x \in C$.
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

Let $a$ be a function from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ and $M$ be real numbers. Suppose that for every $ε > 0$, there exists $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Suppose that for every $ε > 0$, there exists $N$ such that for every $n \ge N$, $|a(n) - M| < ε$. Then $L = M$.

*Proof.*

- Suppose, for contradiction, that $L \neq M$.
- We show that $0 < \frac{|L - M|}{2}$.
  - Because $L \neq M$, we have that $0 < |L - M|$, as $|x| > 0$ for every $x \neq 0$.
  - Since $0 < |L - M|$, $0 < \frac{|L - M|}{2}$ by linear arithmetic.
    - Suppose that $\frac{|L - M|}{2} \le 0$.
    - Adding $0 < |L - M|$ and $2$ times $\frac{|L - M|}{2} \le 0$ gives a contradiction.
- By assumption, since $0 < \frac{|L - M|}{2}$, we can choose $N₁$ such that for every $n \ge N₁$, $|a(n) - L| < \frac{|L - M|}{2}$.
- By assumption, since $0 < \frac{|L - M|}{2}$, we can choose $N₂$ such that for every $n \ge N₂$, $|a(n) - M| < \frac{|L - M|}{2}$.
- We have that $|a(\max(N₁, N₂)) - L| < \frac{|L - M|}{2}$ by the choice of $N₁$.
- We have that $|a(\max(N₁, N₂)) - M| < \frac{|L - M|}{2}$ by the choice of $N₂$.
- We have that $|L - M| \le |a(\max(N₁, N₂)) - L| + |a(\max(N₁, N₂)) - M|$ by the triangle inequality, as $|a - b| = |b - a|$.
  - We have that $|L - M| \le |a(\max(N₁, N₂)) - L| + |a(\max(N₁, N₂)) - M|$ if and only if $|L - M| \le |L - a(\max(N₁, N₂))| + |a(\max(N₁, N₂)) - M|$ (as $|a - b| = |b - a|$).
- Since $|a(\max(N₁, N₂)) - L| < \frac{|L - M|}{2}$ and $|a(\max(N₁, N₂)) - M| < \frac{|L - M|}{2}$, we have a contradiction by linear arithmetic.
  - Adding $2$ times $|a(\max(N₁, N₂)) - L| < \frac{|L - M|}{2}$, $2$ times $|a(\max(N₁, N₂)) - M| < \frac{|L - M|}{2}$, and $2$ times $|L - M| \le |a(\max(N₁, N₂)) - L| + |a(\max(N₁, N₂)) - M|$ gives a contradiction.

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

Let $a$ and $b$ be functions from $\mathbb{N}$ to $\mathbb{R}$. Let $L$ and $M$ be real numbers. Suppose that for every $ε > 0$, there exists $N$ such that for every $n \ge N$, $|a(n) - L| < ε$. Suppose that for every $ε > 0$, there exists $N$ such that for every $n \ge N$, $|b(n) - M| < ε$. Then for every $ε > 0$, there exists $N$ such that for every $n \ge N$, $|a(n) + b(n) - (L + M)| < ε$.

*Proof.*

- Let $ε > 0$ be a real number.
- By assumption, since $ε > 0$, we can choose $N₁$ such that for every $n \ge N₁$, $|a(n) - L| < \frac{ε}{2}$.
- By assumption, since $ε > 0$, we can choose $N₂$ such that for every $n \ge N₂$, $|b(n) - M| < \frac{ε}{2}$.
- Take $N = \max(N₁, N₂)$.
- Let $n \ge \max(N₁, N₂)$ be a natural number.
- Because $n \ge \max(N₁, N₂)$, we have that $|a(n) - L| < \frac{ε}{2}$ by the choice of $N₁$.
- Because $n \ge \max(N₁, N₂)$, we have that $|b(n) - M| < \frac{ε}{2}$ by the choice of $N₂$.
- We have $|a(n) + b(n) - (L + M)|$ $=$ $|a(n) - L + (b(n) - M)|$ (by algebra) $\le$ $|a(n) - L| + |b(n) - M|$ (by the triangle inequality) $<$ $ε$ (by linear arithmetic, since $|a(n) - L| < \frac{ε}{2}$ and $|b(n) - M| < \frac{ε}{2}$).
  - We have $|a(n) + b(n) - (L + M)|$ $=$ $|a(n) + b(n) - L + M (-1) + 0|$ $=$ $|a(n) + b(n) - L + (-(M \cdot 1)) + 0|$ $=$ $|a(n) + b(n) - L + (-M) + 0|$ $=$ $|a(n) + b(n) - L - M + 0|$ $=$ $|a(n) + b(n) - L - M|$ $=$ $|a(n) + b(n) - L - M + 0|$ $=$ $|a(n) + b(n) - L + (-M) + 0|$ $=$ $|a(n) + b(n) - L + (-(M \cdot 1)) + 0|$.
  - The rest is long and is not shown.
  - Suppose that $ε \le |a(n) - L| + |b(n) - M|$.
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
- Since $0 \le (x - y)^{2}$, $2 x y \le x^{2} + y^{2}$ by linear arithmetic.
  - Suppose that $x^{2} + y^{2} < 2 x y$.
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
    - Suppose that $1 + x < 0$.
    - Adding $-1 \le x$ and $1 + x < 0$ gives a contradiction.
  - Because $1 + n x \le (1 + x)^{n}$ and $0 \le 1 + x$, we have that $(1 + n x) (1 + x) \le (1 + x)^{n} (1 + x)$, as an inequality can be multiplied by a number that is not negative.
  - By simplification, it suffices to show that $1 + (n + 1) x \le (1 + x)^{n + 1}$.
    - 
  - It suffices to show that $1 + (n + 1) x \le (1 + x)^{n} (1 + x)$.
  - Since $(1 + n x) (1 + x) \le (1 + x)^{n} (1 + x)$, $1 + (n + 1) x \le (1 + x)^{n} (1 + x)$ by nonlinear arithmetic.
    - Suppose that $(1 + x)^{n} (1 + x) < 1 + (n + 1) x$.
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
- We have that $0 \le 2$ by numerical computation.
- Since $0 \le 2$, $\sqrt{2}^{2} = 2$.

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
  - We have that $x < 0$.
  - Since $x < 0$, $|x| = -x$.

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

- We have $b$ $=$ $1 b$ $=$ $a^{-1} a b$ $=$ $a^{-1} (a b)$ $=$ $a^{-1}$ (since $a b = 1$).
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
- Since $g^{-1} = g$ for every $g \in G$, $a b = b a$, as $(a b)^{-1} = b^{-1} a^{-1}$.
  - We have that $a b = b a$ if and only if $(a b)^{-1} = b a$ (since $g^{-1} = g$ for every $g \in G$), if and only if $b^{-1} a^{-1} = b a$ (as $(a b)^{-1} = b^{-1} a^{-1}$), if and only if $b^{-1} a = b a$ (since $g^{-1} = g$ for every $g \in G$), if and only if $b a = b a$ (since $g^{-1} = g$ for every $g \in G$).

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
- Because $f(x) = f(y)$, we have that $x y^{-1} \in \ker f$, as homomorphisms preserve products and inverses.
  - We have that $x y^{-1} \in \ker f$ if and only if $f(x y^{-1}) = 1$, if and only if $f(x) f(y^{-1}) = 1$ (as homomorphisms preserve products), if and only if $f(x) (f(y))^{-1} = 1$ (as homomorphisms preserve inverses), if and only if $f(y) (f(y))^{-1} = 1$ (since $f(x) = f(y)$), which is true.
- Because $\ker f = \{1\}$ and $x y^{-1} \in \ker f$, we have that $x y^{-1} = 1$.
  - We have that $x y^{-1} \in \ker f$ if and only if $x y^{-1} \in \{1\}$ (since $\ker f = \{1\}$), if and only if $x y^{-1} = 1$.
- Since $x y^{-1} = 1$, $x = y$.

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

- By the definition of continuous, it suffices to show that for every set $s$ of elements of $Z$, if $s$ is open then $(g \circ f)^{-1}(s)$ is open.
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
- Because $P(x)$ is false, we have that there exists $y$ such that $P(y)$ is false.
- This contradicts the fact that there is no $y$ such that $P(y)$ is false.
