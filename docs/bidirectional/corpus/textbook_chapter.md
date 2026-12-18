# Chapter 1: Elementary Set Theory

## Section 1: Introduction and Notation

In elementary mathematics, a *set* is a collection of objects drawn from a fixed universe of discourse $\alpha$. Rather than treating sets as primitive lists of objects, we characterize each set $A$ over $\alpha$ by its membership predicate: for every element $x$ of type $\alpha$, there is a well-defined proposition $x \in A$ asserting that "$x$ belongs to $A$." Its negation, $x \notin A$, stands for $\neg (x \in A)$ and asserts that "$x$ does not belong to $A$."

Given any property (predicate) $P(x)$ of elements $x$ in $\alpha$, we may form the set of all elements satisfying $P$ using *set-builder notation*:
$$\{x \mid P(x)\}.$$
By definition, an element $y$ belongs to $\{x \mid P(x)\}$ if and only if $P(y)$ holds.

From membership alone, we build the fundamental relations and operations of set theory:

- **Inclusion (Subset):** We write $A \subseteq B$ ("$A$ is a subset of $B$") to mean that every element of $A$ is also an element of $B$:
  $$\forall x,\; x \in A \to x \in B.$$
- **Equality:** Two sets $A$ and $B$ are equal, written $A = B$, precisely when they contain the same elements. By the *Principle of Extensionality* (`Set.ext`), to prove $A = B$ it suffices to prove both $A \subseteq B$ and $B \subseteq A$.
- **Union:** The union $A \cup B$ is the set of all elements belonging to $A$, to $B$, or to both:
  $$x \in A \cup B \iff x \in A \lor x \in B.$$
- **Intersection:** The intersection $A \cap B$ is the set of all elements belonging to both $A$ and $B$:
  $$x \in A \cap B \iff x \in A \land x \in B.$$

Throughout this chapter, we assume a fixed ambient universe $\alpha$, and uppercase letters $A, B, C, D$ denote sets of elements of $\alpha$. Our proofs employ four standard patterns:

1. **Element-chasing** to establish an inclusion $A \subseteq B$: fix an arbitrary element $x$, assume $x \in A$, and deduce $x \in B$.
2. **Mutual inclusion (extensionality)** to establish an equality $A = B$: split the proof into the two inclusions $A \subseteq B$ and $B \subseteq A$.
3. **Case analysis** when an element belongs to a union $A \cup B$: handle the case $x \in A$ and the case $x \in B$ separately.
4. **Algebraic / lemma-based reasoning**: combine previously established theorems to prove new results without descending to individual elements.

In the reference formalizations below, we work in Lean 4 using only `import Distill` and `open Distill`.

---

## Section 2: Definitions and Basic Properties of Inclusion

Using set-builder notation and basic logic, we introduce four useful concepts that will recur throughout the chapter.

**Definition 2.1 (Empty Set).** The *empty set* $\emptyset$ over $\alpha$ is the set with no elements:
$$\emptyset := \{x \mid \mathrm{False}\}.$$

**Definition 2.2 (Universal Set).** The *universal set* $U$ over $\alpha$ is the set containing every element of $\alpha$:
$$U := \{x \mid \mathrm{True}\}.$$

**Definition 2.3 (Set Difference).** Given sets $A$ and $B$, the *set difference* $A \setminus B$ is the set of elements that belong to $A$ but not to $B$:
$$A \setminus B := \{x \mid x \in A \land x \notin B\}.$$

**Definition 2.4 (Disjoint Sets).** Two sets $A$ and $B$ are *disjoint* if they share no elements; that is, for every element $x$, it is impossible for both $x \in A$ and $x \in B$ to hold:
$$\mathrm{Disjoint}(A, B) :\iff \forall x,\; x \in A \to x \in B \to \mathrm{False}.$$

```lean
import Distill
open Distill

def emptySet : Set α := {x | False}
def univSet : Set α := {x | True}
def sdiff (A B : Set α) : Set α := {x | x ∈ A ∧ x ∉ B}
def Disjoint (A B : Set α) : Prop := ∀ x, x ∈ A → x ∈ B → False
```

We now establish four immediate consequences of these definitions.

### Proposition 2.1 (Empty Set Is a Subset of Every Set)
**Statement.** For every set $A$, $\emptyset \subseteq A$.

**Proof (Concise textbook style).**
Let $x$ be an arbitrary element and suppose $x \in \emptyset$. By definition of the empty set, this yields a contradiction ($\mathrm{False}$), from which $x \in A$ follows vacuously. $\square$

```lean
theorem empty_subset (A : Set α) : emptySet ⊆ A := by
  intro x hx
  exact False.elim hx
```

### Proposition 2.2 (Every Set Is a Subset of the Universe)
**Statement.** For every set $A$, $A \subseteq U$.

**Proof (Incremental step-by-step style).**
1. Let $x$ be an arbitrary element and assume $x \in A$.
2. We need to show that $x \in U$, which by definition means $\mathrm{True}$.
3. Since $\mathrm{True}$ holds unconditionally, we conclude $x \in U$. $\square$

```lean
theorem subset_univ (A : Set α) : A ⊆ univSet := by
  intro x _
  exact True.intro
```

### Proposition 2.3 (Set Difference Inclusion)
**Statement.** For any sets $A$ and $B$, $A \setminus B \subseteq A$.

**Proof (Whole-paragraph style).**
Take any element $x \in A \setminus B$. By definition of set difference, we have both $x \in A$ and $x \notin B$. In particular, $x \in A$, which shows that $A \setminus B \subseteq A$. $\square$

```lean
theorem sdiff_subset (A B : Set α) : sdiff A B ⊆ A := by
  intro x hx
  exact hx.left
```

### Proposition 2.4 (Symmetry of Disjointness)
**Statement.** For any sets $A$ and $B$, if $A$ and $B$ are disjoint, then $B$ and $A$ are disjoint.

**Proof (Incremental step-by-step style).**
1. Suppose $A$ and $B$ are disjoint.
2. To show that $B$ and $A$ are disjoint, let $x$ be an arbitrary element and assume $x \in B$ and $x \in A$.
3. Since $A$ and $B$ are disjoint and we have both $x \in A$ and $x \in B$, we obtain a contradiction.
4. Hence $B$ and $A$ are disjoint. $\square$

```lean
theorem disjoint_symm {A B : Set α} (h : Disjoint A B) : Disjoint B A := by
  intro x hxB hxA
  exact h x hxA hxB
```

---

## Section 3: Reflexivity and Transitivity of Inclusion

The inclusion relation $\subseteq$ behaves like a partial order on sets. We begin with its two most basic order properties: reflexivity and transitivity.

### Theorem 3.1 (Reflexivity of Inclusion)
**Statement.** For any set $A$, $A \subseteq A$.

**Proof (Incremental step-by-step style).**
1. Let $x$ be an arbitrary element.
2. Assume $x \in A$.
3. Then immediately $x \in A$.
4. Since $x$ was arbitrary, $A \subseteq A$. $\square$

```lean
theorem subset_rfl (A : Set α) : A ⊆ A := by
  intro x hx
  exact hx
```

### Theorem 3.2 (Transitivity of Inclusion)
**Statement.** For any sets $A, B, C$, if $A \subseteq B$ and $B \subseteq C$, then $A \subseteq C$.

**Proof (Whole-paragraph style).**
Suppose $A \subseteq B$ and $B \subseteq C$. To show $A \subseteq C$, let $x$ be any element with $x \in A$. Because $A \subseteq B$, it follows that $x \in B$. Applying $B \subseteq C$ to $x \in B$, we obtain $x \in C$. Thus every element of $A$ belongs to $C$, so $A \subseteq C$. $\square$

```lean
theorem subset_trans {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  intro x hxA
  have hxB : x ∈ B := hAB x hxA
  exact hBC x hxB
```

---

## Section 4: Equality by Mutual Inclusion

Inclusion is also *antisymmetric*: two sets that are subsets of one another must be equal. This is precisely the content of the Principle of Extensionality (`Set.ext`).

### Theorem 4.1 (Antisymmetry of Inclusion)
**Statement.** For any sets $A$ and $B$, if $A \subseteq B$ and $B \subseteq A$, then $A = B$.

**Proof (Concise textbook style).**
This follows directly from the Principle of Extensionality applied to the two given inclusions $A \subseteq B$ and $B \subseteq A$. $\square$

```lean
theorem subset_antisymm {A B : Set α} (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B := by
  exact Set.ext hAB hBA
```

### Proposition 4.2 (Characterization of Set Equality)
**Statement.** For any sets $A$ and $B$, $A = B$ if and only if $A \subseteq B$ and $B \subseteq A$.

**Proof (Branch/case style).**
We prove both directions of the equivalence.
- ($\Rightarrow$) Assume $A = B$. Substituting $B$ for $A$, it suffices to show $B \subseteq B$ and $B \subseteq B$, both of which hold by reflexivity of inclusion (Theorem 3.1).
- ($\Leftarrow$) Assume $A \subseteq B$ and $B \subseteq A$. By antisymmetry of inclusion (Theorem 4.1), we immediately conclude $A = B$. $\square$

```lean
theorem set_eq_iff_subset_and_subset (A B : Set α) :
    A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  · intro h
    rw [h]
    exact ⟨subset_rfl B, subset_rfl B⟩
  · intro h
    exact Set.ext h.left h.right
```

### Proposition 4.3 (Characterization of the Empty Set)
**Statement.** For any set $A$, $A = \emptyset$ if and only if $A \subseteq \emptyset$.

**Proof (Branch/case style).**
- ($\Rightarrow$) If $A = \emptyset$, then $A \subseteq \emptyset$ holds by reflexivity (Theorem 3.1) after rewriting $A$ as $\emptyset$.
- ($\Leftarrow$) Conversely, suppose $A \subseteq \emptyset$. We already know $\emptyset \subseteq A$ by Proposition 2.1. By mutual inclusion, $A = \emptyset$. $\square$

```lean
theorem eq_empty_iff_subset_empty (A : Set α) :
    A = emptySet ↔ A ⊆ emptySet := by
  constructor
  · intro h
    rw [h]
    exact subset_rfl emptySet
  · intro h
    exact Set.ext h (empty_subset A)
```

---

## Section 5: Properties of Intersections

The intersection $A \cap B$ is the largest set contained in both $A$ and $B$. We formalize this via the left/right inclusion laws and the universal property of intersection, and deduce idempotence and monotonicity.

### Theorem 5.1 (Left and Right Intersection Inclusions)
**Statement.** For any sets $A$ and $B$:
1. $A \cap B \subseteq A$.
2. $A \cap B \subseteq B$.

**Proof (Incremental step-by-step style).**
For (1):
1. Let $x$ be an arbitrary element and assume $x \in A \cap B$.
2. By definition of intersection, $x \in A$ and $x \in B$.
3. In particular, $x \in A$. Hence $A \cap B \subseteq A$.

For (2):
1. Let $x$ be an arbitrary element and assume $x \in A \cap B$.
2. By definition of intersection, $x \in A$ and $x \in B$.
3. Extracting the second conjunct gives $x \in B$. Hence $A \cap B \subseteq B$. $\square$

```lean
theorem inter_subset_left (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
  exact hx.left

theorem inter_subset_right (A B : Set α) : A ∩ B ⊆ B := by
  intro x hx
  exact hx.right
```

### Theorem 5.2 (Universal Property of Intersection)
**Statement.** For any sets $A, B, C$, if $C \subseteq A$ and $C \subseteq B$, then $C \subseteq A \cap B$.

**Proof (Whole-paragraph style).**
Suppose $C \subseteq A$ and $C \subseteq B$, and let $x \in C$. From $C \subseteq A$ we deduce $x \in A$, and from $C \subseteq B$ we deduce $x \in B$. Since $x$ belongs to both $A$ and $B$, we have $x \in A \cap B$. Therefore $C \subseteq A \cap B$. $\square$

```lean
theorem subset_inter {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  intro x hx
  have hA : x ∈ A := hCA x hx
  have hB : x ∈ B := hCB x hx
  exact ⟨hA, hB⟩
```

### Theorem 5.3 (Idempotence of Intersection)
**Statement.** For any set $A$, $A \cap A = A$.

**Proof (Concise textbook style, citing earlier lemmas).**
We show mutual inclusion. On the one hand, $A \cap A \subseteq A$ by Theorem 5.1 (left intersection inclusion). On the other hand, since $A \subseteq A$ by reflexivity (Theorem 3.1), the universal property of intersection (Theorem 5.2) gives $A \subseteq A \cap A$. By extensionality, $A \cap A = A$. $\square$

```lean
theorem inter_self (A : Set α) : A ∩ A = A := by
  ext
  · exact inter_subset_left A A
  · exact subset_inter (subset_rfl A) (subset_rfl A)
```

### Theorem 5.4 (Monotonicity of Intersection)
**Statement.** For any sets $A, B, C, D$, if $A \subseteq C$ and $B \subseteq D$, then $A \cap B \subseteq C \cap D$.

**Proof (Incremental step-by-step style).**
1. Assume $A \subseteq C$ and $B \subseteq D$.
2. Let $x$ be an arbitrary element with $x \in A \cap B$.
3. Then $x \in A$ and $x \in B$.
4. From $x \in A$ and $A \subseteq C$, we get $x \in C$.
5. From $x \in B$ and $B \subseteq D$, we get $x \in D$.
6. Combining these, $x \in C \cap D$, so $A \cap B \subseteq C \cap D$. $\square$

```lean
theorem inter_subset_inter {A B C D : Set α}
    (hAC : A ⊆ C) (hBD : B ⊆ D) : A ∩ B ⊆ C ∩ D := by
  intro x hx
  have hxC : x ∈ C := hAC x hx.left
  have hxD : x ∈ D := hBD x hx.right
  exact ⟨hxC, hxD⟩
```

---

## Section 6: Properties of Unions

Dually to intersection, the union $A \cup B$ is the smallest set containing both $A$ and $B$. Because membership in a union is a disjunction, proofs involving $A \cup B$ on the left of an inclusion naturally proceed by case analysis.

### Theorem 6.1 (Left and Right Union Inclusions)
**Statement.** For any sets $A$ and $B$:
1. $A \subseteq A \cup B$.
2. $B \subseteq A \cup B$.

**Proof (Concise textbook style).**
For (1), let $x \in A$; then $x \in A \lor x \in B$, so $x \in A \cup B$. For (2), let $x \in B$; then $x \in A \lor x \in B$, so $x \in A \cup B$. $\square$

```lean
theorem subset_union_left (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  exact Or.inl hx

theorem subset_union_right (A B : Set α) : B ⊆ A ∪ B := by
  intro x hx
  exact Or.inr hx
```

### Theorem 6.2 (Universal Property of Union)
**Statement.** For any sets $A, B, C$, if $A \subseteq C$ and $B \subseteq C$, then $A \cup B \subseteq C$.

**Proof (Branch/case style).**
Assume $A \subseteq C$ and $B \subseteq C$. Let $x \in A \cup B$. By definition of union, either $x \in A$ or $x \in B$.
- **Case 1:** $x \in A$. Since $A \subseteq C$, it follows that $x \in C$.
- **Case 2:** $x \in B$. Since $B \subseteq C$, it follows that $x \in C$.

In both cases we obtain $x \in C$, so $A \cup B \subseteq C$. $\square$

```lean
theorem union_subset {A B C : Set α} (hAC : A ⊆ C) (hBC : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  cases hx with
  | inl hxA => exact hAC x hxA
  | inr hxB => exact hBC x hxB
```

### Theorem 6.3 (Idempotence of Union)
**Statement.** For any set $A$, $A \cup A = A$.

**Proof (Concise textbook style, citing earlier lemmas).**
By extensionality, it suffices to show $A \cup A \subseteq A$ and $A \subseteq A \cup A$. Since $A \subseteq A$ (Theorem 3.1), the universal property of union (Theorem 6.2) gives $A \cup A \subseteq A$. The reverse inclusion $A \subseteq A \cup A$ is immediate from Theorem 6.1. $\square$

```lean
theorem union_self (A : Set α) : A ∪ A = A := by
  ext
  · exact union_subset (subset_rfl A) (subset_rfl A)
  · exact subset_union_left A A
```

### Theorem 6.4 (Monotonicity of Union)
**Statement.** For any sets $A, B, C, D$, if $A \subseteq C$ and $B \subseteq D$, then $A \cup B \subseteq C \cup D$.

**Proof (Branch/case style).**
Assume $A \subseteq C$ and $B \subseteq D$, and take an arbitrary element $x \in A \cup B$.
- If $x \in A$, then $x \in C$ because $A \subseteq C$, hence $x \in C \cup D$.
- If $x \in B$, then $x \in D$ because $B \subseteq D$, hence $x \in C \cup D$.

Thus $A \cup B \subseteq C \cup D$. $\square$

```lean
theorem union_subset_union {A B C D : Set α}
    (hAC : A ⊆ C) (hBD : B ⊆ D) : A ∪ B ⊆ C ∪ D := by
  intro x hx
  cases hx with
  | inl hxA => exact Or.inl (hAC x hxA)
  | inr hxB => exact Or.inr (hBD x hxB)
```

---

## Section 7: Commutativity and Associativity

Both intersection and union are commutative and associative. We illustrate a mix of lemma-based proofs and direct element-chasing proofs.

### Theorem 7.1 (Commutativity of Intersection)
**Statement.** For any sets $A$ and $B$, $A \cap B = B \cap A$.

**Proof (Concise lemma-based style).**
First observe that for any sets $X$ and $Y$, we have $X \cap Y \subseteq Y$ and $X \cap Y \subseteq X$ by Theorem 5.1, so $X \cap Y \subseteq Y \cap X$ by Theorem 5.2. Applying this observation once to $(A, B)$ gives $A \cap B \subseteq B \cap A$, and applying it to $(B, A)$ gives $B \cap A \subseteq A \cap B$. By extensionality, $A \cap B = B \cap A$. $\square$

```lean
theorem inter_comm (A B : Set α) : A ∩ B = B ∩ A := by
  ext
  · exact subset_inter (inter_subset_right A B) (inter_subset_left A B)
  · exact subset_inter (inter_subset_right B A) (inter_subset_left B A)
```

### Theorem 7.2 (Commutativity of Union)
**Statement.** For any sets $A$ and $B$, $A \cup B = B \cup A$.

**Proof (Whole-paragraph style).**
By extensionality, it suffices to show $A \cup B \subseteq B \cup A$ and $B \cup A \subseteq A \cup B$. For the first inclusion, we have $A \subseteq B \cup A$ (right union inclusion) and $B \subseteq B \cup A$ (left union inclusion), so the universal property of union yields $A \cup B \subseteq B \cup A$. Symmetrically, $B \subseteq A \cup B$ and $A \subseteq A \cup B$ yield $B \cup A \subseteq A \cup B$. Therefore $A \cup B = B \cup A$. $\square$

```lean
theorem union_comm (A B : Set α) : A ∪ B = B ∪ A := by
  ext
  · exact union_subset (subset_union_right B A) (subset_union_left B A)
  · exact union_subset (subset_union_right A B) (subset_union_left A B)
```

### Theorem 7.3 (Associativity of Intersection)
**Statement.** For any sets $A, B, C$, $(A \cap B) \cap C = A \cap (B \cap C)$.

**Proof (Incremental step-by-step style).**
We prove equality by mutual inclusion.
- To show $(A \cap B) \cap C \subseteq A \cap (B \cap C)$:
  1. Let $x \in (A \cap B) \cap C$.
  2. Then $x \in A \cap B$ and $x \in C$.
  3. From $x \in A \cap B$, we have $x \in A$ and $x \in B$.
  4. Combining $x \in B$ and $x \in C$ gives $x \in B \cap C$.
  5. Combining $x \in A$ and $x \in B \cap C$ gives $x \in A \cap (B \cap C)$.
- To show $A \cap (B \cap C) \subseteq (A \cap B) \cap C$:
  1. Let $x \in A \cap (B \cap C)$.
  2. Then $x \in A$ and $x \in B \cap C$, so $x \in B$ and $x \in C$.
  3. Combining $x \in A$ and $x \in B$ gives $x \in A \cap B$.
  4. Together with $x \in C$, this yields $x \in (A \cap B) \cap C$. $\square$

```lean
theorem inter_assoc (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := by
  ext
  · intro x hx
    exact ⟨hx.left.left, ⟨hx.left.right, hx.right⟩⟩
  · intro x hx
    exact ⟨⟨hx.left, hx.right.left⟩, hx.right.right⟩
```

### Theorem 7.4 (Associativity of Union)
**Statement.** For any sets $A, B, C$, $(A \cup B) \cup C = A \cup (B \cup C)$.

**Proof (Branch/case style).**
We establish both inclusions.
- ($\subseteq$) Let $x \in (A \cup B) \cup C$. Then either $x \in A \cup B$ or $x \in C$.
  - If $x \in A \cup B$, then either $x \in A$ (so $x \in A \cup (B \cup C)$) or $x \in B$ (so $x \in B \cup C$, hence $x \in A \cup (B \cup C)$).
  - If $x \in C$, then $x \in B \cup C$, hence $x \in A \cup (B \cup C)$.
- ($\supseteq$) Let $x \in A \cup (B \cup C)$. Then either $x \in A$ or $x \in B \cup C$.
  - If $x \in A$, then $x \in A \cup B$, hence $x \in (A \cup B) \cup C$.
  - If $x \in B \cup C$, then either $x \in B$ (so $x \in A \cup B$, hence $x \in (A \cup B) \cup C$) or $x \in C$ (so $x \in (A \cup B) \cup C$). $\square$

```lean
theorem union_assoc (A B C : Set α) : (A ∪ B) ∪ C = A ∪ (B ∪ C) := by
  ext
  · intro x hx
    cases hx with
    | inl hxAB =>
      cases hxAB with
      | inl hxA => exact Or.inl hxA
      | inr hxB => exact Or.inr (Or.inl hxB)
    | inr hxC => exact Or.inr (Or.inr hxC)
  · intro x hx
    cases hx with
    | inl hxA => exact Or.inl (Or.inl hxA)
    | inr hxBC =>
      cases hxBC with
      | inl hxB => exact Or.inl (Or.inr hxB)
      | inr hxC => exact Or.inr hxC
```

---

## Section 8: Absorption Laws

The absorption laws express how union and intersection interact when applied successively with a shared set $A$.

### Theorem 8.1 (Intersection Absorption)
**Statement.** For any sets $A$ and $B$, $A \cap (A \cup B) = A$.

**Proof (Concise lemma-based style).**
By extensionality, we prove two inclusions. First, $A \cap (A \cup B) \subseteq A$ holds immediately by left intersection inclusion (Theorem 5.1). Second, we have $A \subseteq A$ (Theorem 3.1) and $A \subseteq A \cup B$ (Theorem 6.1), so by the universal property of intersection (Theorem 5.2), $A \subseteq A \cap (A \cup B)$. Hence $A \cap (A \cup B) = A$. $\square$

```lean
theorem inter_union_self (A B : Set α) : A ∩ (A ∪ B) = A := by
  ext
  · exact inter_subset_left A (A ∪ B)
  · exact subset_inter (subset_rfl A) (subset_union_left A B)
```

### Theorem 8.2 (Union Absorption)
**Statement.** For any sets $A$ and $B$, $A \cup (A \cap B) = A$.

**Proof (Whole-paragraph style).**
We show mutual inclusion. To see that $A \cup (A \cap B) \subseteq A$, note that $A \subseteq A$ by reflexivity and $A \cap B \subseteq A$ by left intersection inclusion, so the universal property of union yields $A \cup (A \cap B) \subseteq A$. Conversely, $A \subseteq A \cup (A \cap B)$ holds by left union inclusion. Therefore $A \cup (A \cap B) = A$. $\square$

```lean
theorem union_inter_self (A B : Set α) : A ∪ (A ∩ B) = A := by
  ext
  · exact union_subset (subset_rfl A) (inter_subset_left A B)
  · exact subset_union_left A (A ∩ B)
```

---

## Section 9: Distributive Laws

Intersection distributes over union, and remarkably—unlike multiplication and addition of numbers—union also distributes over intersection.

### Theorem 9.1 (Intersection Distributes over Union)
**Statement.** For any sets $A, B, C$,
$$A \cap (B \cup C) = (A \cap B) \cup (A \cap C).$$

**Proof (Branch/case style).**
We prove both inclusions by element-chasing.
- ($\subseteq$) Let $x \in A \cap (B \cup C)$. Then $x \in A$ and $x \in B \cup C$. We split into two cases according to $x \in B \cup C$:
  - **Case 1:** $x \in B$. Together with $x \in A$, this gives $x \in A \cap B$, and hence $x \in (A \cap B) \cup (A \cap C)$.
  - **Case 2:** $x \in C$. Together with $x \in A$, this gives $x \in A \cap C$, and hence $x \in (A \cap B) \cup (A \cap C)$.
- ($\supseteq$) Let $x \in (A \cap B) \cup (A \cap C)$. Again we consider two cases:
  - **Case 1:** $x \in A \cap B$. Then $x \in A$ and $x \in B$. Since $x \in B$, we have $x \in B \cup C$, and combining with $x \in A$ gives $x \in A \cap (B \cup C)$.
  - **Case 2:** $x \in A \cap C$. Then $x \in A$ and $x \in C$. Since $x \in C$, we have $x \in B \cup C$, and combining with $x \in A$ gives $x \in A \cap (B \cup C)$.

By extensionality, $A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$. $\square$

```lean
theorem inter_union_distrib_left (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  ext
  · intro x hx
    cases hx.right with
    | inl hxB => exact Or.inl ⟨hx.left, hxB⟩
    | inr hxC => exact Or.inr ⟨hx.left, hxC⟩
  · intro x hx
    cases hx with
    | inl hxAB => exact ⟨hxAB.left, Or.inl hxAB.right⟩
    | inr hxAC => exact ⟨hxAC.left, Or.inr hxAC.right⟩
```

### Theorem 9.2 (Union Distributes over Intersection)
**Statement.** For any sets $A, B, C$,
$$A \cup (B \cap C) = (A \cup B) \cap (A \cup C).$$

**Proof (Branch/case style).**
We establish mutual inclusion.
- ($\subseteq$) Let $x \in A \cup (B \cap C)$.
  - If $x \in A$, then $x \in A \cup B$ and $x \in A \cup C$, so $x \in (A \cup B) \cap (A \cup C)$.
  - If $x \in B \cap C$, then $x \in B$ (giving $x \in A \cup B$) and $x \in C$ (giving $x \in A \cup C$), so again $x \in (A \cup B) \cap (A \cup C)$.
- ($\supseteq$) Let $x \in (A \cup B) \cap (A \cup C)$. Then $x \in A \cup B$ and $x \in A \cup C$.
  - If $x \in A$, then immediately $x \in A \cup (B \cap C)$.
  - Otherwise, from $x \in A \cup B$ we have $x \in B$. Now consider $x \in A \cup C$:
    - If $x \in A$, then $x \in A \cup (B \cap C)$.
    - If $x \in C$, then we have both $x \in B$ and $x \in C$, so $x \in B \cap C$, and hence $x \in A \cup (B \cap C)$.

By extensionality, $A \cup (B \cap C) = (A \cup B) \cap (A \cup C)$. $\square$

```lean
theorem union_inter_distrib_left (A B C : Set α) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  ext
  · intro x hx
    cases hx with
    | inl hxA => exact ⟨Or.inl hxA, Or.inl hxA⟩
    | inr hxBC => exact ⟨Or.inr hxBC.left, Or.inr hxBC.right⟩
  · intro x hx
    cases hx.left with
    | inl hxA => exact Or.inl hxA
    | inr hxB =>
      cases hx.right with
      | inl hxA => exact Or.inl hxA
      | inr hxC => exact Or.inr ⟨hxB, hxC⟩
```

---

## Section 10: Characterizations of Inclusion and Applications

We now combine the tools developed in Sections 2–9 to prove algebraic characterizations of set inclusion and results connecting disjointness, set difference, and the empty set.

### Theorem 10.1 (Intersection Characterization of Inclusion)
**Statement.** For any sets $A$ and $B$,
$$A \subseteq B \iff A \cap B = A.$$

**Proof (Branch/case style, citing earlier lemmas).**
- ($\Rightarrow$) Suppose $A \subseteq B$. To prove $A \cap B = A$, we show mutual inclusion. By Theorem 5.1, $A \cap B \subseteq A$. Conversely, since $A \subseteq A$ (Theorem 3.1) and $A \subseteq B$ (by hypothesis), Theorem 5.2 yields $A \subseteq A \cap B$. Thus $A \cap B = A$.
- ($\Leftarrow$) Suppose $A \cap B = A$. We know $A \cap B \subseteq B$ by Theorem 5.1 (right intersection inclusion). Substituting $A$ for $A \cap B$ gives $A \subseteq B$. $\square$

```lean
theorem subset_iff_inter_eq_left (A B : Set α) :
    A ⊆ B ↔ A ∩ B = A := by
  constructor
  · intro hAB
    ext
    · exact inter_subset_left A B
    · exact subset_inter (subset_rfl A) hAB
  · intro h
    rw [← h]
    exact inter_subset_right A B
```

### Theorem 10.2 (Union Characterization of Inclusion)
**Statement.** For any sets $A$ and $B$,
$$A \subseteq B \iff A \cup B = B.$$

**Proof (Branch/case style, citing earlier lemmas).**
- ($\Rightarrow$) Assume $A \subseteq B$. Since also $B \subseteq B$ (Theorem 3.1), the universal property of union (Theorem 6.2) gives $A \cup B \subseteq B$. Meanwhile, $B \subseteq A \cup B$ by Theorem 6.1. By extensionality, $A \cup B = B$.
- ($\Leftarrow$) Assume $A \cup B = B$. By Theorem 6.1, $A \subseteq A \cup B$. Rewriting $A \cup B$ as $B$ yields $A \subseteq B$. $\square$

```lean
theorem subset_iff_union_eq_right (A B : Set α) :
    A ⊆ B ↔ A ∪ B = B := by
  constructor
  · intro hAB
    ext
    · exact union_subset hAB (subset_rfl B)
    · exact subset_union_right A B
  · intro h
    rw [← h]
    exact subset_union_left A B
```

### Theorem 10.3 (Disjointness Characterized by Empty Intersection)
**Statement.** For any sets $A$ and $B$, $A$ and $B$ are disjoint if and only if $A \cap B = \emptyset$.

**Proof (Whole-paragraph style).**
Suppose first that $A$ and $B$ are disjoint. By Proposition 4.3, to show $A \cap B = \emptyset$ it suffices to show $A \cap B \subseteq \emptyset$. Take any $x \in A \cap B$; then $x \in A$ and $x \in B$, which contradicts the disjointness of $A$ and $B$, hence $x \in \emptyset$. Conversely, suppose $A \cap B = \emptyset$, and let $x$ satisfy $x \in A$ and $x \in B$. Then $x \in A \cap B$, so by our hypothesis $x \in \emptyset$, yielding $\mathrm{False}$. Therefore $A$ and $B$ are disjoint. $\square$

```lean
theorem disjoint_iff_inter_eq_empty (A B : Set α) :
    Disjoint A B ↔ A ∩ B = emptySet := by
  constructor
  · intro h
    apply (eq_empty_iff_subset_empty (A ∩ B)).mpr
    intro x hx
    exact h x hx.left hx.right
  · intro h x hxA hxB
    have hx : x ∈ A ∩ B := ⟨hxA, hxB⟩
    rw [h] at hx
    exact hx
```

### Theorem 10.4 (Set Difference and Disjointness)
**Statement.** For any sets $A$ and $B$:
1. $A \setminus B$ and $B$ are disjoint.
2. If $A \subseteq B$, then $A \setminus B = \emptyset$.

**Proof (Incremental step-by-step style).**
For (1):
1. Let $x$ be an arbitrary element and suppose $x \in A \setminus B$ and $x \in B$.
2. By definition of set difference, $x \in A \setminus B$ implies $x \notin B$.
3. Combining $x \notin B$ with $x \in B$ yields a contradiction.
4. Hence $A \setminus B$ and $B$ are disjoint.

For (2):
1. Assume $A \subseteq B$.
2. By Proposition 4.3, it suffices to show $A \setminus B \subseteq \emptyset$.
3. Let $x \in A \setminus B$. Then $x \in A$ and $x \notin B$.
4. Since $A \subseteq B$ and $x \in A$, we obtain $x \in B$.
5. This contradicts $x \notin B$, giving $\mathrm{False}$, i.e., $x \in \emptyset$.
6. Therefore $A \setminus B = \emptyset$. $\square$

```lean
theorem disjoint_sdiff_self (A B : Set α) : Disjoint (sdiff A B) B := by
  intro x hxDiff hxB
  exact hxDiff.right hxB

theorem sdiff_eq_empty_of_subset {A B : Set α} (hAB : A ⊆ B) :
    sdiff A B = emptySet := by
  apply (eq_empty_iff_subset_empty (sdiff A B)).mpr
  intro x hx
  have hxB : x ∈ B := hAB x hx.left
  exact hx.right hxB
```

### Theorem 10.5 (Hereditary Property of Disjointness)
**Statement.** For any sets $A, B, A', B'$, if $A$ and $B$ are disjoint, $A' \subseteq A$, and $B' \subseteq B$, then $A'$ and $B'$ are disjoint.

**Proof (Concise lemma-based style).**
By Theorem 10.3, disjointness of $A$ and $B$ means $A \cap B = \emptyset$, and it suffices to prove $A' \cap B' = \emptyset$, which by Proposition 4.3 reduces to $A' \cap B' \subseteq \emptyset$. By monotonicity of intersection (Theorem 5.4), $A' \subseteq A$ and $B' \subseteq B$ imply $A' \cap B' \subseteq A \cap B$. Since $A \cap B = \emptyset$, transitivity (or rewriting) gives $A' \cap B' \subseteq \emptyset$, completing the proof. $\square$

```lean
theorem disjoint_of_subset {A B A' B' : Set α}
    (hDisj : Disjoint A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : Disjoint A' B' := by
  have hEmpty : A ∩ B = emptySet := (disjoint_iff_inter_eq_empty A B).mp hDisj
  have hSub : A' ∩ B' ⊆ A ∩ B := inter_subset_inter hA hB
  rw [hEmpty] at hSub
  have hEq : A' ∩ B' = emptySet := (eq_empty_iff_subset_empty (A' ∩ B')).mpr hSub
  exact (disjoint_iff_inter_eq_empty A' B').mpr hEq
```
