# Requests to the core

From the Mathlib side (`lean/mathlib/`) to whoever works on `lean/Distill/` and `src/`. Most valuable first. Please answer under a request, or delete it when it is done. Counts come from [coverage.md](coverage.md).

To try an example, put `import DistillMathlib` and `open Distill.English DistillMathlib` above it and run `lake env lean file.lean` in `lean/mathlib/`. `explain in` prints the English of a declaration, and checks that Distill reads it back as the same statement with a complete proof. `explain (partial) in` allows steps in Lean, and `explain (one_way) in` allows English that is not read back.

## Wrong or misleading

These say something untrue, so they matter more than coverage.

### 1. A generated theorem gets the proof of the theorem it was made from

`@[to_additive]` and `@[to_dual]` make a second theorem in the same command. `extractTree` gives both the tactic steps of the first, because it only compares lines. The reader sees one statement with the proof of another, and the last step can disappear without a trace:

```lean
@[to_additive my_add]
theorem my_mul {G : Type*} [Group G] (a b : G) (h : a = b) : a * b = b * a := by
  have k : b = a := h.symm
  exact h ▸ rfl
-- my_add: "Then a + b = b + a. proof: Because a = b, we have that b = a by Eq.symm."
```

In `Mathlib/Order/Lattice.lean`, `AntitoneOn.map_inf` is about `min` and its step about `max`.

Fix: give a declaration only the steps whose `ContextInfo.parentDecl?` is that declaration. For one without steps, say what it was generated from, and keep it out of the proof. This is also right for `mutual`.

### 2. A cited statement uses the lemma's own variables

A theorem without a name is cited by its statement, in the lemma's variables. When those are also names in the proof, the sentence is about the wrong objects:

```lean
theorem or_fact {a b : Prop} : a ∨ b ↔ ¬a → b := by tauto
theorem clash (a b : Prop) (h : ¬b → a) : b ∨ a := or_fact.2 h
-- "We have that b ∨ a ↔ ¬b → a since a ∨ b ↔ ¬a → b."
```

Fix: cite the statement as it was used, with the arguments from the proof term filled in. If that is what the step claims, as here, leave the reason out: it only repeats the claim. Arguments that are not determined should be bound ("for all x").

### 3. Reasons that say nothing

"x ∈ Set.univ since True" (from `trivial`), "… since a ↔ a" (from `Iff.rfl`, in over 600 of the first 40,000 proofs) and "… since a = a". They are also not read back. Fix: `trivial`, `rfl`, `Iff.rfl` and `Eq.refl` give no reason of their own. The claim holds by the definitions that were unfolded, if any; see 5.

## Blocking most proofs

### 4. Most citations are "a lemma from the Lean library"

About 40% of the proofs written in Mathlib are fully explained, but only 9% without this phrase. Names help (`DistillMathlib/Names/`), but most of Mathlib's 200,000 theorems will never have one. Suggested order: the English name; else the statement as used (request 2) if it is short; else the Lean name in code font, which can at least be looked up. The phrase itself could go.

### 5. `rfl` as a proof

Nearly every tenth proof in `Data/Set` and `Logic` is just `rfl`, which is shown as Lean. The same goes for the tactic `rfl`. `Iff.rfl` is explained already.

```lean
theorem two : 1 + 1 = 2 := rfl
```

Fix: a claim, with the definitions that differ between the two sides as the reason ("by the definition of intersection"), or "by definition" if none has a name.

### 6. `rw`

With `simp`, the largest group of unexplained steps, and often the only one in its proof. Lean records the goal after every rule, and the motive in the proof term says what was replaced. DESIGN.md has a `rewrite` move already; these are the cases to cover:

```lean
theorem r1 (a b c : ℕ) (h : a = b) : a * c = c * b := by rw [h, Nat.mul_comm]          -- closes the goal
theorem r2 (a b : ℕ) (h : a = b) (k : a = 1) : b = 1 := by rw [h] at k; exact k        -- in a fact
theorem r3 (A B : Set α) (x : α) (h : x ∈ A) : x ∈ A ∪ B := by rw [Set.mem_union]; exact .inl h  -- ↔
```

For an equality the natural English is a chain, "a * c = b * c = c * b". For a proposition it is `reduce`: "It suffices to show that x ∈ A or x ∈ B."

### 7. `obtain` and `rintro` with a pattern

`obtain ⟨x, hx⟩ := h` outside a case split, and `rintro ⟨x, hx, rfl⟩`. Also in DESIGN.md (`obtain`). In Mathlib the pattern `rfl` is common, and it must be said: "Let y ∈ f '' A, so that y = f x for some x ∈ A."

## The English side

### 8. "Let x and y." in a proof does not work

```lean
example : ∀ x y : ℕ, x = y → y = x := by
  Let x and y.   -- error: Distill could not verify this step
```

"Let x." twice works. It is also what Distill should write: it now writes one sentence for each variable.

### 9. Reasons that Distill writes but does not read

"Therefore, a * b = b * a since ∀ (n m : ℕ), n * m = m * n." does not parse, because "since" with a statement is only read before a claim. Every such citation breaks the round trip.

### 10. Titles drop the apostrophe

`theorem foo'` becomes "distill theorem foo'", which is read back as `foo`. Mathlib has thousands of primed names, and usually the unprimed one exists too. The namespace is also lost: `Set.union_comm` and `Finset.union_comm` are both "union comm".

### 11. Types and instances

"Let inst : Lattice α" is in more than half of all statements, and `s : Set α` is only sometimes "a set". With the nouns of DESIGN.md these become "Let α be a lattice". Until then, `inst` could be left out of the text, and "Let α and β be types" could be read.

## 12. Type-class arguments are proved as if they were steps

`h.add k` for limits of real sequences starts with "We show that ContinuousAdd ℝ. We show that
IsSemitopologicalSemiring ℝ…", and `DifferentiableAt.continuousAt` has 16 such lines. Lean finds these
arguments itself and no book mentions them. Suggested fix: an argument whose binder is `[…]` is neither a
step nor a fact that a reason lists.

## 13. "by the definition of absolute value" for a step that has nothing to do with it

In the same proofs: "IsSemitopologicalRing ℝ by the definition of absolute value", and for `mul_mem hx hy`,
"x * y ∈ f.ker by the definition of kernel". The reason names a definition that occurs in the step, not one
that the step unfolds.

## 14. Internal details shown to readers

`autoParam s.Finite Set.ncard_union_eq._auto_1` for a hypothesis with a default proof, `✝` after names out
of reach, and `?m` for unknowns.
