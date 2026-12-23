# Requests to the core

The Mathlib side now also owns Lean → English (`lean/Distill/Informalize/`, the methods). What it does itself is marked **(ours)**; the rest is for the owner of English → Lean and `src/`. Most valuable first. Please answer under a request, or delete it when it is done. Counts come from [coverage.md](coverage.md).

To try an example, put `import DistillMathlib` and `open Distill.English DistillMathlib` above it and run `lake env lean file.lean` in `lean/mathlib/`. `explain in` prints the English of a declaration, and checks that Distill reads it back as the same statement with a complete proof. `explain (partial) in` allows steps in Lean, and `explain (one_way) in` allows English that is not read back.

## Wrong or misleading

These say something untrue, so they matter more than coverage.

## Blocking most proofs

### 7. `obtain` and `rintro` with a pattern

`obtain ⟨x, hx⟩ := h` outside a case split, and `rintro ⟨x, hx, rfl⟩`. Also in DESIGN.md (`obtain`). In Mathlib the pattern `rfl` is common, and it must be said: "Let y ∈ f '' A, so that y = f x for some x ∈ A."

## The English side

### 8. "Let x and y." in a proof does not work

```lean
example : ∀ x y : ℕ, x = y → y = x := by
  Let x and y.   -- error: Distill could not verify this step
```

"Let x." twice works. It is also what Distill should write: it now writes one sentence for each variable.

### 10. Titles drop the apostrophe

"distill theorem foo'" is read back as `foo`. Mathlib has thousands of primed names, and usually the unprimed one exists too. `titleToDeclName` could keep a title that is one word and a Lean name as it is. (A title with a namespace, such as "distill theorem Set.union_comm", is now written with dots and is read back exactly.)

### 11. Types and instances

The reader now sees "Let α be a lattice." and "Let α be a type.", but the source still says "Let inst be a lattice." and "Let α : Type.", because that is what can be read. When "Let α be a lattice" and "Let α and β be types" can be read, make the source the same as the text in `renderStatement`.

## What the parser must learn to read

- **A theorem's statement among the facts.** "Since x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B and x ∈ A, x ∈ A ∪ B." The
  first fact is not in scope: it is what a theorem says about these objects. Find it by unification among
  the library's theorems, or by a small search. `CitationWarning` should not fire for it.
- **A goal `P ∧ Q` after "It suffices to show that".** It is split at once, so "Since x ∈ A and x ∈ B,
  x ∈ A ∧ x ∈ B." does not finish it ("2 goals remain"). Distill writes this for
  `show x ∈ A ∧ x ∈ B; exact ⟨h, k⟩`. Accept a claim of the whole goal, or split only when a part is shown.
- **Facts before "it suffices".** "By simplification, since x < y, it suffices to show that p." is what Distill
  writes for `simp [h]` that leaves a goal. `Move.reduce` has a new last part, `facts`. A `rw` that leaves a goal
  is written the same way: "Since a = b, it suffices to show that p b."
- **Calculations.** `rw` and `calc` are now written as `Move.calculate`: "We have a * c = b * c (since a = b) = c * b
  (by Nat.mul_comm)." After each part comes nothing, "(since facts)", "(by reason)", "(by reason, since facts)" or
  "(by assumption)". The relations can differ (`=`, `≤`, `<`, `↔`). Lean can check it as a `calc`, one step for each
  part. When it can be read, add it to the samples in `Tests/MovesRoundTrip.lean`.
- **Lean's `calc` while `Distill.English` is open.** "parse error near 'calc a *'".

Only for readers, never in the English source: `Move.addUp` ("Adding 2 times x < y and y < 3 gives a contradiction.")
and `Move.shortened`. They describe what a tactic did.
- **By a theorem and by facts.** "By Nat.lt_of_lt_of_le and foo, since a < b and b ≤ c, a < c." A theorem can
  now always be cited by its Lean name, and there can be more than three.

`src/routes/app/lean/+page.svelte:798` still tells readers about "a lemma from the Lean library". Distill no
longer writes that: a theorem without an English name is cited by its Lean name, with its statement on hover.

**A name with several meanings.** "by triangle inequality" fails with "can mean norm_add_le or abs_add_le or
dist_triangle", though only one of them proves the claim. Try each.
