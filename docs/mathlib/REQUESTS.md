# Requests to the core

The Mathlib side now also owns Lean → English (`lean/Distill/Informalize/`, the methods). What it does itself is marked **(ours)**; the rest is for the owner of English → Lean and `src/`. Most valuable first. Please answer under a request, or delete it when it is done. Counts come from [coverage.md](coverage.md).

To try an example, put `import DistillMathlib` and `open Distill.English DistillMathlib` above it and run `lake env lean file.lean` in `lean/mathlib/`. `explain in` prints the English of a declaration, and checks that Distill reads it back as the same statement with a complete proof. `explain (partial) in` allows steps in Lean, and `explain (one_way) in` allows English that is not read back.

## For the owner of the repository

The access token on this machine may not change workflows, so CI does not have the checks for Mathlib yet. [ci.patch](ci.patch) adds a job that builds `lean/mathlib` with Mathlib's cache, runs its tests and proofreads its gallery: `git apply docs/mathlib/ci.patch`, then delete the file. `lake exe survey --check`, which CI runs already, now also fails if the core gallery has a mistake.

## Wrong or misleading

These say something untrue, so they matter more than coverage.

## The English side

### 9. A structure is forgotten by the lines after it (new, breaks a test)

"Let G and H be groups. Let f be a homomorphism from G to H. Let x be an element of G." fails with "failed to synthesize MulOne G". `objectBinder` in `English/Statement.lean` puts only `(G : Type _)` into `earlier`, without `[Group G]`. It could return both binders, as `lowerStatementLinesOpt` does further down with `says c #[x]`. `ker_mul` in `DistillMathlibTests/Areas.lean` is `(one_way)` until then, and that mark fails when it is no longer needed.

### 10. Titles drop the apostrophe

"distill theorem foo'" is read back as `foo`. Mathlib has thousands of primed names, and usually the unprimed one exists too. `titleToDeclName` could keep a title that is one word and a Lean name as it is.

### 11. Elements of a group

The reader sees "for every g ∈ G" and "Let a and b be elements of G.", but the source says `g : G`, because in "Suppose that for every g ∈ G, …" and "Let a be an element of G." the `G` of an earlier "Let G be a group" is not known to be a type.

### 12. "Since f is injective, it suffices to show that f x = f y"

The reader sees this. The source still says "By the definition of injective, it suffices to show that f x = f y", because "Since …, it suffices to show that …" does not parse. With it, `Move.reduce` can write what the reader sees.

### 13. Better words that only the reader sees

`Phrase.shownAs` gives the reader other words than the source, where English cannot be read yet: "Let ε > 0 be a real number", "Fix such an N", "by the choice of N₁", "by assumption", "f and g are injective", "x ∈ A, x ∈ B, and x ∈ C", "either there exists k such that …, or there exists …", "In the case where n = 2k for some k:", "x < 0" for `¬ 0 ≤ x`, "as squares are never negative". Reading any of them would let the source say it too. "By the choice of N₁" would have to look for the facts that came with `N₁`.

### 14. Changes that we made on this side

- `typeOfMember?`: with Mathlib, "Let x ∈ A" took the set `A` for a type, since it can be turned into one.
- `lowerStatementLinesOpt`: "Let α be a lattice. Let A be a set." got two types `α`.
- Contradictions can have a reason: "This is a contradiction by arithmetic." The wordings are there; `elabContradiction` does not use `said.given?` yet.

### 15. New words that only the reader sees

Also shown with `Phrase.shownAs`: "Let p = lpf(N! + 1)" (the source says "Let p be such that p = …"), "A is closed and bounded", "g(f(x)) = x for every x, and f(g(y)) = y for every y", "if P implies Q, then …", "by induction on n" for an induction on `4 ≤ n`, "δ > 0 and for every x, …" after "choose δ such that".

### 16. Set-builder notation is scoped now

`{x | p x}` of `Library/Sets.lean` is read as `Distill.Set` only where `Distill` is open. Before, it was ambiguous in every file that uses Mathlib's, and such a file could fail to open in the editor. The proofreader accepts the operators im, lcm, lpf, span, tr and rank, for which LaTeX has no command.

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

**The value of a function as a witness.** "Since x ∈ B, f x ∈ f '' B by the definition of image." It has to try `x`.

**Parts that hold by definition.** After "Take n = 2.", "Therefore, 2 ∈ A and 2 = 2." and "We claim that n = 2 works." do not finish the goal `n ∈ A ∧ n = 2`, though 2 ∈ A is known.
