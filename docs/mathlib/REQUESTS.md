# Requests to the core

The Mathlib side now also owns Lean → English (`lean/Distill/Informalize/`, the methods). What it does itself is marked **(ours)**; the rest is for the owner of English → Lean and `src/`. Most valuable first. Please answer under a request, or delete it when it is done. Counts come from [coverage.md](coverage.md).

To try an example, put `import DistillMathlib` and `open Distill.English DistillMathlib` above it and run `lake env lean file.lean` in `lean/mathlib/`. `explain in` prints the English of a declaration, and checks that Distill reads it back as the same statement with a complete proof. `explain (partial) in` allows steps in Lean, and `explain (one_way) in` allows English that is not read back.

## Wrong or misleading

These say something untrue, so they matter more than coverage.

## The English side

### 11. Elements of a group

The reader sees "for every g ∈ G" and "Let a and b be elements of G.", but the source says `g : G`, because in "Suppose that for every g ∈ G, …" and "Let a be an element of G." the `G` of an earlier "Let G be a group" is not known to be a type.

### 13. Better words that only the reader sees

`Phrase.shownAs` gives the reader other words than the source, where English cannot be read yet: "Let ε > 0 be a real number", "Fix such an N", "by the choice of N₁", "x ∈ A, x ∈ B, and x ∈ C", "either there exists k such that …, or there exists …", "In the case where n = 2k for some k:", "x < 0" for `¬ 0 ≤ x`, "as squares are never negative". Reading any of them would let the source say it too. "By the choice of N₁" would have to look for the facts that came with `N₁`.

### 14. Changes that we made on this side

- `typeOfMember?`: with Mathlib, "Let x ∈ A" took the set `A` for a type, since it can be turned into one.
- `lowerStatementLinesOpt`: "Let α be a lattice. Let A be a set." got two types `α`.
- Contradictions can have a reason: "This is a contradiction by arithmetic." The wordings are there; `elabContradiction` does not use `said.given?` yet.

### 15. New words that only the reader sees

Also shown with `Phrase.shownAs`: "Let p = lpf(N! + 1)" (the source says "Let p be such that p = …"), "A is closed and bounded", "g(f(x)) = x for every x, and f(g(y)) = y for every y", "if P implies Q, then …", "by induction on n" for an induction on `4 ≤ n`, "δ > 0 and for every x, …" after "choose δ such that".

### 16. Set-builder notation is scoped now

`{x | p x}` of `Library/Sets.lean` is read as `Distill.Set` only where `Distill` is open. Before, it was ambiguous in every file that uses Mathlib's, and such a file could fail to open in the editor. The proofreader accepts the operators im, lcm, lpf, span, tr and rank, for which LaTeX has no command.

### 16. A method that has the name of a theorem

"By positivity, 0 ≤ (x - 1) ^ 2." is not accepted any more when Mathlib is imported. `Library/Base.lean` now calls `Nat.succ_pos` and others "positivity", and `resolveOne?` in `English/Automation.lean` looks for a method only if no theorem has the name. It could return the methods as one more option of `.choice`. `square_nonneg` in `DistillMathlibTests/Methods.lean` is `(one_way)` until then.

### 17. Long English proofs take too long (breaks the benchmark)

On `lmesh/scaling` at 9a7cbdc, `lake exe benchmark` stops with "english1000.lean has errors": the 1000 sentences need more than Lean's 200000 heartbeats, which also happens without our changes. With the limit lifted (one run), checking takes 33 s for 500 sentences and 318 s for 1000, where `benchmark.md` has 1.7 s and 3.8 s. So a step costs more the more facts are known. Translating is as fast as before.

### 18. A panic while a sentence is checked

Reading back "By checking every case, !![a, 0; 0, a] i j = (a • 1) i j." (from `ext i j; fin_cases i <;> fin_cases j <;> simp`) prints "PANIC at Lean.instantiateLCtxMVars … Invalid auxiliary declaration found in local context". It comes from `grobner`, which cannot have the theorem itself among its hypotheses. The step could clear auxiliary declarations before it runs `grind` or `grobner`.

### 19. `(fun x => by simp)` does not parse while `Distill.English` is open

`Iff.intro (fun x => by` … `simp) (fun x => by simp)` fails with "expected ')', ',' or ':'", or an English parse error. Without `open Distill.English` it is fine. The tests that need such a proof are in `DistillMathlibTests/InsideTerms.lean`, which does not open it.

### 20. Proof steps and the fidelity refactor

For the typed statements and `Faithful`. "Explained" in coverage.md means that there are words for every step. It does not mean that anything checked the words, so it must not be read as fidelity.

A step already comes with what a check needs: the goals before and after, the proof term of the step (`ExtractedStep.assignedExpr?`), and a `Move` whose formulas are Lean expressions with their local context, not text. A certificate could take these as they are.

Where Lean → English does not fail closed yet. We change these on our side, after the running survey:

- **Errors while a reason is read.** Several `catch _ => pure …` in `Informalize/Plan*.lean` go on with an empty reason. The step then stands without one and counts as explained.
- **Too many theorems.** `rewritingReason` in `Plan.lean` gives no reason if there are more than three, and does not say so.
- **Side conditions.** Of an argument that a tactic can fill in (`autoParam`), only the facts are named (`filledByTactic` in `Reasons.lean`), also if the author wrote a proof with a theorem there.
- **Names.** After `cases n with | succ n`, the old `n` is shown as `n'` although the text introduced it as `n`. And `∃ᶠ (a) in atTop, y ≤ u a` can be shown where `a` is already something else. Both are right in Lean and mislead a reader. They are good cases for the mutation tests on variable capture.

One that was wrong and is fixed, for the regression corpus: `h.elim (fun e => ?_) (fun e => e.elim k fun g => ?_)` was told as two cases, without the one that `k` settles (`settlesCase` in `PlanCases.lean`).

**To agree on:** we use `Formula`, `Move`, `Reason` and `Phrase` from `Core` everywhere. If their types change, please push that part early, so that we can follow in small steps. Until then we keep out of `Core` as far as we can.

## Done on the English side (2026-12-23)

Please merge `lmesh/scaling`, and drop the marks `(one_way)` that are no longer needed.

- A structure is known to the lines after it, and a title keeps its apostrophe.
- "Since f is injective, it suffices to show that …", "f and g are injective", "Let a and b be integers.", "In the case where P and Q:" and "(by assumption)" can be read, and Distill writes them in the source too.
- Calculations, what a theorem says as a fact, facts before "it suffices", the whole goal after "It suffices to show that", what holds by definition after "Take n = 2.", and "This is a contradiction by arithmetic."
- Lean's `calc`, `have … := by …` and `if … then by … else …` while `Distill.English` is open (`Tests/ByBlocks.lean`).
- `there exists` says which kind of number: "there exists an integer k such that n = 2k".

`Move.addUp` and `Move.shortened` stay words for readers only: they describe what a tactic did.

## Still to do on the English side

- **The value of a function as a witness.** "Since x ∈ B, f x ∈ f '' B by the definition of image." It has to try `x`.
- Everything under 11, 13 and 15.
