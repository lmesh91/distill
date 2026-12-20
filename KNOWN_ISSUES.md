# Known Issues

Open issues tracked across the Phase 1–3 core refactor on `lmesh/bidirectional`. Each item notes its current status and the phase expected to close it.

## Open Issues

### KI-4: Mixed English/Lean parser dispatch lacks line/block framing (Iter 4 F7)
- **Symptom:** `English/Syntax.lean` and `English/Tactics.lean` rely on interleaved Lean tactic parser precedence without an explicit line/block framing boundary before dispatch, causing fragile backtracking and edge-case parse ambiguity on malformed or multi-line mixed English/Lean proofs.
- **Expected close:** **Phase 3** (line/block framing before dispatch while preserving mixed English/Lean proofs with no explicit escape syntax).

### KI-5: Visual baselines in `tests/visual-baselines/` reflect pre-narrowing Guide preset
- **Symptom:** `scripts/test-frontend-parity.py` fails on `guide-document-light` with a 6.88% pixel diff because the approved baselines were captured when the default preset was `Guide: all English proof constructions` (`union commutativity by symmetry`, `Either ... in which case ...`), before scope narrowing updated the preset to `Guide: supported proof constructions`.
- **Expected close:** **Test/baseline refresh** (re-approve `tests/visual-baselines/guide-*.png` via `test-frontend-parity.py --update-baselines` once approved; deferred while keeping existing suites unchanged during Phase 1–3 refactors).

### KI-6: `scripts/test-hybrid-browser.py` Test (g) exercises removed pre-narrowing constructs
- **Symptom:** Tests (a)–(f) and (g) part 1 (`english-intersection`) pass, but Test (g) parts 2–3 load `If ... Otherwise ...` and `Choose x such that ...` expecting verification; both constructs were removed during scope narrowing and now intentionally hit the honest parse-error boundary.
- **Expected close:** **Test refresh** (update Test (g) to test supported constructs and/or assert the honest parse-error boundary for removed constructs; deferred while keeping existing suites unchanged during Phase 1–3 refactors).

## Recently Closed (Phase 2)

- **KI-1** (`Extract.lean`, `Plan.lean`, `Render.lean`): Removed all `tacticHeadName`/`tacHead ==` checks in `Plan.lean`; `expandStepMVar` expands intermediate metavariables up to `goalsAfter`, so destructuring `intro ⟨hp, hq⟩` exposes its eliminator/pattern-match proof term and falls back honestly to an opaque step instead of being misclassified as a plain variable introduction.
- **KI-2** (`Plan.lean`, `Render.lean`): `ext x` is classified purely from proof-term `Expr` inspection (`isExtLambdaToMVar`, registered `@[distill_name]` extensionality theorems, and `isSubsetExpr` on subgoal `Expr`s); `Set.ext` explains as two inclusions while unregistered `funext` falls back honestly to an opaque step.
- **KI-3** (`Plan.lean`, `Render.lean`): Replaced string-based expression checks (`hasRawLeanIdent`, `splitOn "⊆"`, `startsWith s!"{txt} ∈ "`, `splitOn "(by "`) with pure `Expr` inspection (`exprHasRawLeanConst`, `isSubsetExpr`, `isMemOfFVar`, `IntroItem`, `hasNestedTactic`); pretty-printing happens only at final rendering.

## Recently Closed (Phase 1 — Commit `4916284`)

- **Iter 4 F3** (`Informalize.lean`): `have` with a `gap`/admitted child preserves `"We have that P."` before `"Proof omitted."`.
- **Iter 4 F4** (`Render.lean`): Non-`"step"` recovery children are excluded from `Observe that ... : ...` inlining.
- **Iter 4 F5** (`Extract.lean`): Branch containers use `syntaxSourceStringWithFile fm ti.stx`.
- **Iter 4 F6** (`Informalize.lean`): `markAdmittedStep` propagates `admitted` bottom-up from children and `:= by sorry`.
- **Iter 4 F8** (`project.ts`): Preamble edits splice only the edited slice, preserving untouched `/-! ... -/` blocks.
- **Iter 4 F9** (`project.ts`): Detail-to-step promotion strips `-- [explanation unavailable]` and filters `Lean evidence:` lines.
- **Iter 4 F10** (`prose.ts`): `unwrapDocCommentLines` unescapes `- /` back to `-/`.
