# Known Issues

Open issues tracked across the Phase 1–3 core refactor on `lmesh/bidirectional`. Each item notes its current status and the phase expected to close it.

## Open Issues

### KI-4: Mixed English/Lean parser dispatch lacks line/block framing (Iter 4 F7)
- **Symptom:** `English/Syntax.lean` and `English/Tactics.lean` rely on interleaved Lean tactic parser precedence without an explicit line/block framing boundary before dispatch, causing fragile backtracking and edge-case parse ambiguity on malformed or multi-line mixed English/Lean proofs.
- **Expected close:** **Phase 3** (line/block framing before dispatch while preserving mixed English/Lean proofs with no explicit escape syntax).

### KI-5: Visual baselines in `tests/visual-baselines/` regenerated — pending approval
- **Status:** All 6 baseline PNGs (`guide-document-{light,dark}.png`, `guide-split-{light,dark}.png`, `guide-code-{light,dark}.png`) have been regenerated from the current default guide (`Guide: supported proof constructions`) and verified at 0.000% diff in `scripts/test-frontend-parity.py`, but remain **pending explicit user approval**.
- **Expected close:** Upon user approval of the regenerated baseline images.

## Recently Closed (Pre-Phase 3 Informalizer Rewrite & KI-6)

- **KI-6** (`scripts/test-hybrid-browser.py`): Converted Test (g) parts 2–3 (`If ... Otherwise ...` and `Choose x such that ...`) into boundary tests asserting Distill's honest parse error (`parse error near ...`) and verifying `Verified` is withheld; full hybrid browser suite passes.
- **Informalizer rewrite** (`Plan.lean`, `Render.lean`): Rewritten from scratch for the supported core set (`intro`, `exact`, `apply`, `have`, `ext`, term-mode equivalents, gaps, opaque fallback), removing dead `isRefl`/`isIff`/multi-part branches and reducing `Plan.lean` + `Render.lean` by 583 lines (`1,682 → 1,099`).

## Recently Closed (Phase 2 — Commit `820a261`)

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
