# Lessons Learned

Architectural and engineering lessons distilled from building, expanding, narrowing, and refactoring Distill's bidirectional Lean 4 proof engine on `lmesh/bidirectional`.

## 1. Ground Explanations in Proof Terms and Info Trees, Not Tactic Strings

- **Failure mode:** Classifying steps by tactic head names (`tacticHeadName`, `tacHead == "intro"`) or inspecting pretty-printed strings (`"⊆"`, `hasRawLeanIdent`) is brittle. Pattern-destructuring `intro ⟨hp, hq⟩` produces a `casesOn`/`And.rec` eliminator in the proof term, `exact (by ...)` embeds arbitrary tactic blocks, and `ext x` applies an `@[ext]` lemma that may introduce multiple binders or subgoals.
- **Rule:** Inspect the elaborated `Expr` proof term and `InfoTree` goal/context deltas (`mctxBefore`/`mctxAfter`, `goalsBefore`/`goalsAfter`, `Expr.isAppOfArity`, `Expr.isLambda`, `Expr.isLet`, `Expr.getAppFn`) to decide the typed step IR. Pretty-printing (`ppExpr`) belongs strictly at the final rendering stage.
- **Honest fallback:** Whenever a proof term or info-tree delta falls outside the supported explainer handlers, emit an honest opaque step (preserving goal before/after) rather than guessing or emitting misleading prose.

## 2. Keep the Typed Step IR Strictly Inside the Informalizer

- **Failure mode:** In `archive/old-bidirectional`, persisting a separate bidirectional IR with node IDs, revision vectors, and correspondence statuses created sync drift, stale state bugs, and a second source of truth competing with Lean's elaborator.
- **Rule:** The hybrid source buffer is the single source of truth. English proof lines remain Lean syntax elaborated directly by Lean; the typed step IR lives exclusively inside `Distill.Informalize`, derived fresh from proof terms and info trees on each elaboration. It is never stored, synced, or used on the English → Lean path.

## 3. Separate Lean-View Compilation Catches Witness Drift Immediately

- **Failure mode:** Recording or synthesizing Lean tactics for English steps can silently produce invalid Lean (missing binders, wrong indentation, unresolvable names, or shadowed hypotheses) even when the English elaborator succeeds.
- **Rule:** Every witness-based or recorded Lean projection must pass an independent Lean-view compile check (`LeanView.lean` / `Tests.RecordedLeanSuite`). Anything that cannot be derived and checked cleanly falls back honestly instead of claiming verification.

## 4. One Universal Rule for Unparseable Proof Lines

- **Failure mode:** Special-casing English lead words (`distillLeadWords`) created confusing asymmetries where typoed English lines produced raw Lean parser errors while other lines produced Distill errors.
- **Rule:** Inside a proof, any line that parses as neither supported English nor a Lean tactic receives Distill's parse error with suggestions, regardless of its first word. Framing lines/blocks before dispatch (Phase 3) keeps mixed English/Lean proofs working without explicit escape syntax.

## 5. Never Leak Internal Artifacts into User-Facing Views

- **Failure mode:** `sorryAx`, raw Lean internal names (`_example`, `Distill.Set.Subset`), `-- [explanation unavailable]` prefixes, raw `Lean evidence:` lines, and `/-! ... -/` escaping (`- /`) repeatedly surfaced in Document view or after detail promotion.
- **Rule:** Sanitize and unescape at clear module boundaries (`prose.ts`, `reconcile.ts`, `project.ts`), propagate `admitted` bottom-up from children and `sorry` terms, and never inline non-`"step"` recovery children as valid proof prose.

## 6. Modularize Early and Measure Fixed Core Honestly

- **Failure mode:** A 1,500-line `hybridDocument.ts` and duplicated named-decl vs. `_example` logic in `Extract.lean` slowed down bug fixes and hid cross-cutting regressions.
- **Rule:** Split distinct responsibilities (`types.ts`, `prose.ts`, `serialize.ts`, `reconcile.ts`, `project.ts`) while keeping every core file honestly registered in `scripts/core-size.mjs`. Refactors should shrink the Fixed Core, not hide code outside the counter.

## 7. Keep Browser Suites and Visual Baselines Synchronized with Scope Changes

- **Lesson:** Narrowing supported English constructs updated the Guide preset and Lean tests (`Tests/RecordedLeanSuite.lean`), but left `tests/visual-baselines/guide-*.png` and `scripts/test-hybrid-browser.py` Test `(g)` expecting pre-narrowing constructs (`If/Otherwise`, `Choose`). Always run browser parity, hybrid browser, and visual baseline suites after scope or frontend changes.

## 8. Guards in Lean Do-Notation Do Not Short-Circuit Nested Actions

- **Failure mode:** `if e.isArrow && (← whnf e.bindingBody!).isConstOf ...` panicked on valid proofs. The `(← ...)` is lifted in front of the whole condition, so it runs before the guard. In production `LEAN_ABORT_ON_PANIC=1` turns that into a crashed server.
- **Rule:** Pattern match, or nest the `if`s. Every suite runs with abort-on-panic, so a panic fails the build.

## 9. Check Both Views Against Each Other

- **Failure mode:** Lean suites compiled the Lean recorded for each step, while the editor flattened its indentation, duplicated mixed blocks, and dropped `·` bullets. English said Verified and Code view had errors, and no test compared them.
- **Rule:** Test through the app: when Document view is Verified, the Lean shown in Code view must verify on its own, including nested blocks and sections that mix English and Lean.

## 10. A Softer Diagnostic Needs a Harder Status

- **Failure mode:** Making unfinished proofs warnings removed the error that had been masking two gaps: an empty `distill example` was missing from the inspection, and `Verified` could be computed from the inspection of earlier text.
- **Rule:** `Verified` requires a current inspection in which every declaration is reported and verified. Never rely on an error happening to be present.
