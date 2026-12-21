# Known Issues

Tracked issues across the Phase 1–3 core refactor on `lmesh/bidirectional`.

## Open Issues

- **KI-7** (titles): a `distill theorem` title cannot contain a Lean keyword (`open`, `end`, `where`, ...). The parse error names the token but does not say why.
- **KI-8** (case splits): English states two to six cases, and each case may introduce facts but not new objects. `rcases h with ⟨x, hx⟩ | h` on an existential stays an opaque step.
- **KI-9** (mixed sections): when an unfinished section mixes English and Lean steps, Code view shows and edits it as one block, so editing it there turns the whole section into Lean.
- **KI-10** (visual baselines): the approved images depend on the fonts of the machine that made them. On another machine, regenerate references from `main` before comparing.

## Recently Closed (Phase 3 — English Subsystem Rewrite)

- **KI-4** (`English/Syntax.lean`, `English/Tactics.lean`, `English/PropElab.lean`, `English/Automation.lean`, `English/Statement.lean`): Replaced interleaved `tactic` category parsers and character-scanner guards with explicit line/block framing (`distillProofBlock`) that frames each proof unit before dispatching to Lean's pure `tacticSeq1Indented` or Distill's `distill_sent_body` parser. Zero Distill parsers are registered in Lean's `tactic` category; mixed English/Lean proofs work without escape syntax; leading `;` and `|` (e.g. `; nonsense`, `| nonsense`) and all other unparseable lines produce Distill's uniform parse error with suggestions.
- **KI-5** (`tests/visual-baselines/`): All 6 regenerated baseline PNGs (`guide-document-{light,dark}.png`, `guide-split-{light,dark}.png`, `guide-code-{light,dark}.png`) approved by the user and verified at `0.000%` diff in `scripts/test-frontend-parity.py`.

## Recently Closed (Pre-Phase 3 Informalizer Rewrite & KI-6 — Commit `2266593`)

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
