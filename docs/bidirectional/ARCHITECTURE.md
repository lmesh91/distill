# Bidirectional Distill Architecture

This document records the architectural direction, established contracts, and tentative implementation decisions guiding Distill's evolution from the current Lean→English informalizer and interactivity layer into a full bidirectional English↔Lean system, under [`CONSTITUTION.md`](../../CONSTITUTION.md) and [`SPECIFICATION.md`](SPECIFICATION.md).

---

## 1. Core Architectural Direction: Evolving Presentation IR

Rather than introducing a parallel mathematical IR that duplicates existing vocabulary, Distill's long-term bidirectional hub **evolves the existing `Presentation IR`** (`PresentedDecl`, `ProofStep`, `Block`, `Branch`, `Claim`, `MathObject`, `Reason`, `StepOrigin`, `Evidence`):

- **Shared Mathematical IR (`Presentation IR`):** Captures scoped declarations, hierarchical proof steps, semantic references, dependencies, obligations (`gap`), and non-destructive detail expansions (`expansion?`). In future phases, `MathExpr` and `ProofStep` will generalize to hold both elaborated Lean `Expr` terms and unelaborated/ambiguous mathematical intentions.
- **Formal Evidence Layer (`ProofIR` + `InfoTree` + `Verify`):** Remains distinct from mathematical reasoning. `ProofIR` records Lean-specific tactic execution, goal graphs, hypothesis lineage, and automation evidence; `Distill.Informalizer.verify` establishes formal agreement between `Presentation IR` and `ProofIR`.
- **Contextual Elaboration:** Distill relies on Lean 4's existing elaboration, type inference, name resolution, and kernel verification rather than reimplementing a standalone type system.
- **Non-Destructive Presentation:** Normalization passes and detail-level folding/expansion MUST preserve access to underlying mathematical steps (`expansion?`), formal evidence (`Evidence`), and many-to-many source correspondence (`StepOrigin` / `leanSpans`).
- **Layered Automation:** Core representation, reversible canonical grammar, contextual elaboration, and interactive inspection are strictly deterministic. Optional AI systems may later propose interpretations or tactic fills behind the same kernel-verification and author-intent confirmation gates.

---

## 2. Existing Codebase Evaluation (Reuse vs. Extend)

| Existing Component | Location | Disposition |
| --- | --- | --- |
| `ProofIR` & `Extract` | `lean/Distill/Informalizer/IR/Proof.lean`, `Extract/` | **Reuse.** Provides formal evidence, tactic nodes, `SyntaxOrigin` spans, goal graph, and automation evidence. |
| `Presentation IR` | `lean/Distill/Informalizer/IR/Presentation.lean` | **Extend.** Already models mathematical steps, hierarchy, `expansion?`, `StepOrigin`, and `Evidence`. |
| `Text` tree | `lean/Distill/Informalizer/Text.lean` | **Extend.** Add `.atom (info : AtomInfo) (body : Text)` so semantic references originate from IR rather than string heuristics. |
| `Render` & `@[distill_translator]` | `lean/Distill/Informalizer/Render/` | **Extend.** Add `RenderContext.interactive` to emit IR-backed `.atom` references while preserving plain markup tests. |
| `Pipeline` & `Verify` | `lean/Distill/Informalizer/Pipeline.lean`, `Verify.lean` | **Reuse.** Enforces verification gate and honest fallback (`renderStatementOnly` / `renderQuoted`). |
| `Distill.translate` RPC | `lean/Distill/Translate.lean` | **Keep for compatibility; supersede with versioned structured RPC (`Distill.inspect`, `Distill.goalAt`, `Distill.resolveAtom`, `Distill.expandStep`).** |
| `relay/server.ts` | `relay/server.ts` | **Reuse.** Forwards LSP and `$/lean/rpc/*` transparently to `lake serve`. |
| `src/lib/lean/client.ts` | `src/lib/lean/client.ts` | **Extend.** Add structured inspection, on-demand RPC methods, and version guards. |
| `LeanEditor`, `RichText`, `LevelLayout` | `src/lib/components/` | **Extend & share** across `/app/levels/[slug]`, `/app/lean`, and future bidirectional authoring views. |

---

## 3. Established Architectural Contracts vs. Tentative Implementation Decisions

### Established Contracts (Normative in Phase 1+)

1. **Versioned Document RPC (`schemaVersion: 1`):**
   - `Distill.inspect` returns structured declarations (`InteractiveDecl`), recursive proof hierarchy (`InteractiveStep`), persistent `DocumentId`s, many-to-many 0-based `leanSpans`, `VerificationSummary`, `semanticTokens`, and compatibility `lines`.
   - `Distill.goalAt` resolves proof contexts on demand at `{ line, character }` across nested proof blocks and multiple goals, returning both Lean and English contexts (before and after where available).
   - `Distill.resolveAtom` resolves full hover metadata (English definition/statement, Lean signature, module, source line, docstring) on demand from Lean's `Environment` and translators.
   - `Distill.expandStep` resolves detailed sub-steps on demand for steps with `hasExpansion = true`.
2. **Persistent `DocumentId` vs. Ephemeral Lean IDs:**
   - Document IDs are deterministic structural paths (`decl:<declName>/step:<path>`), independent of Lean's per-elaboration `MVarId`/`FVarId`s. Path injectivity is formally proved in `Distill.Informalizer.Invariants`.
3. **IR-Originating Semantic Atoms:**
   - Every hoverable definition, theorem, tactic, hypothesis, or variable in English/LaTeX is emitted as `Text.atom` during `Render` from `Presentation IR` / `ProofIR` / `Environment`, never inferred by regex over rendered text.
4. **Honest Verification & Partiality:**
   - `VerificationSummary.fromCheck` is formally proved in Lean never to report `status = .verified` when `statementVerified = false`, `proofVerified = false`, `hasSorry = true`, or `hasGaps = true`.
   - Incomplete proofs, errors, and unsupported tactics still return partial structure, valid surrounding steps, and explicit `gap` / `untranslated` nodes.
5. **Submission & Sandbox Isolation:**
   - `POST /api/submissions`, `distill-verifier`, Bubblewrap isolation, `checkLevelCitations`, and scoring remain completely decoupled from interactive RPC state.

### Tentative Implementation Decisions (Reversible in Later Phases)

1. **Structural Path Format for `DocumentId`:** Currently encoded as slash-separated declaration + step-index paths (`decl:Foo/s:0/b:1/s:2`). When persistent authored English documents are stored in a database, this may be paired with content-addressed or UUID anchors mapped onto structural paths during reconciliation.
2. **Client-Side Caching Strategy:** Currently caches `resolveAtom` and `expandStep` per LSP `docVersion` in memory on the frontend. Multi-file workspaces may later move declaration metadata caching to a shared workspace service.
3. **Scroll Synchronization Anchor Granularity:** Currently aligns CodeMirror scroll line offsets with English step DOM elements using `leanSpans` interpolation (re-computed on expand/collapse). Future side-by-side inline editing may upgrade this to piecewise-linear anchor splines.
4. **Single-File Standalone Reader (`/app/lean`):** Currently operates on a single editable/loadable `.lean` buffer via the existing `lake serve` relay. Multi-file project browsing and external Lake workspace mounting are deferred to later phases.

---

## 4. Architectural Decision Records (ADRs)

### ADR-01: Evolve `Presentation IR` instead of creating a second semantic IR
- **Decision:** Keep `Presentation IR` as the mathematical representation and build interactive document projection directly on it.
- **Alternatives considered:** Building a separate `ProofGraph` IR with its own expression/step AST alongside `Presentation IR`.
- **Rationale:** Duplicating mathematical vocabulary (`fix`, `assume`, `derive`, `split`, `calc`, `claim`, `gap`, `expansion?`) creates drift and double maintenance without adding capability. `Presentation IR` already separates mathematical reasoning from `ProofIR` tactics and carries `Evidence` + `StepOrigin`.
- **Bidirectional implication:** Phase 2 can generalize `MathExpr` and `ProofStep` in place (adding optional unelaborated/ambiguous states) while keeping all existing normalization, verification, and rendering passes intact.

### ADR-02: Split `Distill.inspect` (structural) from on-demand `resolveAtom` / `goalAt` / `expandStep`
- **Decision:** Keep `Distill.inspect` lean (tree structure, lightweight `AtomInfo` refs, `hasExpansion` flags, spans, semantic tokens) and fetch full declaration hover details, cursor proof contexts, and step expansions on demand.
- **Alternatives considered:** Eagerly computing every theorem's full English statement, docstring, every line's before/after English goal state, and every expansion inside a single `Distill.inspect` payload.
- **Rationale:** Eager computation scales poorly on large proofs and degrades edit responsiveness during rapid typing. On-demand RPC calls with version guards and client-side caching keep typing latency low while providing instant detail when inspected.
- **Bidirectional implication:** Natural fit for incremental localized re-elaboration and large multi-file developments.

### ADR-03: Replace separate "Lean output" panel with inline VS Code-style squiggles + dedicated Proof Context panel
- **Decision:** Render LSP diagnostics as inline wavy underlines + hover tooltips in `LeanEditor`, move "Check proof" to the top-right toolbar, and dedicate the lower workspace pane to the dual-language `ProofContext` (InfoView).
- **Alternatives considered:** Keeping a 4-pane layout with both a separate "Lean output" list and a new "Proof context" panel.
- **Rationale:** Matches standard Lean/VS Code ergonomics, frees vertical space for rich Lean + English proof context inspection, and keeps diagnostics directly at the offending source span (with a compact title-bar diagnostic indicator for quick jumping).
- **Bidirectional implication:** Gives proof obligations and local contexts a permanent first-class home as users edit or take over proofs in either language.

---

### ADR-04: Unfinished work is a warning; mistakes are errors

- **Context:** An unfinished proof is a normal state while writing, but it must never look finished.
- **Decision:** A proof, case, or section with goals left reports one warning on the step where it stops and admits the goals, so the declaration is `partial` and the UI says Incomplete. A step that fails reports only its own error. Lean's `declaration uses sorry` warning is turned off for English proofs, which already warn at the exact step. Lean-authored proofs keep Lean's own `unsolved goals` error. The Lean view closes an unfinished English proof with a `sorry` that belongs to no step, so it never enters the stored source.

### ADR-05: One hover card, filled by providers

- **Context:** Diagnostics, cited definitions, and symbols each had their own tooltip, and overlapping ones broke each other's styling.
- **Decision:** `lib/editor/hoverCard.ts` owns a single card. Providers contribute ranked sections (errors, warnings, then definitions). Lean reports what every symbol in a formula means (`MathSpan.symbols` and `DocumentInspection.symbolAtoms`), resolving overloaded notation through its instance. The editor only works out which glyph is under the pointer. Code view registers diagnostics alone.

## 5. Phased Roadmap

1. **Phase 1 (This Branch):** Versioned structured RPC, persistent `DocumentId`s, IR-backed hover atoms with on-demand resolution & level/module navigation, dual-language InfoView, expandable proof trees, bidirectional selection & semantic scroll sync, inline diagnostic squiggles, InfoTree semantic highlighting, Unicode backslash input, standalone single-file reader, and formal Lean invariants.
2. **Phase 2 (Shared Mutable Document & Reversible Canonical Grammar):** Generalize `Presentation IR` for unelaborated/ambiguous states; introduce shared `@[distill_rule]` bidirectional grammar/vocabulary registrations; prove canonical round-trip soundness for the core fragment in Lean.
3. **Phase 3 (Source-Preserving Bidirectional Editing & Takeover):** Localized edits from either English or Lean, explicit `Disagreement` surfacing, and obligation filling in either language.
4. **Phase 4 (Optional AI Proposal Layer & Multi-File Projects):** Opt-in neuro-symbolic proposals strictly behind kernel verification and author-intent confirmation, plus multi-file Lean project exploration and independently checkable Lean exports.
