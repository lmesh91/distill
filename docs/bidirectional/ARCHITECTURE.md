# Bidirectional Distill Architecture

This document records the architectural direction, established contracts, and tentative implementation decisions guiding Distill's evolution from the current Lean→English informalizer and interactivity layer into a full bidirectional English↔Lean system, under [`CONSTITUTION.md`](../../CONSTITUTION.md) and [`SPECIFICATION.md`](SPECIFICATION.md).

---

## 1. Core Architectural Direction: Evolving Presentation IR

Distill's central design keeps three layers distinct:

> **Authored English / Lean ↔ Shared Mathematical Representation ↔ Lean Elaboration & Kernel-Verified Evidence**

As an architectural direction, Distill evolves the existing `Presentation IR` (`PresentedDecl`, `ProofStep`, `Block`, `Branch`, `Claim`, `MathObject`, `Reason`, `StepOrigin`, `Evidence`) into the shared mathematical representation rather than building a duplicate mathematical AST from scratch. Preserving its proof hierarchy and semantic vocabulary avoids drift, while leaving the implementation free to introduce separate authored, unresolved (`MathIntent`), and elaborated node types or projections where editable mathematics requires capabilities beyond extracted Lean proofs:

- **Shared Mathematical Representation (`Presentation IR` + Future `MathIntent`):** Captures scoped declarations, hierarchical proof steps, semantic references, dependencies, obligations (`gap`), and non-destructive detail expansions (`expansion?`). Editable mathematical documents additionally require incomplete declarations, ambiguous notation, prose without formal counterparts, multiple candidate interpretations, unresolved references, and persistent `NodeId`s across edits—modeled via explicit algebraic types (`MathIntent`, independent provenance/confirmation/verification/correspondence dimensions) rather than overloaded `Option Expr` fields.
- **Formal Evidence Layer (`ProofIR` + `InfoTree` + `Verify` + Kernel):** Remains distinct from mathematical reasoning. `ProofIR` records Lean-specific tactic execution, goal graphs, hypothesis lineage, and automation evidence; `Distill.Informalizer.verify` checks presentation agreement against `ProofIR`; Lean's kernel (and `distill-verifier`) remains the sole authority for formal soundness.
- **Contextual Elaboration:** Distill relies on Lean 4's existing elaboration, type inference, name resolution, and kernel verification rather than reimplementing a standalone type system.
- **Non-Destructive Presentation:** Normalization passes and detail-level folding/expansion MUST preserve access to underlying mathematical steps (`expansion?`), formal evidence (`Evidence`), and many-to-many source correspondence (`StepOrigin` / `leanSpans`).
- **Layered Automation:** Core representation, reversible canonical grammar, contextual elaboration, and interactive inspection are strictly deterministic. Optional AI systems may later propose interpretations or tactic fills behind the same kernel-verification and author-intent confirmation gates.

---

## 2. Existing Codebase Evaluation (Reuse vs. Extend)

| Existing Component | Location | Disposition |
| --- | --- | --- |
| `ProofIR` & `Extract` | `lean/Distill/Informalizer/IR/Proof.lean`, `Extract/` | **Reuse.** Provides formal evidence, tactic nodes, `SyntaxOrigin` spans, goal graph, and automation evidence. |
| `Presentation IR` | `lean/Distill/Informalizer/IR/Presentation.lean` | **Evolve.** Already models mathematical steps, hierarchy, `expansion?`, `StepOrigin`, and `Evidence`; future phases may introduce dedicated authored/unresolved (`MathIntent`) projections alongside it. |
| `Text` tree | `lean/Distill/Informalizer/Text.lean` | **Extend.** Adds `.atom (info : AtomInfo) (body : Text)` so semantic references originate from IR rather than string heuristics; `Text.leaves` is total so `Text.toMarkup_atom` is kernel-verified. |
| `Render` & `@[distill_translator]` | `lean/Distill/Informalizer/Render/` | **Extend.** Adds `RenderContext.interactive` to emit IR-backed `.atom` references while preserving plain markup tests. |
| `Pipeline` & `Verify` | `lean/Distill/Informalizer/Pipeline.lean`, `Verify.lean` | **Reuse.** Enforces verification gate and honest fallback (`renderStatementOnly` / `renderQuoted`). |
| `Distill.translate` RPC | `lean/Distill/Translate.lean` | **Keep for compatibility; supersede with versioned structured RPC (`Distill.inspect`, `Distill.goalAt`, `Distill.resolveAtom`, `Distill.expandStep`).** |
| `relay/server.ts` | `relay/server.ts` | **Reuse.** Forwards LSP and `$/lean/rpc/*` transparently to `lake serve`. |
| `src/lib/lean/client.ts` | `src/lib/lean/client.ts` | **Extend.** Adds structured inspection, on-demand RPC methods, in-flight RPC session deduplication, and version guards. |
| `LeanEditor`, `RichText`, `LevelLayout` | `src/lib/components/` | **Extend & share** across `/app/levels/[slug]`, `/app/lean`, and future bidirectional authoring views. |

---

## 3. Established Architectural Contracts vs. Tentative Implementation Decisions

### Established Contracts (Normative in Phase 1+)

1. **Versioned Document RPC (`schemaVersion: 1`):**
   - `Distill.inspect` returns structured declarations (`InteractiveDecl`), recursive proof hierarchy (`InteractiveStep`), deterministic structural path IDs (`makeDocumentId`), many-to-many 0-based `leanSpans`, `VerificationSummary`, `semanticTokens`, and compatibility `lines`.
   - `Distill.goalAt` resolves proof contexts on demand at `{ line, character }` across nested proof blocks and multiple goals, returning both Lean and English contexts (before and after where available).
   - `Distill.resolveAtom` resolves full hover metadata (English definition/statement, Lean signature, module, source line, docstring) on demand from Lean's `Environment` and translators.
   - `Distill.expandStep` resolves detailed sub-steps on demand for steps with `hasExpansion = true`.
2. **Identity Separation (`NodeId` vs. `StructuralPath` vs. `ElaborationId`):**
   - Phase 1 exposes deterministic `StructuralPath` identifiers (`decl:<declName>/s:0/b:1/s:2`) produced by `makeDocumentId`, independent of Lean's ephemeral `MVarId`/`FVarId`s (`ElaborationId`). Structural path injectivity within a declaration is proved as a local invariant in `Distill.Informalizer.Invariants` (`makeDocumentId_injective`).
   - Because structural paths shift when sibling steps are inserted or deleted, Phase 2 introduces stable `NodeId` identities with edit reconciliation for persistent bidirectional authoring.
3. **IR-Originating Semantic Atoms:**
   - Every hoverable definition, theorem, hypothesis, or variable in English/LaTeX is emitted as `Text.atom` during `Render` from `Presentation IR` / `ProofIR` / `Environment`, never inferred by regex or identifier-prefix heuristics.
4. **Honest Verification & Partiality (Verified Local Invariants):**
   - Production `VerificationSummary.fromCheck` and `blockHasGapsAndSorry` are formally constrained in `Distill.Informalizer.Invariants` (`fromCheck_verified_iff`, `verified_implies_sound`, `fromCheck_block_with_gap_never_verified`) never to report `status = .verified` when `statementVerified = false`, `proofVerified = false`, `hasSorry = true`, or any `gap` step exists in the proof block.
   - Incomplete proofs, errors, and unsupported tactics still return partial structure, valid surrounding steps, and explicit `gap` / `untranslated` nodes.
5. **Submission & Sandbox Isolation:**
   - `POST /api/submissions`, `distill-verifier`, Bubblewrap isolation, `checkLevelCitations`, and scoring remain completely decoupled from interactive RPC state.

### Tentative Implementation Decisions (Reversible in Later Phases)

1. **Structural Path Format (`makeDocumentId`):** Currently encoded as slash-separated declaration + step-index paths (`decl:Foo/s:0/b:1/s:2`). In Phase 2, persistent authored English documents will introduce stable `NodeId` anchors mapped onto `StructuralPath`s during edit reconciliation.
2. **Client-Side Caching Strategy:** Currently caches `resolveAtom` and `expandStep` per LSP `docVersion` in memory on the frontend. Multi-file workspaces may later move declaration metadata caching to a shared workspace service.
3. **Scroll Synchronization Anchor Granularity:** Currently aligns CodeMirror scroll line offsets with English step DOM elements using `leanSpans` interpolation (re-computed on expand/collapse). Future side-by-side inline editing may upgrade this to piecewise-linear anchor splines.
4. **Single-File Standalone Reader (`/app/lean`):** Currently operates on a single editable/loadable `.lean` buffer via the existing `lake serve` relay. Multi-file project browsing and external Lake workspace mounting are deferred to later phases.

---

## 4. Architectural Decision Records (ADRs)

### ADR-01: Evolve `Presentation IR` as the shared mathematical representation (allowing dedicated authored/unresolved projections)
- **Decision:** Evolve `Presentation IR` into the shared mathematical representation, preserving its existing proof structure and semantic vocabulary (`fix`, `assume`, `derive`, `split`, `calc`, `claim`, `gap`, `expansion?`, `Evidence`, `StepOrigin`). The implementation MAY introduce separate authored, unresolved (`MathIntent`), and elaborated node types or projections where editable mathematics requires them, rather than forcing every existing `Presentation IR` type to be mutated in place.
- **Alternatives considered:** (a) Building an unrelated second mathematical AST from scratch alongside `Presentation IR`; (b) overloading existing `Presentation IR` fields with `Option Expr` for unresolved authoring states.
- **Rationale:** Duplicating proof vocabulary creates drift and double maintenance, while overloading `Option Expr` loses the distinction between unelaborated, ambiguous, and rejected mathematical intentions. Treating `Presentation IR` as the shared core with typed `MathIntent` and `NodeId` projections keeps existing normalization, verification, and rendering passes intact while cleanly supporting incomplete, ambiguous, and prose-only authored states.
- **Bidirectional implication:** Phase 2 can validate the full bidirectional loop on a minimal vertical slice without breaking Phase 1 Lean→English rendering or verification.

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

## 5. Phased Roadmap

1. **Phase 1 (This Branch):** Versioned structured RPC, deterministic `StructuralPath` IDs (`makeDocumentId`), IR-backed hover atoms with on-demand resolution & level/module navigation, dual-language InfoView, expandable proof trees, bidirectional selection & semantic scroll sync, inline diagnostic squiggles, InfoTree semantic highlighting, `vscode-lean4`-aligned Unicode backslash input, standalone single-file reader, and verified local invariants in `Invariants.lean`.
2. **Phase 2 (Bidirectional Vertical Slice, Stable `NodeId`, & Canonical Grammar):**
   - **2a — End-to-End Bidirectional Vertical Slice (First):** Before building a broad English grammar, validate the complete `English → IR → Lean → IR → English` loop on a minimal deterministic fragment (e.g., *"Let $x$ be a real number. Assume $x > 0$. Then $x^2 > 0$."*, plus the incomplete version omitting the assumption to exercise `MathIntent`/obligations, and bidirectional edits exercising `NodeId` reconciliation, `DocumentRevision`, and typed conflicts).
   - **2b — Reversible Canonical Grammar & `MathIntent`:** Introduce shared `@[distill_rule]` bidirectional grammar/vocabulary registrations, four-dimensional provenance/confirmation/verification/correspondence tracking, and machine-checked round-trip properties (statement preservation, proof validity, reasoning correspondence) for the deterministic canonical subset.
3. **Phase 3 (Source-Preserving Bidirectional Editing & Takeover):** Localized edits from either English or Lean, typed conflict surfacing (`Semantic`, `Interpretation`, `Synchronization`, `Verification`), and obligation filling in either language.
4. **Phase 4 (Optional AI Proposal Layer & Multi-File Projects):** Opt-in neuro-symbolic proposals strictly behind kernel verification and explicit author-intent confirmation, plus multi-file Lean project exploration and independently checkable Lean exports.
