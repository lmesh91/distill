# Bidirectional Distill Architecture

This document records the architectural direction, established contracts, and implementation decisions guiding Distill's bidirectional English↔Lean system, under [`CONSTITUTION.md`](../../CONSTITUTION.md) and [`SPECIFICATION.md`](SPECIFICATION.md).

---

## 1. Core Architectural Direction: Evolving Presentation IR

Distill's central design keeps three layers distinct:

> **Authored English / Lean ↔ Shared Mathematical Representation ↔ Lean Elaboration & Kernel-Verified Evidence**

Distill evolves the existing `Presentation IR` (`PresentedDecl`, `ProofStep`, `Block`, `Branch`, `Claim`, `MathObject`, `Reason`, `StepOrigin`, `Evidence`) into the shared mathematical representation rather than building a duplicate mathematical AST from scratch, paired with dedicated authored/unresolved bidirectional projections (`Distill.Bidirectional.IR`):

- **Shared Mathematical Representation (`Presentation IR` + `Distill.Bidirectional.IR`):** Captures scoped declarations, hierarchical proof steps, semantic references, dependencies, obligations (`gap`), and non-destructive detail expansions (`expansion?`). Editable mathematical documents additionally model incomplete declarations, ambiguous notation, prose without formal counterparts, multiple candidate interpretations, unresolved references, persistent `NodeId`s across edits, and orthogonal `Origin` / `InterpretationStatus` / `VerificationStatus` / `CorrespondenceStatus` via explicit algebraic types (`MathIntent`, `ClaimStatus`, `DocumentRevision`, `Conflict`).
- **Formal Evidence Layer (`ProofIR` + `InfoTree` + `Verify` + Kernel):** Remains distinct from mathematical reasoning. `ProofIR` records Lean-specific tactic execution, goal graphs, hypothesis lineage, and automation evidence; `Distill.Informalizer.verify` checks presentation agreement against `ProofIR`; Lean's kernel (and `distill-verifier`) remains the sole authority for formal soundness.
- **Contextual Elaboration:** Distill relies on Lean 4's existing elaboration, type inference, name resolution, and kernel verification rather than reimplementing a standalone type system.
- **Non-Destructive Presentation:** Normalization passes and detail-level folding/expansion MUST preserve access to underlying mathematical steps (`expansion?`), formal evidence (`Evidence`), and many-to-many source correspondence (`StepOrigin` / `leanSpans`).
- **Deterministic Core First (No AI Proposal Layer):** Core representation, flexible natural-English canonical grammar, contextual formalization, Concept DSL, and interactive inspection are strictly deterministic. An optional AI proposal layer is intentionally deferred; if added later, it remains strictly behind kernel-verification and author-intent confirmation gates.

---

## 2. Codebase Map

| Component                           | Location                                                                                                              | Role                                                                                                                                                                                                                                                                                                                                         |
| ----------------------------------- | --------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `ProofIR` & `Extract`               | `lean/Distill/Informalizer/IR/Proof.lean`, `Extract/`                                                                 | Formal evidence, tactic nodes, `SyntaxOrigin` spans, goal graph, and automation evidence.                                                                                                                                                                                                                                                    |
| `Presentation IR`                   | `lean/Distill/Informalizer/IR/Presentation.lean`                                                                      | Mathematical steps, hierarchy, `expansion?`, `StepOrigin`, and `Evidence`.                                                                                                                                                                                                                                                                   |
| **Concept DSL**                     | `lean/Distill/Informalizer/Concept.lean`                                                                              | Unified Lean + English concept syntax (`distill_concept`, `distill_citation`, `distill_noun`) stored in persistent environment extension `distillConceptExt`. Automatically feeds rendering, hover definitions, and English-to-Lean phrase normalization while keeping `@[distill_translator]` / `@[distill_recognizer]` for advanced cases. |
| **Document Extractor**              | `lean/Distill/Informalizer/Document.lean`                                                                             | Extracts `def`/`abbrev`, `structure`, `inductive`, `axiom`, `distill_concept` commands, and top-level comments (`/-! ... -/` as `Passage`, `/- ... -/` and `-- ...` as `Note`) in source order so Lean files read like a mathematical textbook.                                                                                              |
| **Bidirectional IR**                | `lean/Distill/Bidirectional/IR.lean`                                                                                  | Stable `NodeId`, `DocumentRevision`, orthogonal `ClaimStatus`, `MathIntent` (`unelaborated`/`resolved`/`ambiguous`/`unresolved`/`failed`), `Conflict`, `detectSyncConflict`, and `reconcileNodeIds`.                                                                                                                                         |
| **Canonical Grammar**               | `lean/Distill/Bidirectional/Grammar.lean`                                                                             | Multi-notation math normalizer (`normalizeMathExpr` for LaTeX, Unicode, ASCII, English, and registered `ConceptSpec` phrases), flexible natural-English step parser (`parseEnglishStep`), and declaration composer (`composeLeanDecl`).                                                                                                      |
| **Contextual Formalizer**           | `lean/Distill/Bidirectional/Formalize.lean`                                                                           | Goal-aware `formalizeEnglishStep` (scoped to demo set-theory levels + general intro/have/exact/ext/cases/split/rfl/gap), context-aware autocomplete `suggestEnglishSteps`, and localized `spliceLeanStep`.                                                                                                                                   |
| **Formal Invariants**               | `lean/Distill/Bidirectional/Invariants.lean`                                                                          | Machine-checked Lean proofs (zero `sorryAx`) constraining `ClaimStatus.isFullyTrusted`, `MathIntent`, `detectSyncConflict`, and JSON codecs.                                                                                                                                                                                                 |
| **Structured & Bidirectional RPCs** | `lean/Distill/Translate.lean`                                                                                         | `Distill.inspect`, `Distill.goalAt`, `Distill.resolveAtom`, `Distill.expandStep`, plus `Distill.applyEnglishStep`, `Distill.suggestEnglishStepsRpc`, and `Distill.composeEnglishDecl`.                                                                                                                                                       |
| **Project Explorer API**            | `src/routes/api/lean/project/+server.ts`                                                                              | Safe `.lean` directory tree & file reader for the repository's `lean/` project, paired with client-side local folder browsing (`webkitdirectory`).                                                                                                                                                                                           |
| **Frontend Authoring UX**           | `src/lib/components/EnglishTypewriter.svelte`, `EnglishComposer.svelte`, `ProjectExplorer.svelte`, `ProofView.svelte` | Sandbox-only NNG-inspired English proof typewriter (live plain-English goal, context-aware autocomplete, quick-move chips, math symbols, disambiguation picker), English declaration composer, inline step edit/delete, textbook rendering, and collapsible Project Explorer.                                                                |

---

## 3. Established Architectural Contracts

1. **Versioned Document & Bidirectional RPC (`schemaVersion: 1`):**
   - `Distill.inspect` returns textbook-ordered declarations (`Passage`, `Note`, `Definition`, `Structure`, `Inductive`, `Axiom`, `Concept`, `Theorem`, `Lemma`, `Example`), recursive proof hierarchy (`InteractiveStep`), deterministic structural path IDs (`makeDocumentId`), many-to-many 0-based `leanSpans`, `VerificationSummary`, `semanticTokens`, and compatibility `lines`.
   - `Distill.goalAt`, `Distill.resolveAtom`, and `Distill.expandStep` resolve proof contexts, definition/structure/inductive/axiom hover metadata, and step expansions on demand.
   - `Distill.applyEnglishStep`, `Distill.suggestEnglishStepsRpc`, and `Distill.composeEnglishDecl` drive deterministic English→Lean authoring with localized source splicing and honest ambiguity/gap handling.
2. **Identity Separation (`NodeId` vs. `StructuralPath` vs. `ElaborationId`):**
   - `makeDocumentId` produces deterministic `StructuralPath` identifiers within a declaration (injectivity proved in `Distill.Informalizer.Invariants`).
   - `Distill.Bidirectional.IR.reconcileNodeIds` preserves persistent `NodeId` identities across edits independently of ephemeral Lean `MVarId`/`FVarId`s.
3. **Unified Concept Syntax (`distill_concept`) with Generalization:**
   - Common Distill metadata is authored with `distill_concept <ident> where ...`, `distill_citation`, and `distill_noun`, unifying Lean + English metadata into one object that renders in the English textbook view and automatically populates hover cards and expression translation.
   - Standard Lean `def`, `structure`, `inductive`, and `axiom` declarations automatically produce structured hover cards without requiring any Distill annotation, minimizing the annotation burden on existing Lean projects.
   - `@[distill_translator]` and `@[distill_recognizer]` remain supported for technical/custom translation logic.
4. **Honest Verification & Partiality (Verified Local Invariants):**
   - `Distill.Informalizer.Invariants` and `Distill.Bidirectional.Invariants` formally prove that `sorry`, `gap`, unconfirmed interpretations, ambiguous/unresolved/failed `MathIntent`s, and failed proofs are never reported as verified/trusted.
5. **Surface Separation (Levels vs. Sandbox) & Submission Isolation:**
   - Curriculum levels (`/app/levels/[slug]`) strictly allow **Lean editing only** (`editableEnglish = false`), keeping level practice focused on learning Lean.
   - The standalone sandbox (`/app/lean`) enables **bidirectional English editing** (`editableEnglish = true`) and **full Lean project exploration**.
   - `POST /api/submissions`, `distill-verifier`, Bubblewrap isolation, `checkLevelCitations`, and scoring remain completely decoupled from interactive RPC state.

---

## 4. Architectural Decision Records (ADRs)

### ADR-01: Evolve `Presentation IR` alongside `Distill.Bidirectional.IR`

- **Decision:** Keep `Presentation IR` as the core mathematical proof representation while adding explicit algebraic types (`MathIntent`, `ClaimStatus`, `NodeId`, `DocumentRevision`, `Conflict`) in `Distill.Bidirectional.IR` for authored, incomplete, and ambiguous states.

### ADR-02: Split `Distill.inspect` from on-demand `resolveAtom` / `goalAt` / `expandStep`

- **Decision:** Keep `Distill.inspect` lean and fetch hover details, cursor goals, step expansions, and English autocomplete suggestions on demand with version guards.

### ADR-03: Natural Number Game–Inspired English Typewriter for Sandbox Authoring

- **Decision:** Provide an inline English proof typewriter docked inside the active proof declaration in `/app/lean`, featuring a live plain-English goal strip, context-aware autocomplete dropdown, one-click quick-move chips, a math symbol strip, flexible natural-English rephrasings, and an inline disambiguation picker when multiple formal interpretations exist.
- **Rationale:** Users with zero Lean or Distill syntax knowledge can discover valid mathematical moves immediately from the live goal and autocomplete suggestions, while still typing natural sentences freely and seeing immediate Lean kernel verification.

### ADR-04: Dedicated `distill_concept` DSL + Automatic Hover Extraction

- **Decision:** Introduce `distill_concept`, `distill_citation`, and `distill_noun` commands backed by a persistent environment extension (`distillConceptExt`), and auto-extract fields/constructors/bodies for `structure`, `inductive`, `def`, and `axiom` declarations.
- **Rationale:** Keeps common Distill metadata readable in both Lean and English views while allowing existing Lean projects to work out of the box with minimal custom annotations.
