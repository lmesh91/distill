# Bidirectional Distill — Pipeline Architecture & Responsibility Boundary

## Overview

Bidirectional Distill enforces **one authoritative semantic pipeline**: all mathematical parsing, formula elaboration, discourse/anaphora resolution, proof-step synthesis, and kernel verification live in Lean (`lean/Distill/`). The frontend (`src/`) is strictly responsible for editing, MathLive typesetting, document revision & undo/redo history, correspondence/provenance tracking, and presentation.

```text
User Input (English + MathLive LaTeX)
   │
   ▼
Frontend Layer (src/)
   ├─ MathLive / Prose editing & typesetting
   ├─ DocumentRevision + NodeId + CorrespondenceMap + Undo/Redo
   ├─ Presentation & jargon-free English-only UI
   └─ RPC Client (client.ts) ──► Distill.composeEnglishDecl / Distill.applyEnglishStep
                                        │
                                        ▼
Authoritative Lean Semantic Layer (lean/Distill/)
   ├─ Bidirectional/Formula.lean    (typed Formula AST, Pratt parser, alpha-eq, capture-avoiding subst)
   ├─ Bidirectional/Discourse.lean  (clause segmentation, discourse/anaphora resolution, ambiguity detection)
   ├─ Bidirectional/Grammar.lean    (English declaration & step grammar over Formula/Discourse)
   ├─ Bidirectional/Formalize.lean  (goal-directed proof-term synthesis, ProofFrame stack, justification checks)
   ├─ Bidirectional/IR.lean         (MathIntent, ClaimStatus, ProvenanceRecord, Conflict)
   └─ Translate.lean                (authoritative RPC handlers + Lean 4 kernel elaboration/verification)
```

---

## Responsibility Boundary

### 1. Frontend Layer (`src/`)

| Module | Responsibility | Explicitly Prohibited |
| --- | --- | --- |
| `src/lib/components/MathTextInput.svelte`, `EnglishComposer.svelte`, `ProofView.svelte`, `ProofStepNode.svelte` | Rich English + MathLive formula editing, inline composer UI, correspondence status indicators, jargon-free ambiguity/error banners. | Parsing mathematical semantics or synthesizing Lean proof tactics. |
| `src/lib/lean/client.ts` | JSON-RPC / LSP transport to Lean (`Distill.inspect`, `Distill.goalAt`, `Distill.composeEnglishDecl`, `Distill.applyEnglishStep`, `Distill.suggestEnglishStepsRpc`), Lean `?`-suffixed `Option` field normalization, connection state (`isConnected`). | Altering or guessing semantic meaning when Lean returns an error or ambiguity. |
| `src/lib/lean/englishDocument.ts` | Pure document mutations (`insertBlockAtLine`, `deleteDeclRange`, `replaceDeclHeaderOrPassage`, `renameSymbolInDocument`, `insertStepAtLineWithCorrespondence`), stable `NodeId` allocation, monotonic `DocumentRevision`, `CorrespondenceMap` reconciliation, undo/redo history, `localStorage` persistence, `composeAuthoritativeDecl` RPC orchestrator, and `sanitizeNoticeForEnglishUi`. | Bypassing `Distill.composeEnglishDecl` when the Lean server is live. |
| `src/routes/app/lean/+page.svelte` | Wiring editor/composer actions through `composeAuthoritativeDecl` and `applyEnglishStep`, passing `nodeId` and `documentRevision`, storing returned `ProvenanceRecord`s, and surfacing `error`/`ambiguity` cleanly. | Calling `@internal` offline fallback composers directly. |

**Offline-Only Fallback Surface (`@internal` in `englishDocument.ts`):**
`normalizeMathToLean`, `rewriteBalancedSetDiff`, `composeEnglishDefinition`, and `composeEnglishStatement` are retained strictly as `@internal` offline syntax scaffolding used **only** when `composeAuthoritativeDecl` has no live Lean RPC connection (`rpc == null` or returns `null`). Whenever Lean is connected, `Distill.composeEnglishDecl` is called first and its result (including any `error`) is authoritative.

---

### 2. Authoritative Lean Semantic Layer (`lean/Distill/`)

| Module | Responsibility |
| --- | --- |
| `lean/Distill/Bidirectional/Formula.lean` | Typed `Formula` AST, Pratt parser with Lean operator precedence, capture-avoiding substitution, and alpha-equivalent definitional equality. |
| `lean/Distill/Bidirectional/Discourse.lean` | Multi-clause English discourse parsing, anaphora/pronoun resolution, and explicit ambiguity reporting when multiple referents compete. |
| `lean/Distill/Bidirectional/Grammar.lean` | Authoritative declaration composition (`composeLeanDeclRich`) and proof-step parsing using `Formula`, `Discourse`, and live `ConceptSpec` registrations. |
| `lean/Distill/Bidirectional/Formalize.lean` | Goal-directed intuitionistic proof-term synthesis (`findProofTerm`), multi-branch `SplitFrame`/`ProofFrame` state machine, and type-directed justification checking. |
| `lean/Distill/Translate.lean` | Authoritative LSP/RPC endpoints (`Distill.composeEnglishDecl`, `Distill.applyEnglishStep`, `Distill.inspect`, `Distill.goalAt`, `Distill.suggestEnglishStepsRpc`), provenance construction, and Lean 4 kernel verification. |

---

## Shared RPC Contract

### `Distill.composeEnglishDecl`
- **Params:** `{ kind: 'theorem' | 'lemma' | 'definition' | 'concept' | 'note' | 'passage', name: string, statement: string, extra?: string, params?: string, body?: string, isProp?: boolean, documentRevision?: number, nodeId?: string }`
  *(Note: `'passage'` is serialized on the wire as `'note'` to match Lean's `ComposedDeclKind`.)*
- **Result:** `{ leanCode: string, leanName?: string, error?: string, parsedFormula?: string, nodeId?: string, documentRevision?: number }`

### `Distill.applyEnglishStep`
- **Params:** `{ english: string, line: number, endLine?: number, character?: number, mode?: 'insert' | 'replace' | 'delete', selectedCandidateId?: string, nodeId?: string | number, documentRevision?: number, allowHoles?: boolean }`
- **Result:** `{ intent: MathIntent, leanSnippet: string | null, updatedLean: string | null, conflicts: Conflict[], detailSteps: string[], needsPermission: boolean, permissionPrompt: string | null, nodeId?: string, documentRevision?: number, provenance?: ProvenanceRecord, ambiguity?: string }`

---

## Correspondence & Provenance Lifecycle (`NodeId` + `DocumentRevision`)

1. **Stable Identity (`NodeId`):** Every authored declaration receives an opaque `decl_<n>` ID and every authored proof step receives an opaque `step_<n>` ID. Edits to an existing declaration or step reuse its `NodeId` when present.
2. **Monotonic Revisions (`DocumentRevision`):**
   - Every document mutation (`insertBlockAtLine`, `deleteDeclRange`, `replaceDeclHeaderOrPassage`, `renameSymbolInDocument`, `insertStepAtLineWithCorrespondence`, direct Lean edits) advances `documentRevision`.
   - `HistoryState.revision` monotonically increments across `pushHistory`, `undoHistory`, and `redoHistory`, while `HistoryState.present.documentRevision` and `HistoryState.present.correspondence` roll back and forward cleanly with each snapshot.
3. **Reconciliation Rules (`CorrespondenceMap`):**
   - **Nodes before an edit:** preserved untouched (same `NodeId`, `leanRange`, and `status`).
   - **Nodes intersecting a replaced range:** marked `'stale'` at the new `documentRevision`.
   - **Nodes intersecting a deleted range:** removed from `CorrespondenceMap`.
   - **Nodes downstream of a replacement/deletion/step-insertion:** `leanRange` shifted by `delta` and marked `'stale'` until Lean re-verifies them.
   - **Renamed symbols:** matching `declName` updated to the new identifier and affected nodes marked `'stale'`.
   - **Lean provenance:** `ProvenanceRecord` returned by `Distill.applyEnglishStep` updates the node's `leanRange`, `documentRevision`, `authoredSpan`, and verified/error/ambiguous `status`.
   - **Persistence:** `documentRevision` and `correspondence` round-trip through `saveDocumentToStorage` / `loadDocumentFromStorage` under `distill.sandbox.doc.v1`.
