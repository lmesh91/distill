# Bidirectional Distill Specification

**Status:** Normative baseline for the bidirectional Distill architecture.
**Governing authority:** [`CONSTITUTION.md`](../../CONSTITUTION.md). In any conflict, the Constitution controls.

Key words `MUST`, `MUST NOT`, `SHOULD`, and `MAY` are used as in RFC 2119.

---

## 1. Mathematical Representations: Intent vs. Verified Evidence

Distill MUST maintain a strict separation between three distinct layers of mathematical state:

1. **Authored Surface (Intent):** User-authored English prose/math and/or user-authored Lean source, together with user-selected disambiguations. This layer records what the author *meant to write* and MUST be preserved verbatim across round trips.
2. **Semantic Proof Representation (Shared IR):** A language-independent mathematical representation (`PresentedDecl` / evolved `Presentation IR`) capturing declarations, object introductions, claims, justifications, branches, calculations, explicit partiality nodes, and unresolved or ambiguous mathematical intentions.
3. **Formal Evidence (Kernel-Checked Artifacts):** Lean 4 kernel-checked proof terms, axiom dependency closures, and `distill-verifier` audit results, supported by elaborator-produced `InfoTree` snapshots, `ProofIR` metavariable assignments (`Evidence`), and `Distill.Informalizer.verify` agreement checks.

### Unresolved and Ambiguous Mathematical Intentions

An editable mathematical document routinely contains statements whose formal interpretation is incomplete or context-dependent (for example, *"Since $f$ is continuous, the preimage is open"* before the topologies, preimage, or definition of continuity are fixed). Distill MUST preserve the author's original statement even when no unique Lean elaboration exists.

Unresolved and ambiguous expressions MUST be modeled with an explicit algebraic representation rather than an overloaded `Option Expr`:

```text
MathIntent
  ├── surface: AuthoredText
  ├── scope: MathematicalContext
  ├── candidates: List SemanticInterpretation
  ├── selected?: SemanticInterpretation
  └── elaboration:
        Unresolved
      | Ambiguous
      | Elaborated(LeanExpr)
      | Rejected(Diagnostics)
```

This representation separates the author's mathematical intention from any specific formal interpretation and supports layered English→Lean resolution: deterministic canonical grammar first, contextual Lean elaboration second, and optional AI-proposed interpretations afterward behind the same confirmation and kernel-verification gates.

### Invariants

- **I-1.1 (Kernel Authority):** Only Lean's kernel (and `distill-verifier` auditing transitive axiom closures and disallowed commands) MAY establish formal soundness. Lean's elaborator, `InfoTree` extraction, `Distill.Informalizer.verify`, frontend heuristics, English parsers, and AI models MUST NOT bypass kernel acceptance or emit `verified` without kernel-checked evidence.
- **I-1.2 (Independent Provenance, Confirmation, Verification, and Correspondence):** Kernel verification, authorial confirmation, and source correspondence are independent properties that MUST NOT substitute for one another. For any mathematical claim or step, the IR MUST track four orthogonal dimensions:
  - `origin`: `UserAuthored | AIProposed | Imported | Synthesized` (where the statement originated)
  - `interpretation`: `Confirmed | Unconfirmed | Disputed` (whether the formal interpretation matches the author's intent)
  - `verification`: `Verified | Partial | Unverified | Failed` (whether Lean's kernel verified the formalized claim/proof)
  - `correspondence`: `Verified | Unknown | Disputed` (whether alignment to the original authored source has been established)
  A claim with `origin = AIProposed`, `interpretation = Unconfirmed`, `verification = Verified`, `correspondence = Unknown` has a valid Lean proof, but Distill MUST NOT present it as confirmed authorial intent.
- **I-1.3 (Transitive Axiom & Obligation Soundness):** A declaration MUST NOT be marked `verified` if:
  - `statementVerified = false` or `proofVerified = false`, OR
  - any unresolved goal (`gap`) or `sorry`/`admit` exists in the proof, OR
  - its transitive dependency closure includes disallowed axioms (checked by `Verifier.lean` for submissions and surfaced via `VerificationSummary` in interactive inspection).
- **I-1.4 (IR-Originating Semantic References):** Every interactive reference in English/LaTeX (definition, theorem, hypothesis, variable) MUST originate from `Presentation IR`, `ProofIR`, `InfoTree`, or Lean's `Environment` during rendering—NEVER from regex or string-prefix heuristics over rendered prose or identifier names.

---

## 2. Semantic Identity, Source Correspondence, and Revision Management

### Three-Way Identity Separation

Lean allocates fresh `MVarId` and `FVarId` values on every elaboration, and tree-index paths shift whenever a sibling step is inserted or deleted. Therefore:

- **I-2.1 (ID Separation):** The document protocol MUST distinguish three separate identities with distinct lifetimes:

| Identity | Purpose | Lifetime |
| --- | --- | --- |
| **`NodeId`** | Stable semantic identity for a document node (Phase 2+) | Across structural and non-structural edits (maintained via edit reconciliation) |
| **`StructuralPath`** | Locating a node in the current tree (e.g., `decl:Foo/s:0/b:1/s:2`) | Current tree structure only (Phase 1 `makeDocumentId`; shifts on step insertion/deletion) |
| **`ElaborationId`** | Lean `MVarId`, `FVarId`, and `ProofIR` node indices | Current elaboration snapshot only |

  Phase 1 uses deterministic `StructuralPath` IDs (`makeDocumentId`) for read-oriented interactive inspection, where they remain stable across non-structural edits and re-elaborations. `StructuralPath` MUST NOT be treated as a long-term persistent identity across structural edits; Phase 2 MUST introduce stable `NodeId` anchors reconciled across edits so authored English steps survive insertions, deletions, and Lean regeneration.
- **I-2.2 (Structural Path Injectivity):** Within a declaration, distinct tree paths MUST map to distinct `StructuralPath` strings produced by `makeDocumentId`. (Formally verified in Lean: `Distill.Informalizer.makeDocumentId_injective` and `Distill.Informalizer.StepPathSeg.encode_injective`.)
- **I-2.3 (Many-to-Many Source Correspondence):** The protocol MUST NOT assume a 1-to-1 mapping between Lean lines, tactics, and English sentences. Every `InteractiveStep` carries `leanSpans : Array RpcSpan` (0-based `{ startLine, startChar, endLine, endChar }`), `originRelation : direct | partOf | consolidated | inferred | synthesized`, and `nodeIds : Array Nat`.
- **I-2.4 (Shared Revision Model & Anti-Stale Guard):**
  - **Phase 1 (Anti-Stale RPC Guard):** Every RPC response and client state update MUST be bound to the LSP document `version` (`docVersion`). Responses for `requestedVersion < currentVersion` MUST be discarded by the client and MUST NEVER overwrite newer state or display stale proof contexts as current.
  - **Phase 2+ (Bidirectional Revision Tracking):** Because LSP `docVersion` tracks only a single buffer's monotonic edits and is insufficient for bidirectional synchronization, editable bidirectional documents MUST track a composite revision vector:
    ```text
    DocumentRevision
      ├── revisionId
      ├── authoredEnglishRevision
      ├── authoredLeanRevision
      ├── semanticRevision
      └── elaborationRevision
    ```

---

## 3. Source-Preserving Bidirectional Synchronization

When English authoring is added on top of this foundation:

- **I-3.1 (Non-Destructive Round Trips):** Editing a step in one language MUST localize re-generation/re-elaboration to the affected declaration or subtree. Unmodified authored English and unmodified Lean formatting/comments outside the edited region MUST be preserved.
- **I-3.2 (Statement Preservation, Proof Validity, and Reasoning Correspondence):** Round-trip faithfulness is NOT a single equivalence relation. Distill MUST distinguish three separate properties:
  1. **Statement preservation:** The regenerated Lean expresses the same mathematical proposition under the same definitions and assumptions. The specification MUST distinguish **definitional equality** from **theorem-mediated logical equivalence** (`P ↔ Q`): arbitrary propositions MUST NOT be treated as interchangeable merely because Lean can prove their equivalence, as that would silently erase meaningful differences in assumptions, definitions, or mathematical presentation.
  2. **Proof validity:** Lean's kernel accepts the regenerated proof term under the same axiom policy.
  3. **Reasoning correspondence:** The regenerated proof preserves the mathematical argument represented by the original semantic proof structure (for example, an author's proof by induction MUST NOT silently collapse into a single library theorem call that discards the authored reasoning).

  Formally proved round-trip guarantees are claimed **only** for the deterministic canonical subset where Distill establishes them in Lean; outside that subset, Distill MUST report verification and correspondence status honestly without overclaiming equivalence.
- **I-3.3 (Explicit Conflict Taxonomy):** If authored English, authored Lean, and formal elaboration diverge, Distill MUST surface a typed conflict state rather than silently overwriting either side. Conflicts MUST be classified into four distinct categories with distinct resolution flows:
  1. **Semantic conflict:** The English and Lean representations express incompatible mathematical claims.
  2. **Interpretation conflict:** An English statement admits multiple candidate formalizations and the user has not selected one (`MathIntent.elaboration = Ambiguous`).
  3. **Synchronization conflict:** Both authored English and authored Lean were edited since their last shared `DocumentRevision`.
  4. **Verification failure:** The formal interpretation is unambiguous, but Lean cannot verify the proposed proof (`MathIntent.elaboration = Rejected` or tactic/kernel failure).
- **I-3.4 (Bidirectional Selection & Semantic Scroll Alignment):** Selecting or hovering a node in either language MUST highlight all mapped regions in the other via `leanSpans` and node identifiers. Scroll synchronization MUST use the live semantic alignment map so expanding or collapsing proof subtrees preserves correspondence.

---

## 4. Partial Mathematics and Proof Obligations

- **I-4.1 (First-Class Partiality):** Incomplete proofs (`sorry`, unfinished tactics, elaboration errors, unsupported tactics/constructs) are valid document states. The pipeline MUST return partial translations, valid surrounding steps, and honest `gap` / `untranslated` nodes rather than failing the whole document.
- **I-4.2 (No Fabricated Reasoning):** When a step is untranslated or a proof search fails, Distill MUST state what is unsupported or unresolved and MUST NEVER fabricate intermediate reasoning or present failed search as mathematical disproof.
- **I-4.3 (Explicit Obligation Tracking):** Every open goal (`gap`) MUST record its `cause` (`unfinished | sorry | error`), target proposition (Lean + English where available), and local context so the user can inspect or take over in either language.

---

## 5. Translation Agreement and Verification

- **I-5.1 (Mandatory Verification Gate):** `Distill.Informalizer.Pipeline.informalize` MUST verify every normalized presentation via `Distill.Informalizer.verify` before rendering English. A normalization pass that fails verification MUST be skipped; a presentation that fails verification MUST fall back to `renderStatementOnly` or `renderQuoted`.
- **I-5.2 (Honest Verification Reporting):** `DocumentInspection` MUST expose per-declaration `VerificationSummary` (`status`, `statementVerified`, `proofVerified`, `hasSorry`, `hasGaps`, `skippedPasses`) so the UI never presents an unverified or partial proof as fully verified.
- **I-5.3 (Submission Verification Isolation):** Existing server-side submission verification (`POST /api/submissions`, `distill-verifier`, Bubblewrap sandbox, `checkLevelCitations`, disallowed-command checks, and scoring) MUST remain independent of interactive RPC state and MUST NOT be weakened.

---

## 6. Reversible Mathematical Grammar and Extensibility

- **I-6.1 (Composable Extension Points):** Domain concepts (sets, topology, algebra, analysis, etc.) MUST be registered through composable attributes (`@[distill_recognizer]`, `@[distill_translator]`, and future bidirectional `@[distill_rule]`) without modifying core pipeline modules.
- **I-6.2 (Shared Bidirectional Rules):** Where practical, a single declarative rule SHOULD specify both Lean→English rendering and canonical English→Lean parsing/elaboration (including precedence, notation, concept definition, and citation form).
- **I-6.3 (Standard Lean Compatibility):** Every Distill document MUST remain exportable as an ordinary, independently checkable Lean 4 file without requiring proprietary runtime hooks to verify its theorems.

---

## 7. Trust Boundaries (Kernel, Elaboration, Application, and Optional AI)

| Component | Trust Level | Permitted Responsibilities | Prohibited Actions |
| --- | --- | --- | --- |
| **Lean 4 Kernel & `distill-verifier`** | **Trusted Computing Base (Formal Authority)** | Kernel type-checking of proof terms, transitive axiom-closure auditing, disallowed-command auditing | N/A (TCB) |
| **Lean 4 Elaborator, `InfoTree`, & `Distill.Informalizer.verify`** | **Elaboration & Extraction Layer (Kernel-Checked)** | Term/tactic elaboration, `InfoTree` generation, `ProofIR` extraction, presentation-to-`ProofIR` agreement checks | Claiming formal soundness without kernel acceptance of the resulting term |
| **Distill Lean RPC (`Distill.Translate`)** | **Presentation Projection Layer** | Structured document inspection, on-demand atom/goal/expansion queries | Marking unverified/sorry/gapped proofs as `verified`; running arbitrary untrusted IO |
| **Relay & SvelteKit Backend** | **Application Boundary** | Auth (Clerk), DB persistence, sandboxed submission execution, level-theorem lookup | Accepting client-supplied verification verdicts or bypassing Bubblewrap/`distill-verifier` |
| **Frontend UI** | **Untrusted Presentation** | Editing, hover popovers, tree expansion, synced scrolling, Unicode input, caching | Fabricating verification status, inferring semantic links by regex over rendered prose |
| **Optional AI / LLM Components (Future)** | **Untrusted Proposal Engine** | Proposing formalizations, tactic fills, disambiguations, or prose drafts | Bypassing Lean elaboration/kernel checks, silently changing authorial intent, or blocking deterministic core workflows |

---

## 8. Enforcement Matrix

The theorems in `lean/Distill/Informalizer/Invariants.lean` are **machine-checked local invariants** directly constraining production functions (`VerificationSummary.fromCheck`, `blockHasGapsAndSorry`, `Text.leaves`/`Text.toMarkup`, `sourceSpanToRpc`, `StepPathSeg.encode`/`makeDocumentId`, and JSON codecs). They guarantee those specific boundary properties with zero `sorryAx`, and are complemented by runtime gates and end-to-end integration tests—they do **not** claim a mechanized end-to-end soundness proof of the entire informalizer or UI.

| Invariant(s) | Type-System Enforcement | Verified Local Invariants (`Invariants.lean`) | Runtime Validation | Automated Tests |
| --- | --- | --- | --- | --- |
| **I-1.1, I-1.3, I-5.2** (Honest verification; no `verified` with sorry/gaps/failure) | Closed `VerificationStatus` ADT | `VerificationSummary.fromCheck_verified_iff`, `VerificationSummary.verified_implies_sound`, `VerificationSummary.sorry_never_verified`, `VerificationSummary.gap_never_verified`, `VerificationSummary.unverified_stmt_is_error`, `VerificationSummary.unverified_proof_never_verified`, `blockHasGapsAndSorry_step_gap`, `blockHasGapsAndSorry_step_sorry`, `fromCheck_block_with_gap_never_verified` | `verify` gate in `Pipeline.lean`; `distill-verifier` in submissions | `Tests.Informalization.Interactivity`, `src/lib/server/verification.test.ts` |
| **I-1.4** (IR-originating atoms & markup preservation) | `Text.atom : AtomInfo → Text → Text` | `Text.leaves_atom`, `Text.toMarkup_atom`, `AtomKind.json_roundtrip`, `VerificationStatus.json_roundtrip` | JSON schema serialization in `Text.lean`; `Meta.isProp` in `extractSemanticTokens` | `Tests.Informalization.Interactivity`, `tests/lib/richText/parse.test.ts` |
| **I-2.1, I-2.2** (Structural path injectivity within a declaration) | Separate `StepPathSeg` / `makeDocumentId` vs. `MVarId`/`FVarId` | `StepPathSeg.encode_no_slash`, `StepPathSeg.encode_injective`, `makeDocumentId_injective` | Deterministic path construction in `Render.lean` & `Translate.lean` | `Tests.Informalization.Interactivity` |
| **I-2.3, I-2.4** (Many-to-many spans & anti-stale version guard) | `leanSpans : RpcSpan[]`, `docVersion : number` | `sourceSpanToRpc_line_mono` | Version check in `connectLean` (`requestedVersion !== version`) | `src/lib/lean/client.test.ts` |
| **I-4.1, I-4.3** (Honest partiality on incomplete/error/unsupported proofs) | `GapCause`, `.gap`, `.untranslated` | `blockHasGapsAndSorry_step_gap`, `fromCheck_block_with_gap_never_verified` | Graceful fallback in `informalizeTree` & `inspectTrees` | `Tests.Informalization.Interactivity`, `Tests.Informalization.EdgeCases` |
| **I-5.3** (Submission & sandbox integrity) | Server-only `VerificationConfig` | — | Bubblewrap + `distill-verifier` + `checkLevelCitations` | `npm run test:submissions`, `npm run test:levels` |
| **I-6.1, I-6.3** (Extensibility & standard Lean export) | `@[distill_recognizer]`, `@[distill_translator]` | — | Pure `.lean` source in editor & exports | `Tests.Informalization.Extensibility`, `Tests.Extraction.Extensibility` |
