# Bidirectional Distill Specification

**Status:** Normative baseline for the bidirectional Distill architecture.
**Governing authority:** [`CONSTITUTION.md`](../../CONSTITUTION.md). In any conflict, the Constitution controls.

Key words `MUST`, `MUST NOT`, `SHOULD`, and `MAY` are used as in RFC 2119.

---

## 1. Mathematical Representations: Intent vs. Verified Evidence

Distill MUST maintain a strict separation between three distinct layers of mathematical state:

1. **Authored Surface (Intent):** User-authored English prose/math and/or user-authored Lean source, together with user-selected disambiguations. This layer records what the author *meant to write* and MUST be preserved verbatim across round trips.
2. **Semantic Proof Representation (Shared IR):** A language-independent mathematical graph (`PresentedDecl` / future `ProofGraph`) representing declarations, object introductions, claims, justifications, branches, calculations, and explicit partiality nodes. Expressions inside the IR MUST carry elaborated Lean `Expr` terms when elaborated, or explicit unelaborated/ambiguous wrappers when not yet elaborated.
3. **Formal Evidence (Kernel Authority):** Lean 4 kernel-checked proof terms, `InfoTree` snapshots, metavariable assignments (`Evidence`), axiom dependency closures, and `Distill.Informalizer.verify` results.

### Invariants

- **I-1.1 (Kernel Authority):** Only Lean's kernel (and `verify` checking equivalence against Lean's elaborated proof) MAY establish formal validity. Frontend heuristics, English parsers, and AI models MUST NOT emit `verified` status.
- **I-1.2 (Intent ≠ Verification):** A `verified` proof establishes that the *formalized interpretation* is valid in Lean. It MUST NOT be presented as proof that the formalization matches the author's informal intent; user confirmation or explicit authorial binding is tracked separately (`intentStatus: authored | confirmed | proposed | disputed`).
- **I-1.3 (Transitive Axiom & Obligation Soundness):** A declaration MUST NOT be marked `verified` if:
  - `statementVerified = false` or `proofVerified = false`, OR
  - any unresolved goal (`gap`) or `sorry`/`admit` exists in the proof, OR
  - its transitive dependency closure includes disallowed axioms (checked by `Verifier.lean` for submissions and surfaced via `VerificationSummary` in interactive inspection).
- **I-1.4 (IR-Originating Semantic References):** Every interactive reference in English/LaTeX (definition, theorem, tactic, hypothesis, variable) MUST originate from `Presentation IR`, `ProofIR`, `InfoTree`, or Lean's `Environment` during rendering—NEVER from regex/string matching over already-rendered prose.

---

## 2. Semantic Identity, Source Correspondence, and Revision Management

### Persistent Document IDs vs. Ephemeral Elaboration IDs

Lean allocates fresh `MVarId` and `FVarId` values on every elaboration. Therefore:

- **I-2.1 (ID Separation):** The document protocol MUST distinguish:
  - **Persistent Document IDs (`DocumentId`):** Deterministic structural identifiers scoped to a declaration and tree path (e.g., `decl:<declName>/step:<path>` or `decl:<declName>/branch:<idx>/step:<path>`), stable across non-structural edits and re-elaborations.
  - **Ephemeral Elaboration IDs:** Per-snapshot Lean `MVarId`, `FVarId`, and `ProofIR` node indices, valid ONLY for the exact `docVersion` that produced them.
- **I-2.2 (Path Injectivity):** Within a declaration, distinct tree paths MUST map to distinct `DocumentId`s. (Formally verified in Lean: `Distill.Informalizer.Invariants.documentId_injective`.)
- **I-2.3 (Many-to-Many Source Correspondence):** The protocol MUST NOT assume a 1-to-1 mapping between Lean lines, tactics, and English sentences. Every `InteractiveStep` carries `leanSpans : Array SourceSpan` (0-based `{ startLine, startChar, endLine, endChar }`), `originRelation : direct | partOf | consolidated | inferred | synthesized`, and `nodeIds : Array Nat`.
- **I-2.4 (Revision Monotonicity & Anti-Stale Guard):** Every RPC response and client state update MUST be tagged with or bound to the LSP document `version` (`docVersion`). Responses for `requestedVersion < currentVersion` MUST be discarded by the client and MUST NEVER overwrite newer state or display stale proof contexts as current.

---

## 3. Source-Preserving Bidirectional Synchronization

When English authoring is added on top of this foundation:

- **I-3.1 (Non-Destructive Round Trips):** Editing a step in one language MUST localize re-generation/re-elaboration to the affected declaration or subtree. Unmodified authored English and unmodified Lean formatting/comments outside the edited region MUST be preserved.
- **I-3.2 (Canonical Round-Trip Equivalence):** For any canonical proof node $P$ in the supported deterministic fragment:
  $$\text{elaborate}(\text{render}_{\text{Lean}}(\text{parse}_{\text{En}}(\text{render}_{\text{En}}(P)))) \equiv_{\text{Lean}} P$$
  where $\equiv_{\text{Lean}}$ denotes kernel definitional or provable equivalence of the statement and validity of the proof term under the same axiom policy.
- **I-3.3 (Explicit Disagreement):** If authored English and authored Lean diverge (e.g., an edit in Lean invalidates a manually edited English phrase, or vice versa), Distill MUST surface a structured `Disagreement` / `Conflict` state rather than silently overwriting either side.
- **I-3.4 (Bidirectional Selection & Semantic Scroll Alignment):** Selecting or hovering a node in either language MUST highlight all mapped regions in the other via `leanSpans` / `DocumentId`. Scroll synchronization MUST use the live semantic alignment map so expanding or collapsing proof subtrees preserves correspondence.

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

## 7. Trust Boundaries (Lean, Application, and Optional AI)

| Component | Trust Level | Permitted Responsibilities | Prohibited Actions |
| --- | --- | --- | --- |
| **Lean 4 Kernel & `distill-verifier`** | **Trusted (Formal Authority)** | Type-checking, elaboration, `InfoTree` generation, `verify`, axiom/command auditing | N/A (TCB) |
| **Distill Lean RPC (`Distill.Translate`)** | **Trusted-for-Presentation (Kernel-Checked)** | Structured document inspection, on-demand atom/goal/expansion queries | Marking unverified/sorry/gapped proofs as `verified`; running arbitrary untrusted IO |
| **Relay & SvelteKit Backend** | **Application Boundary** | Auth (Clerk), DB persistence, sandboxed submission execution, level-theorem lookup | Accepting client-supplied verification verdicts or bypassing Bubblewrap/`distill-verifier` |
| **Frontend UI** | **Untrusted Presentation** | Editing, hover popovers, tree expansion, synced scrolling, Unicode input, caching | Fabricating verification status, inferring semantic links by regex over rendered prose |
| **Optional AI / LLM Components (Future)** | **Untrusted Proposal Engine** | Proposing formalizations, tactic fills, disambiguations, or prose drafts | Bypassing Lean elaboration/`verify`, silently changing authorial intent, or blocking deterministic core workflows |

---

## 8. Enforcement Matrix

| Invariant(s) | Type-System Enforcement | Formal Lean Proof (`Invariants.lean`) | Runtime Validation | Automated Tests |
| --- | --- | --- | --- | --- |
| **I-1.1, I-1.3, I-5.2** (Honest verification; no `verified` with sorry/gaps/failure) | Closed `VerificationStatus` ADT | `VerificationSummary.verified_implies_sound` | `verify` gate in `Pipeline.lean`; `distill-verifier` in submissions | `Tests.Informalization.Interactivity`, `src/lib/server/verification.test.ts` |
| **I-1.4** (IR-originating atoms & markup preservation) | `Text.atom : AtomInfo → Text → Text` | `Text.toMarkup_atom`, `AtomKind.json_roundtrip` | JSON schema serialization in `Text.lean` | `Tests.Informalization.Interactivity`, `tests/lib/richText/parse.test.ts` |
| **I-2.1, I-2.2** (Stable `DocumentId` injectivity) | Separate `DocumentId` vs. `MVarId`/`FVarId` | `DocumentId.ofPath_injective` | Deterministic path construction in `Translate.lean` | `Tests.Informalization.Interactivity` |
| **I-2.3, I-2.4** (Many-to-many spans & anti-stale version guard) | `leanSpans : SourceSpan[]`, `docVersion : number` | — | Version check in `connectLean` (`requestedVersion !== version`) | `src/lib/lean/client.test.ts` |
| **I-4.1, I-4.3** (Honest partiality on incomplete/error/unsupported proofs) | `GapCause`, `.gap`, `.untranslated` | `VerificationSummary.gap_never_verified` | Graceful fallback in `informalizeTree` & `inspectTrees` | `Tests.Informalization.Interactivity`, `Tests.Informalization.EdgeCases` |
| **I-5.3** (Submission & sandbox integrity) | Server-only `VerificationConfig` | — | Bubblewrap + `distill-verifier` + `checkLevelCitations` | `npm run test:submissions`, `npm run test:levels` |
| **I-6.1, I-6.3** (Extensibility & standard Lean export) | `@[distill_recognizer]`, `@[distill_translator]` | — | Pure `.lean` source in editor & exports | `Tests.Informalization.Extensibility`, `Tests.Extraction.Extensibility` |
