# Distill Agent Guidelines

All contributors and autonomous agents working in this repository **MUST** read and follow [`CONSTITUTION.md`](CONSTITUTION.md).

The Constitution takes precedence over implementation plans, architectural preferences, benchmark targets, and any instructions in this file. When requirements conflict, preserve mathematical integrity and authorial intent, expose the limitation honestly, and seek maintainer resolution rather than silently weakening guarantees.

## Required reading before making changes

1. [`CONSTITUTION.md`](CONSTITUTION.md) — Governing mission, principles, and development governance.
2. [`docs/bidirectional/SPECIFICATION.md`](docs/bidirectional/SPECIFICATION.md) — Normative invariants, trust boundaries, and enforcement mechanisms for the bidirectional Distill architecture.
3. [`docs/bidirectional/ARCHITECTURE.md`](docs/bidirectional/ARCHITECTURE.md) — Concrete module layout, RPC contract, and phased roadmap.
4. [`docs/informalization/README.md`](docs/informalization/README.md) — Current Lean informalization pipeline (`Extract → Present → Normalize → Verify → Render`).
5. [`docs/api/README.md`](docs/api/README.md) — Auth, submission verification, sandboxing, and level theorem citation policies.

## Core invariants (non-negotiable)

- **Lean's kernel is the authority on formal correctness.** Never mark a proof verified if it contains `sorry`, unresolved goals/gaps, errors, or disallowed axioms (including transitive dependencies). Keep kernel verification, authorial confirmation (`interpretation`), provenance (`origin`), and source `correspondence` as independent dimensions that never substitute for one another.
- **Do not weaken verification or tests.** Never relax `#guard_msgs`, formal proofs in `Distill.Informalizer.Invariants`, submission checks, or evaluation benchmarks merely to make an implementation pass. Keep `Invariants.lean` constraining production functions directly.
- **Semantic references come from Lean's IR, not string heuristics.** Hover metadata, definition links, theorem citations, semantic tokens, and source spans must originate from `InfoTree`, `ProofIR`, `Presentation IR`, and Lean's `Environment` / `MetaM`.
- **Separate `NodeId`, `StructuralPath`, and `ElaborationId`.** Never expose ephemeral Lean `MVarId`/`FVarId` elaboration identifiers as stable document keys, and do not treat Phase 1 `StructuralPath` IDs (`makeDocumentId`) as long-term persistent identities across structural edits.
- **Preserve honest partiality.** Incomplete proofs, errors, and unsupported constructs must still produce useful partial output without fabricating steps or showing stale revision data as current.
- **Deterministic core first.** Core representation, translation, verification, and interactive inspection must work without an LLM.

## Repository layout

- `lean/` — Lean 4.36.0 package (`Distill`, `distill-verifier`, `Tests`).
  - `lean/Distill/Informalizer/` — Extraction, Proof IR, Presentation IR, Normalization, Verification, Rendering, and formal `Invariants.lean`.
  - `lean/Distill/Translate.lean` — LSP RPC methods (`Distill.inspect`, `Distill.goalAt`, `Distill.resolveAtom`, `Distill.expandStep`, and legacy `Distill.translate`).
- `relay/` — Local WebSocket-to-`lake serve` LSP/RPC relay (`relay/server.ts`).
- `src/` — SvelteKit frontend and server routes.
  - `src/lib/lean/` — Lean LSP/RPC client, CodeMirror language/Unicode/diagnostic/semantic-highlight extensions.
  - `src/lib/components/` — Shared interactive proof UI (`LeanEditor`, `ProofView`, `ProofContext`, `AtomHover`, `RichText`, `LevelLayout`).
  - `src/routes/app/levels/[slug]/` — Curriculum level workspace.
  - `src/routes/app/lean/` — Standalone single-file Lean proof reader & sandbox.
- `docs/` — Architecture, bidirectional specifications, informalizer docs, API docs, design system.

## Verification commands

Run all relevant checks before concluding a change:

```bash
# Lean build, formal invariants, and test suite
cd lean && lake test

# TypeScript / Node unit tests
npm run test

# SvelteKit & Relay type checking
npm run check

# Production build
npm run build

# Formatting and linting
npm run lint
```
