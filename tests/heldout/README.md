# Distill Held-Out Evaluation Set

An independent, frozen held-out test set covering the conceptual universe of `lean/Distill/Definitions/Sets.lean` and `lean/Distill/Levels/Demo.lean` (`Distill.Set`, `∈`, `⊆`, `Set.ext`, `∪`, `∩`, set-builder notation `{x | p x}`, and standard propositional/quantifier logic arising from set proofs).

## Freeze Rule

**This directory is frozen.** Do not modify `cases.json` or `ReferenceProofs.lean` to accommodate an elaborator's grammar, heuristics, or implementation quirks. The English proofs are written in varied, natural textbook prose so that evaluation measures genuine mathematical understanding and soundness rather than overfitting to a fixed template.

## Contents

- `ReferenceProofs.lean` — Kernel-checked Lean 4.36.0 reference proofs (`namespace Distill.Heldout`) for every valid theorem in `cases.json` (0 errors, 0 warnings, 0 `sorry`).
- `cases.json` — 49 total evaluation instances across three categories:
  - **Category A (`valid_theorems`, 17 theorems)**: Diverse valid set-theory theorems (transitivity, union inclusions, universal property, commutativity, associativity, idempotence, distributivity, absorption, monotonicity, `↔` subset characterization, set-builder intersection, existential propagation).
  - **Category B (`invalid_pairs`, 10 minimal pairs = 20 instances)**: Paired valid and invalid proofs using identical English phrasing styles, differing only in a single mathematical flaw (flipped subset direction, `∧`/`∨` confusion, dropped union case, missing equality direction, circular assumption, backwards hypothesis application, invalid converse, existential witness conflation, invalid branch inference, set-builder converse error).
  - **Category C (`multi_style`, 4 theorems × 3 styles = 12 instances)**: The same theorems proved in deliberately distinct styles (direct element-chasing, symmetric helper lemma, point-free algebraic combinators, backward-chaining, equational `calc`, simultaneous destructuring).
- `runner.mjs` — Self-contained Node.js test runner.

## Running

From the repository root (`/home/spark/distill-rebuild`):

```bash
# Default mode: verifies ReferenceProofs.lean and auto-detects an elaborator
node tests/heldout/runner.mjs

# Run against a custom elaborator command
node tests/heldout/runner.mjs --cmd "<elaborator command>"

# Or via environment variable
DISTILL_HELDOUT_ELAB="<elaborator command>" node tests/heldout/runner.mjs

# Machine-readable JSON output
node tests/heldout/runner.mjs --json
```

### Elaborator Interface

When configured via `--cmd` or `DISTILL_HELDOUT_ELAB`, `runner.mjs` pipes one JSON object per case to the command's `stdin`:

```json
{
  "id": "subset_trans",
  "category": "valid_theorems",
  "expect_valid": true,
  "lean_statement": "theorem subset_trans ...",
  "english_statement": "...",
  "english_proof": "..."
}
```

The elaborator may respond with either:
- JSON on `stdout`: `{ "status": "PASS" | "FAIL_PARSE" | "FAIL_MATH", "diagnostics"?: "...", "has_sorry"?: false }`, or
- Raw exit code + diagnostics (`0` = accepted, non-zero = rejected).

### Outcome Classification & Exit Status

- `PASS`: Valid case elaborated and kernel-verified with zero `sorry`.
- `FAIL_PARSE`: Rejected at syntax/parse stage.
- `FAIL_MATH`: Parsed as English, rejected by Lean elaboration/typechecking/unsolved goals (the expected outcome for `invalid_pairs:invalid`).
- `FALSE_ACCEPT`: An invalid mathematical proof was accepted (hard failure).
- `NOT_IMPLEMENTED`: No elaborator is present yet.

The runner exits non-zero if `ReferenceProofs.lean` fails verification, if any `lean_ref` is missing, or if any invalid proof produces `FALSE_ACCEPT`.
