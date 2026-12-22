# Status of Lean → English and Mathlib

Branch `lmesh/scaling-mathlib`, 2026-12-22. Owns `lean/Distill/Informalize/`, the methods and `lean/mathlib/`.

**Works**
- `lean/mathlib/`: names for ten areas, `explain in` for tests, and a survey of 2,608 Mathlib files ([coverage.md](coverage.md)).
- Reasons are true: a theorem is cited as it was used or by name, a definition only if the step needs to unfold it, and nothing that Lean found by instance resolution. Theorems made by `@[to_additive]` get their own proof.

**Next**, in this order
1. Methods: `proof_method "arithmetic" := omega`, and `rfl`. Finish `lmesh/scaling-methods-wip`.
2. Readable traces for simp, omega, linarith, ring and norm_num.
3. `rw`, `calc` and `simp` as chains of equalities.
4. Inaccessible names (`✝`), titles with apostrophes, types and instances.

No more concept names until nouns and adjectives land. What we need from the core is in [REQUESTS.md](REQUESTS.md).
