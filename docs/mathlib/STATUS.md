# Status of Lean → English and Mathlib

Branch `lmesh/scaling-mathlib`, 2026-12-22. Owns `lean/Distill/Informalize/`, the methods and `lean/mathlib/`.

**Works**
- `lean/mathlib/`: names for ten areas, `explain in` for tests, and a survey of 2,608 Mathlib files ([coverage.md](coverage.md)).
- Reasons are true: a theorem is cited as it was used or by name, a definition only if the step needs to unfold it, and nothing that Lean found by instance resolution. Theorems made by `@[to_additive]` get their own proof.

- Methods, in both directions: `proof_method "arithmetic" := omega`. A tactic with a name is explained as a claim, a derived fact or "it suffices to show", with the facts it used, also inside a term. `rfl` too. Mathlib's are in `DistillMathlib/Methods.lean`.
- A proof that is a term with tactics inside is explained as a whole. Before, only the tactics were shown.

`lmesh/scaling-methods-wip` is merged here and can be deleted.

**Next**, in this order
2. Readable traces for simp, omega, linarith, ring and norm_num.
3. `rw`, `calc` and `simp` as chains of equalities.
4. Inaccessible names (`✝`), titles with apostrophes, types and instances.

No more concept names until nouns and adjectives land. What we need from the core is in [REQUESTS.md](REQUESTS.md).
