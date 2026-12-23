# Status of Lean → English and Mathlib

Branch `lmesh/scaling-mathlib`, 2026-12-22. Owns `lean/Distill/Informalize/`, the methods and `lean/mathlib/`.

**Works**
- `lean/mathlib/`: names for ten areas, `explain in` for tests, and a survey of 2,608 Mathlib files ([coverage.md](coverage.md)).
- Reasons are true: a theorem is cited as it was used or by name, a definition only if the step needs to unfold it, and nothing that Lean found by instance resolution. Theorems made by `@[to_additive]` get their own proof.
- Methods, in both directions: `proof_method "arithmetic" := omega`. A tactic with a name is explained as a claim, a derived fact or "it suffices to show", with the facts it used, also inside a term. `rfl` too. Mathlib's are in `DistillMathlib/Methods.lean`.
- A proof that is a term with tactics inside is explained as a whole. Before, only the tactics were shown.
- `rw` and `calc` are calculations: "We have a * c = b * c (since a = b) = c * b (by Nat.mul_comm)." For a proposition, "Since a = b, it suffices to show that …". Read from the proof term (`Informalize/Calculate.lean`).
- A step by automation can be opened: the rewrites of `simp`, the bounds that `omega` derived, what `linarith` added up, the sum of products that `ring` compared, and else the theorems used. Long ones are shortened, and say so. A library adds its own with `@[distill_trace tactic]` (`Informalize/Trace.lean`). About 7 ms for a step.

- Every variable has one readable name in a proof, without `✝`. The text says "Let α be a lattice." and titles keep their namespace.
- A step that cannot be rendered is shown as Lean. Before, it took the whole document with it. Printing has a time limit.

**Next**
- The survey now gives each file the library's methods as well as names. The numbers in coverage.md before this are too low, since they counted every `simp` and `rfl` as unexplained.
- `obtain` and `refine` leave most of the unexplained steps. Lambdas and `match` in terms come after them.

No more concept names until nouns and adjectives land. What we need from the core is in [REQUESTS.md](REQUESTS.md).
