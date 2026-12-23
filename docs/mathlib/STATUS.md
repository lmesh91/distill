# Status of Lean → English and Mathlib

Branch `lmesh/scaling-mathlib`, 2026-12-22. Owns `lean/Distill/Informalize/`, the methods and `lean/mathlib/`. `lmesh/scaling` is merged up to 0c779fd.

**Works**
- [gallery.md](gallery.md): thirty ordinary proofs in Lean and in English, all explained in full. `python3 gallery.py` writes it again. Read it after every change to the wording.
- `obtain`, `rcases`, `rintro` (also with `rfl`), `cases`, `induction`, `match`, `by_cases`, `split` and the same in terms are read from the eliminator in the proof (`Informalize/Eliminations.lean`), so no tactic has code of its own. A theorem that uses itself is an induction.
- `by_contra`, `exfalso`, `absurd`, `contradiction`; `use`, `refine` and other proofs with holes; `subst`, `ext`, `funext`, `congr`. `rename_i`, `classical` and `clear` are not steps.
- What the last sentence said is not said again (`Informalize/Tidy.lean`).
- Reasons are true: a theorem is cited as it was used, a definition only if the step unfolds it, and a proof with a hole in it never counts as one.
- Methods, calculations and traces: `proof_method`, `Informalize/Calculate.lean`, `@[distill_trace]`.
- Lean's library: 2608 of 3068 theorems are explained, before 1817.

**Next**
- The survey of all of Mathlib has to be run again: coverage.md has the numbers from before methods, `rw` and cases. With 8 GB, it runs two files at a time.
- Calculations are not read back yet, nor some closing sentences: see [REQUESTS.md](REQUESTS.md).
- `split` with `<;>`, `induction … using`, `let` in terms, and helper lemmas of `congr`.
