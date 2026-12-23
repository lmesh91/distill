# Status of Lean → English and Mathlib

Branch `lmesh/scaling-mathlib`, 2026-12-23. Owns `lean/Distill/Informalize/`, the methods and `lean/mathlib/`. `lmesh/scaling` is merged up to a412cd9.

**Works**
- [gallery.md](gallery.md): 185 ordinary proofs from first courses, in Lean and in English as a reader sees them, all explained. `python3 gallery.py` writes it again. Read it after every change to the wording. The proofreader finds nothing in it. CI will check that when [ci.patch](ci.patch) is applied, which needs a token that may change workflows.
- Theorems are cited as a mathematician would: by name, by what they say (`distill fact`), or not at all (`distill obvious`), see `Core/Citations.lean` and `DistillMathlib/Citations.lean`.
- LaTeX for any term with a pattern: `distill latex (Real.sqrt x) "\\sqrt{#x}"`, see `DistillMathlib/Latex.lean`.
- Long facts are said once, then "by the choice of N₁" or "by assumption" (`Informalize/Origins.lean`).
- `obtain`, `rcases`, `rintro` (also with `rfl`), `cases`, `induction`, `match`, `by_cases`, `split` and the same in terms are read from the eliminator in the proof (`Informalize/Eliminations.lean`), so no tactic has code of its own. A theorem that uses itself is an induction.
- `by_contra`, `exfalso`, `absurd`, `contradiction`; `use`, `refine` and other proofs with holes; `subst`, `ext`, `funext`, `congr`. `rename_i`, `classical` and `clear` are not steps.
- What the last sentence said is not said again (`Informalize/Tidy.lean`).
- Reasons are true: a theorem is cited as it was used, a definition only if the step unfolds it, and a proof with a hole in it never counts as one.
- Methods, calculations and traces: `proof_method`, `Informalize/Calculate.lean`, `@[distill_trace]`.
- Lean's library: 2617 of 3068 theorems are explained, before 1817.

**Next**
- The survey of all of Mathlib has to be run again: coverage.md has the numbers from before methods, `rw` and cases. With 8 GB, it runs two files at a time.
- Calculations are not read back yet, nor some closing sentences: see [REQUESTS.md](REQUESTS.md).
- `split` with `<;>`, `induction … using`, `let` in terms, and helper lemmas of `congr`.
