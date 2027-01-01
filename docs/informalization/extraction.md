# Extracting steps from Lean

`Distill.Informalize.extractTree (tree : InfoTree) : IO (Array ExtractedDecl)` reads the declarations and proof steps of one elaborated command. It records what Lean did. Deciding what that means is left to [planning](pipeline.md#plan).

It only needs the `InfoTree`, so the same code serves the language server, the tests and the benchmark.

## Declarations

`theorem`, `lemma`, `example`, `def`, `structure`, `inductive`, `axiom` and `opaque` declarations are extracted, whether written in Lean or as `distill` declarations. Declarations that Lean generates (projections, instances, auxiliary definitions) are left out.

The header and body positions of a `distill` declaration come from a `DistillDeclMeta` note its elaborator leaves in the `InfoTree`. For a Lean declaration they come from Lean's own declaration ranges and the outermost `by`.

Notation is read from `notation` and `infix` commands and from typeclass instances. `instance : Inter (Set α) where inter := Set.Intersection` is how `∩` becomes attached to `Set.Intersection`.

## Steps

A step is one tactic the user wrote. The tree also holds the tactics a macro expands to, so extraction works by shape:

- **Containers** (`by`, tactic sequences, parentheses, `focus`) are looked through.
- **Branches** (`·`, `case`) become a step whose children are the steps inside.
- **`have … := by`** and indented English sections also keep their inner steps as children.
- Everything else is one step, and what is below it is not extracted again.

For each step, extraction keeps the goals and metavariable context before and after, and the proof term the step assigned to its goal. Assignments may still point to goals that are open afterwards. `expandStepMVar` fills in everything between, up to those goals, so that `intro ⟨hp, hq⟩` shows the `And` eliminator it really used.

A proof written as a term has no tactics. Its `ExtractedDecl` has no steps, and planning works from `proofTerm?`.

## English steps

English sentences are elaborated by Lean like any tactic. While one runs, it leaves notes in the `InfoTree` that extraction picks up:

| Note                     | Meaning                                                                          |
| ------------------------ | -------------------------------------------------------------------------------- |
| `RecordedLeanTactic`     | The Lean tactics that do the same thing. This is where the Lean view comes from  |
| `RecordedSectionWrapper` | How to wrap the children of an indented section (`·`, `have … := by`, or custom) |
| `InteractiveStep`        | A detail that was filled in automatically, shown when the step is expanded       |
| `AdmittedDependency`     | Earlier unproved facts that this step relies on                                  |
| `CitationWarning`        | A cited definition or fact was not needed                                        |

## Unfinished proofs and errors

- `sorry`, `admit` and `Proof omitted.` set `hasSorry` on the step and the declaration.
- Goals left open set `hasOpenGoals`.
- `endsUnfinished` means an English proof stopped with goals left, so its Lean version needs a final `sorry`.
- An `example` whose English proof is empty still gets a declaration, so that it is reported as unfinished.
- Axioms other than `propext`, `Classical.choice` and `Quot.sound` are listed in `disallowedAxioms`, also when only a cited theorem uses them.
