# From steps to English

This file describes the two stages after [extraction](extraction.md), what happens when a step cannot be explained, and how to extend each part. The data types are described in [ir.md](ir.md).

## Plan

`planDecl` turns extracted steps into `PlannedStep`s. Each has an _action_:

| Action            | Lean that produces it                                   | English                                                           |
| ----------------- | ------------------------------------------------------- | ----------------------------------------------------------------- |
| `introduce`       | `intro x hx`, `fun x hx => …`                           | "Let x ∈ A." / "Suppose that P."                                  |
| `derive`          | `have h : P := e`                                       | "Because P and Q, we have that R by the definition of subset."    |
| `conclude`        | `exact e`                                               | "Since P and Q, R by the definition of intersection."             |
| `reduce`          | `apply e` with one goal left                            | "It suffices to show that P."                                     |
| `splitGoal`       | `ext`, `constructor`, `apply e` with several goals left | "We show both inclusions."                                        |
| `goalStep`        | a compound proof term                                   | "We show that P." with the parts as indented steps                |
| `branchContainer` | `·`, `case`                                             | "Case x ∈ A holds for some x." with that branch's steps, indented |
| `gap`             | `sorry`                                                 | "Proof omitted."                                                  |
| `englishRaw`      | an English sentence                                     | the sentence as it was written                                    |
| `opaqueStep`      | anything else                                           | the Lean itself (see [Fallback](#fallback))                       |

**The action is chosen from the proof term and the change in goals, never from the tactic's name or printed text.** `intro x hx` and `fun x hx =>` read the same because they build the same term, and `intro ⟨hp, hq⟩` is not mistaken for a plain introduction.

A few steps are then combined or paired:

- `intro x` followed by `intro hx`, where `hx : x ∈ A`, becomes one "Let x ∈ A."
- A branch of `rcases` is described by what it introduces: the facts, and the objects they are about.
- Branches are paired with goals by goal ID, so `swap`, `case` and nesting do not mix them up.
- A step that uses an unproved fact is marked with the step it depends on.

### Reasons

Reasons are read from the proof term too:

- **Facts** are the local hypotheses the term uses, named by their statement.
- **Theorems** are cited by their `@[distill_name]` ("by extensionality") or, without one, by their statement.
- **Definitions** are cited when no theorem is and the step works by unfolding one that is registered.

## Render

`renderPlannedStep` turns a planned step into an `InteractiveStep` with:

- `text`, the sentence with hover data on its definitions, theorems, facts and variables;
- `englishSource?`, the sentence as Distill source;
- `leanSource?`, the same step in Lean;
- an ID that depends on its place in the proof, and a hash used to match it up again after an edit.

`renderStatement` and `renderNonProofDecl` do the same for statements and for definitions. Formulas are turned into LaTeX by `exprToLatex` in `Distill.Core.Registry`, from the registered notation.

`Symbols.collectSymbols` finds what each symbol in a formula refers to. Overloaded notation is resolved through its instance, so `⊆` between sets means `Distill.Set.Subset` and not the `HasSubset` class.

### Speed

Translating a proof takes about as long as building it, however long the proof is. Two rules keep it that way, and [benchmark.md](benchmark.md) checks the result:

- **Start from what a step uses, never from everything in scope.** `Distill/Core/Context.lean` finds the variables that a formula mentions, so a step costs the same at the end of a long proof as at the start.
- **Print a formula once.** `Distill/Core/RenderCache.lean` keeps printed formulas for the length of one inspection.

## Example

```lean
theorem demo {α : Type} (A B C : Set α) (hAB : A ⊆ B) : A ∩ C ⊆ B ∩ C := by
  intro x hx
  have hB : x ∈ B := hAB x hx.left
  exact ⟨hB, hx.right⟩
```

becomes

```
distill theorem demo
  Let A, B, and C be sets.
  Suppose that A ⊆ B.
  Then A ∩ C ⊆ B ∩ C.
proof
  Let x ∈ A ∩ C.
  Because A ⊆ B and x ∈ A ∩ C, we have that x ∈ B by the definition of subset.
  We show that x ∈ B ∩ C.
    Because x ∈ A ∩ C, we have that x ∈ C by the definition of intersection.
    Since x ∈ B and x ∈ C, x ∈ B ∩ C by the definition of intersection.
```

The last step is one `exact` in Lean. Its proof term contains a second fact worth stating, so it is shown as a step that can be expanded.

## Fallback

A step that cannot be explained is shown as Lean, never guessed at:

> This step is proved in Lean (by simp_all); no English explanation is available. Goal before: q ∧ p (closed).

This is what happens with automation (`simp`, `omega`, `grind`), `rfl`, induction, `obtain` outside a case split, and splits that English cannot restate. The rest of the proof is still translated.

## Verification

A translation is not trusted by itself. Each declaration has a `VerificationSummary`, built by `VerificationSummary.fromCheck`:

| Status       | When                                                          |
| ------------ | ------------------------------------------------------------- |
| `error`      | Lean reported an error in the declaration                     |
| `unverified` | it depends on a disallowed axiom                              |
| `partial`    | it has `sorry`, open goals, or a citation that was not needed |
| `verified`   | none of the above                                             |

`Distill.Core.Invariants` proves in Lean that `sorry`, open goals or a disallowed axiom always rule out `verified`.

## Extending

A library can do all of this without changing Distill. The set library, `Distill/Definitions/Sets.lean`, is built this way.

| Attribute                                                       | Goes on                     | Effect                                                  |
| --------------------------------------------------------------- | --------------------------- | ------------------------------------------------------- |
| `@[distill_name subset]`                                        | definition, type or theorem | its English name, for reading and writing               |
| `@[distill_unfold HasSubset.Subset]`                            | definition                  | the notation that stands for it                         |
| `@[distill_ext]`                                                | theorem                     | splits a goal, like set extensionality                  |
| `@[distill_notation "⊞"]`, `@[distill_latex "#1 \\boxplus #2"]` | definition                  | its symbol and LaTeX                                    |
| `@[distill_step_render myTactic]`                               | `StepRenderFn`              | the English for a tactic that would otherwise be opaque |

New English sentences are added the same way:

| Attribute                              | Goes on             | Effect                                          |
| -------------------------------------- | ------------------- | ----------------------------------------------- |
| `@[distill_clause mySyntax]`           | `ClauseElab`        | what a new sentence does                        |
| `@[distill_indented_section mySyntax]` | `IndentedBlockElab` | what a new sentence with an indented proof does |
| `@[distill_section_extract myWrapper]` | `SectionExtractFn`  | how that section is written in Lean             |

`Distill/English/CaseSplits.lean` is a complete example. `lean/Tests/ToyConstruct.lean` is a minimal one, and `lean/Tests/DomainExtensibility.lean` adds a new subject (functions) using only attributes.

## Testing

Run `lake test` in `lean/`. A panic fails the run. The suites closest to the informalizer:

- `DemoLevels`: every demo level in English, and back again.
- `Regression`: one check per bug that was fixed.
- `NoHiddenReasoning`: every constant a proof uses is cited or shown as a detail.
- `RecordedLeanSuite`: the Lean generated for English proofs compiles.
- `CaseSplitsSuite` and `UnfinishedProofs`: case analysis, and proofs that stop early.

`npm run test:views` checks the same thing in the browser: whenever the English is verified, the Lean in Code view has to verify by itself.
