# From steps to English

This file describes the two stages after [extraction](extraction.md), what happens when a step cannot be explained, and how to extend each part. The data types are described in [ir.md](ir.md).

## Plan

`planDecl` turns extracted steps into `PlannedStep`s. Most of them are a _move_: one of the few kinds of step that a proof is made of, listed in `Distill/Core/Moves.lean`. English sentences are read as the same moves.

| Move        | Lean that produces it                                   | English                                                        |
| ----------- | ------------------------------------------------------- | -------------------------------------------------------------- |
| `introduce` | `intro x hx`, `fun x hx => …`                           | "Let x ∈ A." / "Suppose that P."                               |
| `claim`     | `have h : P := e`, `exact e`                            | "Because P and Q, we have that R by the definition of subset." |
| `reduce`    | `apply e` with one goal left                            | "It suffices to show that P."                                  |
| `prove`     | a compound proof term                                   | "We show that P." with the parts as indented steps             |
| `split`     | `ext`, `constructor`, `apply e` with several goals left | "We show both inclusions."                                     |
| `cases`     | `rcases`, `by_cases`                                    | "Since P ∨ Q, we consider two cases."                          |
| `case`      | one branch of those                                     | "Case x ∈ A holds for some x." with its steps, indented        |
| `omit`      | `sorry`                                                 | "Proof omitted."                                               |

`apply` and `done` ("Applying this to x gives P.", "We are done.") are only read from English so far.

The other actions are `branch`, the steps for one of several goals; `english`, a sentence that is already English; and `opaque`, anything else, which is shown as Lean (see [Fallback](#fallback)).

**The move is chosen from the proof term and the change in goals, never from the tactic's name or printed text.** `intro x hx` and `fun x hx =>` read the same because they build the same term, and `intro ⟨hp, hq⟩` is not mistaken for a plain introduction.

**A plan holds expressions, not text.** Every formula in it is a `Formula`: a Lean expression and what is in scope there. So the plan can compare, combine or take apart what a step says, and a renderer can decide how to put it. `Tests.PlanKeepsExpressions` fails if anything in the module prints a formula.

A few steps are then combined or paired:

- `intro x` followed by `intro hx`, where `hx : x ∈ A`, becomes one "Let x ∈ A."
- A branch of `rcases` is described by what it introduces: the facts, and the objects they are about.
- Branches are paired with goals by goal ID, so `swap`, `case` and nesting do not mix them up.
- A step that uses an unproved fact is marked with the step it depends on.

### Reasons

Reasons are read from the proof term too:

- **Facts** are the local hypotheses the term uses, named by their statement.
- **Theorems** are cited by their `@[distill_name]` ("by extensionality"). Without one, a theorem is cited by what it says about the objects of the proof, if that is short and not the claim itself, and otherwise by its Lean name. What Lean found by instance resolution is not cited.
- **Definitions** are cited when no theorem is and the step works by unfolding one that is registered: the proof no longer type-checks if that definition cannot be unfolded.

## Render

`Move.say` holds the words for every move. It fills the slots of a sentence, as in `say "It suffices to show that {goal}{by}."`, with phrases that have two versions: the text shown to the reader, with hovers, and the same words as Distill source. This is where formulas are printed.

`renderPlannedStep` then turns a planned step into an `InteractiveStep` with:

- `text`, the sentence with hover data on its definitions, theorems, facts and variables;
- `englishSource?`, the sentence as Distill source;
- `leanSource?`, the same step in Lean;
- an ID that depends on its place in the proof, and a hash used to match it up again after an edit.

`renderStatement` and `renderNonProofDecl` do the same for statements and for definitions. Formulas are turned into LaTeX by `exprToLatex` in `Distill.Core.Registry`, from the registered notation.

`Symbols.collectSymbols` finds what each symbol in a formula refers to. Overloaded notation is resolved through its instance, so `⊆` between sets means `Distill.Set.Subset` and not the `HasSubset` class.

### Speed

Translating a proof takes about as long as building it, however long the proof is. Three rules keep it that way, and [benchmark.md](benchmark.md) checks the result:

- **Start from what a step uses, never from everything in scope.** `Distill/Core/Context.lean` finds the variables that a formula mentions, so a step costs the same at the end of a long proof as at the start.
- **Look names up, never go through all of them.** The registry is indexed by phrase, by declaration and by notation, so the size of the library does not matter.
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

A proof about something that Distill has no words for still has a structure that it has words for: what is supposed, which cases there are, what follows from what. Each part is said by itself, so only the names stay as they are in Lean ("Because Linked w x y, we have that w.mark x by Linked.left_marked").

If there are no words for a step itself, the facts and theorems in its proof say what it rests on, and its goals say what is left:

> By Int.subNatNat_elim, it suffices to show that P and Q.

That is true of every proof, whatever tactic made it (`usesOf`). Only a step that uses nothing that could be said is shown as Lean, and one that uses the theorem itself, since it would be circular without the induction that it stands for. Nothing is ever guessed:

> This step is proved in Lean (by exact); no English explanation is available. Goal before: 0 + (m + 1) = m + 1 (closed).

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

A library can do all of this without changing Distill. The set library, `Distill/Library/Sets.lean`, is built this way.

| Attribute                                                       | Goes on                     | Effect                                                  |
| --------------------------------------------------------------- | --------------------------- | ------------------------------------------------------- |
| `@[distill_name subset]`                                        | definition, type or theorem | its English name, for reading and writing               |
| `@[distill_unfold HasSubset.Subset]`                            | definition                  | the notation that stands for it                         |
| `@[distill_ext]`                                                | theorem                     | splits a goal, like set extensionality                  |
| `@[distill_notation "⊞"]`, `@[distill_latex "#1 \\boxplus #2"]` | definition                  | its symbol and LaTeX                                    |
| `@[distill_step_render myTactic]`                               | `StepRenderFn`              | the English for a tactic that would otherwise be opaque |

Two definitions can have the same English name, as "bounded" might for sets and for functions. Distill then picks the one that fits the types in the sentence, and prefers a definition of the file itself over an imported one. If several fit, it says so and does not guess.

`StepRenderFn` gets the goals of the step as `Formula`s, and returns a `Phrase`, usually made with `say`.

### Another way to say something

A new sentence for an existing move takes one line, in Distill or in a library:

```lean
wording Move.claim "Owing to {facts}, one has {claim} [{reason}] {notes}"
```

`(a|b)` is a choice, `[a]` can be left out, and `~` allows adverbs such as "clearly". `Distill/English/Wording.lean` explains the notation and lists the slots, and `Wordings.lean` has all of Distill's own. The sentence then works everywhere that the move does: in indented proofs, after "Similarly,", in Code view and in recovery after a mistake. `lean/Tests/NewWordings.lean` tests this from outside Distill.

### A new kind of sentence

A sentence that is not one of the moves needs its own syntax and code:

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
- `MovesRoundTrip`: every sentence that `Move.say` writes is read back as the same move.
- `SharedNames`: two libraries that use the same English name.
- `NoHiddenReasoning`: every constant a proof uses is cited or shown as a detail.
- `RecordedLeanSuite`: the Lean generated for English proofs compiles.
- `CaseSplitsSuite` and `UnfinishedProofs`: case analysis, and proofs that stop early.

`npm run test:views` checks the same thing in the browser: whenever the English is verified, the Lean in Code view has to verify by itself.
