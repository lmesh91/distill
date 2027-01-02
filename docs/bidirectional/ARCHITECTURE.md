# Architecture of the two-way editor

Distill lets people write a proof in English, in Lean, or in both, and see it in either. This file explains how that works and why it was built this way. [SPECIFICATION.md](SPECIFICATION.md) has the rules it must keep.

## The idea

**There is one source text, and it is Lean.** English sentences are Lean syntax: `Let x ∈ A.` is parsed and elaborated by Lean like `intro x hx` is. A file can mix both.

```lean
distill theorem intersection is a subset
  Let A and B be sets.
  Then A ∩ B ⊆ A.
proof
  Let x ∈ A ∩ B.
  exact hxAB.left
```

A hypothesis introduced in English is named after what it says, so `x ∈ A ∩ B` is `hxAB`.

The Document view (English) and the Code view (Lean) are two ways of showing that text. Each step remembers which language it was written in, and is translated for the other view. Editing a step in one view changes that step's source and nothing else.

```mermaid
flowchart TB
    SRC[Source text, English and Lean] --> LS[Lean language server]
    LS -- diagnostics --> DOC
    LS -- Distill.inspect --> DOC[Block document in the browser]
    DOC -- English --> DV[Document view]
    DOC -- Lean --> CV[Code view]
    DV -- edit one step --> DOC
    CV -- edit one step --> DOC
    DOC -- serialize --> SRC
```

## English to Lean

Modules in `lean/Distill/English/`:

| Module                                 | Role                                                                                                                                                                                                                                                 |
| -------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Wording`                              | The `wording` command, which says that a form of sentence makes a certain move, and reading a sentence as a move                                                                                                                                     |
| `Wordings`                             | Every sentence that Distill can read, one per line                                                                                                                                                                                                   |
| `Syntax`                               | The parts of sentences, and how a proof is read. `distillProofBlock` first splits a proof into lines and blocks, then parses each as a Lean tactic or an English sentence. A line that is neither gets an error with the closest supported sentences |
| `PropElab`                             | Turns propositions such as "P and Q" into Lean                                                                                                                                                                                                       |
| `Statement`                            | `distill theorem`, `lemma`, `example`, `def`, `structure` and `inductive`                                                                                                                                                                            |
| `Construct`                            | How the code for a move is registered, and for sentences that extensions add                                                                                                                                                                         |
| `Tactics`                              | Runs the steps of a proof: sentences, remarks, indented blocks, and the check at the end                                                                                                                                                             |
| `Sentences`                            | A whole sentence: its opening, its main clause and the clauses after it                                                                                                                                                                              |
| `Openings`                             | "By definition, …", "Conversely, …", "Symmetric: …", and what is in parentheses after a clause                                                                                                                                                       |
| `Introductions`, `Suppositions`        | "Let n be an even integer" and "Suppose that P"                                                                                                                                                                                                      |
| `Claims`                               | Proves a claim, and lets it close the goal or become a fact                                                                                                                                                                                          |
| `Clauses`                              | What the moves do that show, reduce, split, apply or leave out a goal                                                                                                                                                                                |
| `Values`                               | "Take n = 2" and "Let c = a + b"                                                                                                                                                                                                                     |
| `Subjects`                             | What "it", "which", "both sides" and "the statement" are                                                                                                                                                                                             |
| `ForGranted`                           | What a sentence takes for granted, before it is read once more                                                                                                                                                                                       |
| `Otherwise`                            | "If P, then …. Otherwise, …"                                                                                                                                                                                                                         |
| `Functions`                            | "Define f : ℤ → ℤ by f(n) = n + 1"                                                                                                                                                                                                                   |
| `Polynomial`                           | Finds the number that a claim about odd or divisible numbers needs                                                                                                                                                                                   |
| `Splitting`, `KnownGoals`, `BlockEnds` | Splitting goals, closing those that the facts settle, and the end of a block or case                                                                                                                                                                 |
| `GoalTracking`, `HypothesisNames`      | What a step knows about the steps before it, and names such as `hxA`                                                                                                                                                                                 |
| `Recovery`                             | Going on after a mistake                                                                                                                                                                                                                             |
| `Routine`                              | The search for routine steps                                                                                                                                                                                                                         |
| `CaseSplits`                           | The moves for case analysis                                                                                                                                                                                                                          |
| `Automation`                           | Checks a claim against the reasons given                                                                                                                                                                                                             |

A sentence is first read as a `Move`, one of the few kinds of step in `Distill/Core/Moves.lean`, and what happens next depends only on the move. The informalizer explains Lean with the same moves, so the two directions cannot drift apart: `Tests.MovesRoundTrip` checks that everything one writes is read by the other as the same move.

A claim is checked in three steps: a direct match with a known fact, then the cited definition or theorem, then a small bounded search. If the search had to fill something in, it is recorded as a detail that can be expanded. A citation that was not needed gives a warning.

As a sentence runs, it records the Lean tactics that do the same thing. The Code view is built from those records. It is also checked as a Lean file of its own, separately from the source.

### Supported sentences

| Purpose                                | Example                                                                                                       |
| -------------------------------------- | ------------------------------------------------------------------------------------------------------------- |
| Introduce                              | `Let x ∈ A.` `Suppose that P.`                                                                                |
| Claim                                  | `Since P, Q by the definition of subset.` `Because P, we have that Q.` `Therefore, P.`                        |
| Use a theorem                          | `Applying <theorem> gives P.` `By extensionality, A = B.`                                                     |
| Reduce the goal                        | `It suffices to show that P.` `We show both inclusions.`                                                      |
| Prove a part, with an indented proof   | `We show that P.`                                                                                             |
| Cases, with an indented proof for each | `We consider two cases.` `Since P ∨ Q, we consider two cases.` `Case P holds.` `Case x ∈ A holds for some x.` |
| Leave out                              | `Proof omitted.`                                                                                              |
| Comment                                | `Remark: ...`                                                                                                 |
| Counterexample                         | `Take a = 2 and b = 6.` `The integer 3 is a counterexample.` `This fails for n = 2.`                          |
| The same to both sides                 | `Subtracting 3 from both sides gives x = 2.`                                                                  |
| The last subject                       | `Then n * n = 2 * k, which is even.` `Since n is not even, it is odd.`                                        |
| Otherwise                              | `If n = 0, then P n. Otherwise, n ≥ 1.` `If not, x ∈ B.`                                                      |
| Strong induction                       | `We proceed by strong induction on n. Suppose that P m for every m < n.`                                      |
| A part of what a definition says       | `Injective: Suppose f a = f b.` `To see that f is surjective, let y ∈ B.`                                     |
| Define a function                      | `Define f : ℤ → ℤ by f(n) = n + 1.`                                                                           |
| Objects without a name                 | `The sum of two odd integers is even.`                                                                        |
| Two objects, or the same again         | `Then their sum is even.` `Hence both are odd.` `The same holds for b.`                                       |
| A property as the reason               | `Since R a b, symmetry gives R b a.`                                                                          |

### What a writer leaves out

- **Routine steps** (`English/Routine.lean`): when nothing else proves a claim, Distill unfolds the definitions that it is about, takes apart what the facts say, tries the few objects that they mention, and closes each part with a tactic. The step shows a detail that says "by routine steps", and Code view shows the tactics that were found.
- **What a sentence takes for granted** (`ForGranted.lean`): "there is an x such that P" and "if P, then Q" are facts, and a writer goes on as if `x` had been chosen or `P` supposed. If a sentence is not understood or does not follow, it is read once more after that, and a detail says what was done. An implication opens a case only if its assumption is one of the cases of a known fact.
- **Which case it is** (`Otherwise.lean`): "If P, then …. Otherwise, …" splits the goal by `P`. What the first sentence says has to finish its case. If a sentence goes on with an object that only exists under `P`, the rest is about the case `P`, and the other case has to come later.
- **Terms that only algebra finds** (`Polynomial.lean`): that `a * b` is odd if `a` and `b` are needs a number, which is found by dividing a sum of products. Lean's tactics then show that it is right.
- **How far an assumption goes** (`underAssumption` in `Sentences.lean`): in "If P, then Q, so R", `R` can be said under `P`. The step is then the claim "if P, then R" with its proof.
- **The end of a proof**: that a counterexample is one, that the cases add up, or that the last claim says the goal in other words, is done at the end if it is routine, and only after a claim. It is a detail of the last step.
- **The same in other words**: "Suppose a and b are odd" can stand for "neither is even", if each follows from the other in a routine step.

### What the author has to be asked

Lean can find some theorem in almost any statement. These are not left to it:

- **Which numbers** (`askForNumbers` in `Statement.lean`): in "Then x ≥ 0", Lean takes a natural number. The statement is read once more with the type `SomeNumber` in the place of that choice, so whatever has this type was not determined by anything that the author wrote. Each object is judged by itself. The document is not verified until the author says what is meant.
- **Assumptions after the conclusion** are an error, with the other order as a quick fix.
- **A symbol without a meaning** in this file, such as `ℤ` without its notation, would stand for any type.

Whether two theorems say the same (`Core/SameTheorem.lean`) is decided by matching their objects one to one, each with one of the same type, and then comparing assumptions and conclusion. The survey and the tests for Mathlib use it.

Lean also takes `1 - 2` for the natural number 0. A linter looks at every sentence for arithmetic of numerals that rounds, unless its author has written a type.

### Known limits

- A sentence in English cannot stand inside a block of Lean, such as under `| zero =>`. It is kept, and reported as an error.

## Lean to English

See [the informalizer docs](../informalization/README.md).

## Talking to the browser

`relay/server.ts` connects the browser to `lake serve`, and the [desktop app](../desktop.md) starts a Lean server itself. On top of the usual language server messages, `lean/Distill/Translate.lean` adds:

| Method                | Returns                                                                                                   |
| --------------------- | --------------------------------------------------------------------------------------------------------- |
| `Distill.inspect`     | Every declaration and step in both languages, verification results, formulas, highlighting and hover data |
| `Distill.goalAt`      | The goals before and after a position, in both languages                                                  |
| `Distill.resolveAtom` | Full hover data for one definition or theorem                                                             |
| `Distill.expandStep`  | The details of one step                                                                                   |
| `Distill.convertStep` | One step in the other language, and what it replaces                                                      |
| `Distill.translate`   | English line by line. Kept for older callers                                                              |

Answers about an earlier version of the text are thrown away.

Lean keeps the last translation for the editor and translates only what an edit changed: see [large files](DESIGN.md#6-large-files). `lake exe distill` prints the same translation [on the command line](../command-line.md).

## In the browser

| Folder              | Role                                                                                                                                                                                            |
| ------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `src/lib/document/` | `reconcile.ts` builds the block document from an inspection, `project.ts` produces each view and applies edits, `serialize.ts` writes the source, and `status.ts` decides what the toolbar says |
| `src/lib/editor/`   | `editorState.ts` tracks loading, edits and undo. `livePreview.ts` draws the Document view. `hoverCard.ts` owns the hover card                                                                   |
| `src/lib/math/`     | LaTeX and the meaning of each symbol, as reported by Lean                                                                                                                                       |
| `src/lib/lean/`     | The language server client, diagnostics, highlighting and Unicode input                                                                                                                         |

### Levels of detail

Document view shows a proof as it was written, with marks that close a part of it or add an explanation. See [LEVELS.md](LEVELS.md).

### Pieces of text

One line can hold the end of a header, a whole proof, a comment and the next theorem. So a part of the document does not own lines. It owns a _piece_ of the source, cut at any character, and a piece knows whether it goes on in the line where the one above it ends (`pieces.ts`). The pieces one after the other are the source, byte for byte, and an edit only replaces the pieces of what it edits. Lean says where to cut: `headerSpan`, `bodySpan`, `stepStarts` (steps that can stand on a line of their own) and `comments`.

- If an edit changes what a piece followed, that piece gets a line of its own. If the edit only moves it, the lines that are aligned with it move, too.
- Another title changes the name in the header and nothing else, or adds `@[distill_name …]` if the name is used elsewhere.
- Code view shows Lean as it is written. An edit there has to give exactly the text that was typed. If it would not, the document starts again from that text.

`pieces.test.ts` checks this for random layouts, and `scripts/test-review-browser.py` in a real browser.

### What is verified

There are three results, and they are kept apart (`status.ts`):

- **The document**: every statement, proof and reason that the author wrote. This is the badge at the top, and it is the same in every view.
- **The generated Lean**: whether Lean accepts what Code view shows, by itself. It can, when a reason that the author gave is not one. The Lean pane says so.
- **Agreement**: whether both state the same theorems. What Lean understood is compared (`Core/Meaning.lean`), and never what it prints, since `(0 : ℤ) = 0` and `(0 : ℕ) = 0` are printed alike. A theorem that only one of them has is a difference, and if one is not known, the pane says "Not compared".

Whether a document is done is decided in one place, `DocumentInspection.unfinished?`. The badge shows it, and the survey counts it.

How Distill knows that what it shows is what the author and Lean mean is in [FIDELITY.md](FIDELITY.md).

### What English does not say

An English statement has no place for documentation, attributes, implicit arguments, the names of assumptions, or a Lean name that is not its title. When English takes the place of a Lean statement, they go into the lines above it, as `@[simp, distill_signature aa' {n : ℕ} (h : n = 0)]`. Document view does not show these lines, so an edit there cannot change them. An assumption is found by what it says, so others can be added before it. An edit that only changes spaces in a translation changes nothing.

### Columns

Every position that leaves Lean is in UTF-16 units, as JavaScript counts (`editorPosition`). `𝒜` is two of them.

### Drafts

Each draft has a key of its own in the browser's storage, under the account that wrote it, and each write is a new entry that is never written over (`drafts.ts`). It says which version it comes after, and that one is deleted only when the new one is there. So two tabs that write at the same moment both keep what they wrote, and one of the two versions becomes a draft of its own. Only the author deletes drafts.

Before the first inspection arrives, or while offline, `frameFallbackDecls` splits the text into declarations without Lean. `tests/lib/framingConformance.test.ts` checks that it agrees with Lean.

`/app/lean` is the editor. `/e2e-lean` is the same page without sign-in, for the browser tests, and returns 404 unless the server runs with `DISTILL_E2E=1`.

## Decisions

### One source text instead of a separate proof graph

An earlier design kept proofs in a graph of their own, with English and Lean generated from it. It had to be kept in step with Lean's own state, which is incomplete whenever a proof has a mistake in it, and that is most of the time while typing. With one text, there is nothing to synchronize, the file is ordinary Lean, and undo and incremental checking work as usual.

### The informalizer's steps are never stored

They are rebuilt after every check. Storing them would create a second source of truth.

### Steps are explained from proof terms

An earlier version looked at tactic names and printed text. That breaks as soon as a tactic is used in another way: `intro ⟨hp, hq⟩` is not a plain introduction. See [pipeline.md](../informalization/pipeline.md#plan).

### One list of moves for both directions

English used to have a grammar rule and some code for each sentence, and the informalizer had its own list of actions that were already text. Every new sentence had to be handled in several places, and the two lists disagreed in small ways. Now sentences are data, moves are shared, and formulas stay Lean expressions until they are shown.

### Unfinished work is a warning, mistakes are errors

A proof, case or section with goals left gives one warning, on the step where it stops, and the document is Incomplete. A step that fails reports only its own error. Lean's `declaration uses sorry` warning is turned off for English proofs, since they already warn at the exact step. Proofs written in Lean keep Lean's own `unsolved goals` error. Code view ends an unfinished English proof with `sorry`, which belongs to no step and so is never saved. An unfinished section that mixes English and Lean ends the same way.

### One hover card

Diagnostics, definitions and symbols used to have a tooltip each, and overlapping ones broke each other. Now `hoverCard.ts` has one card, and each source adds a section: errors first, then warnings, then definitions. Lean reports what every symbol means, and the editor only works out which one is under the pointer. Code view shows diagnostics only.
