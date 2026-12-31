# Design for scaling Distill

How Distill grows from sets to undergraduate mathematics and Mathlib without new machinery for every subject. Read [ARCHITECTURE.md](../bidirectional/ARCHITECTURE.md) first.

The rule behind everything here: **a subject is data**. A library says what its concepts are called, which sentences they appear in, and which tactics prove its routine facts. The core turns that data into both directions. If a subject needs code, the core is missing something general.

## 1. Packages

| Module                                   | Contents                                                           |
| ---------------------------------------- | ------------------------------------------------------------------ |
| `Distill.Engine`                         | Moves, wordings, the registry and both translators. No mathematics |
| `Distill.Library.Base`                   | Names for the mathematics that comes with Lean                     |
| `Distill.Library.Sets`, `Distill.Levels` | What the levels use                                                |
| `Distill`                                | All of the above. Stored levels import this                        |
| `DistillMathlib` (in `lean/mathlib/`)    | Names, automation and tactics from Mathlib                         |

## 2. Methods: automation that a library brings

A method is a tactic with an English name, declared in one line:

```lean
proof_method "arithmetic" := omega
proof_method (cite_only) "simplification" := simp
```

It works in both directions:

- "x < y + 1 by arithmetic" runs `omega`.
- A Lean step `omega` is a claim with the reason "by arithmetic", and the facts it used are read from the proof term.
- A claim without a reason may be proved by a method, unless it is `cite_only`. Then the reason is shown as a detail (specification 4.3), so nothing is hidden.

Methods are tried in order of priority, after the cheap checks, and only when their `for` pattern matches the goal, if they have one. A document can turn off uncited methods.

A library can also prefer a tactic for a move, so that Code view shows `by_contra! h` or `use 3`.

## 3. Concepts: nouns, adjectives and sentences

English mathematics has a small grammar (it is close to ForTheL, the language of Naproche):

- A **noun** names a kind of object: "set", "group", "subset of B", "function from A to B". It may have slots.
- An **adjective** restricts a noun: "finite", "closed", "even".
- A **sentence** relates objects: "A is a subset of B", "f is continuous at x", "a divides b".

```lean
noun Set "set"
noun "subset of {B}" (A : Set α) := A ⊆ B
adjective Set.Finite "finite"
phrase Function.Injective "{f} is injective"
phrase Dvd.dvd "{a} divides {b}"
```

A noun phrase is: article, adjectives, noun, names, "such that". It is used wherever an object is introduced ("Let X be a closed, bounded set", "for every even integer n", "there exists a prime p such that …"), and "X is a closed set" is a claim. "is not", "are", plurals and "both … and" are handled once by the grammar, not by each entry.

What a noun or adjective becomes in Lean depends on what it is attached to: a type, an instance (`[Group G]`, `[CompactSpace X]`), or a hypothesis (`IsCompact K`). The declaration's own type says which.

Phrases are found by an index from their words, so parsing does not slow down as libraries grow, and they add no keywords to Lean. If several readings parse, the one that type-checks is used. If several do, Distill lists them.

Words can mean two things where symbols cannot. A sentence that a reader could take in two ways, such as "P and Q or R" or "x is not in A and B", is an error that says how to write it. `Tests/Sentences.lean` lists sentences with what they mean, and mistakes with the message they get. `Tests/SayAndRead.lean` says random propositions and the theorems of Lean's library in words, and checks that they are read back as the same. New grammar needs an entry in the first, and has to keep the second.

### What Distill reads, and what it leaves out

Distill reads a **controlled** English. It should be close to how mathematics is written, and it is not meant to read everything that is written: some gaps are better closed in the text than in Distill. A new way of saying something is added if all of this holds:

1. A good textbook for this audience says it like this, and often.
2. It has one meaning. What a reader has to guess from the context, Distill would have to guess, too.
3. It fits into the grammar that is there: a new word, a noun with a slot, or a node that has a meaning already. "f : A → B is injective" is what "x, y ∈ ℤ are odd" was before, and "subsets of a set X" introduces X like a sentence before it. If it needs a rule for one phrase only, it stays out.

What stays out is not an accident either. It has a line in `advice` (`English/Unread.lean`) that says what to write instead: "Prove or disprove", LaTeX commands, a condition after a claim that is far from what it is about. No message is in the words of Lean's parser. LaTeX is only read when it is pasted, where signs become signs and theorems become theorems. A command that is not known stays on the page.

The informalizer uses the same entries: consecutive hypotheses about a new object are gathered into one noun phrase, and a formula without notation is said with its phrase.

## 4. Moves, and asking the writer

New moves: `obtain` and `witness`, `suppose` and `contradiction`, `contrapose`, `induct`, `wlog`, `rewrite` (chains of equalities), and `cases` for any inductive type. Each is a constructor of `Move` with its sentences in `Wordings.lean`. The code for one is an `AskingElab`, which also gets the steps that are indented under the sentence.

A move can need something that the writer did not say: that the other case is symmetric, that a set is not empty, that a denominator is not zero. This is an **obligation**. For every move alike:

1. The obligation is stated in English.
2. Distill tries to prove it: facts in scope, then methods, then a solver that the move brings.
3. If that works, it is a detail of the step. If not, the step is Incomplete and says what to show, and the writer proves it in indented steps under it.

`Obligation.prove` does this, and `Obligation.record` writes the Lean for Code view. A claim whose proof is not found is the simplest case: its obligation is the claim itself.

## 5. Declarations

Theorems, lemmas and examples have proofs. Definitions, abbreviations, structures, classes, instances, inductive types, axioms, `variable`, `section`, `namespace` and `notation` also need to read as mathematics: "Definition. Let f : A → B. We say that f is injective if …". A definition with an `adjective`, `noun` or `phrase` is read with it.

## 6. Large files

A document is translated command by command, and each command keeps its translation until something changes that the translation depends on. `TranslatedDocument.update` in `lean/Distill/Translation/Document.lean` decides that:

- **The key** of a translation is the text and column of the command, what it can see of the commands above it, what Lean made of it, and the notation that the file gives to its definitions. Lines do not count, because a translation counts them from the first line of its command.
- **Above an edit**, Lean keeps its own result, so nothing can have changed.
- **Below an edit**, every change counts as visible to everything. There is one exception, the common one: a theorem without attributes that kept its name. Nothing can look into its proof, so a new proof changes nothing below. If its statement, its axioms (`sorry` among them) or its doc comment changed, that matters only to the commands that mention it.
- **When in doubt, translate again.** A new rule needs a test in `Tests/KeptTranslations`, which compares every edit with a translation from nothing.

The translation of a document is an ordinary value. The editor holds a reference to the last one, sends it with the next `Distill.inspect`, and then releases it. There is no global state, and another client can leave the reference out.

The whole document is still sent after every edit. For 50 short theorems that is about 1 MB, and most of the time of an update. Sending only what changed is the next step for files that are much longer. Lean keeps what it knows after each step at the outer level of a proof. Distill does the same for the steps inside of a block (`English/Resume.lean`), so an edit costs what comes after it. And what a search for a proof has found is remembered by its question (`English/Recall.lean`): the goal, the facts with their names, the options, and what the document defines above. So the sentences below an edit are read again, and their proofs are not looked for again. Neither may make a difference, except in time: `Tests/Remembered.lean` changes documents as somebody types, and compares everything that is said with what is said about the same text for the first time. The slow part of a translation is remembered in the same way: whether the Lean that is shown for a step does that step (`Informalize/ShownLean.lean`).

An answer comes in two parts. `Distill.inspect` gives a draft with everything to read, and `Distill.confirm` what a reader need not wait for: that the Lean for each step does it, and the account of what the kernel has checked. The page says "Checking…" until then, and only the second part can say that a document is verified. The Lean of Code view is checked in the background after every edit. Nobody reads that answer, so it is only about what each theorem means and whether it is proved (`onlyChecked?`). In a proof of 45 steps, on two cores, a sentence that is typed at the end is read after 0.8 seconds (it was 8), and one in the middle after 1 to 3, most of which is Lean checking the sentences below it.

`lake exe distill FILE.lean` translates files without the editor, with the same functions: see [the command line](../command-line.md).

## 7. Reading and writing at different levels

- **Step size** is a setting of a document (`set_option distill.stepSize`): how much a step may leave unsaid. `"large"` (the default) shows it as a detail. `"small"` is for a first course on proofs, and the File menu has it as "Nothing: explain every step", next to the other two. It points out facts that were said further above and that a step uses without naming them, theorems without a name, and steps that are more than one idea. It does not point out what the last two sentences said, a calculation, or the value of a variable, because nobody who grades homework would. `"medium"` does the same without the facts. No step size changes what is proved.
- **Outline**: each proof has main claims. Routine steps are folded, and unproved steps never are.
- **Suggested readings**: for a sentence that cannot be read, Distill offers the closest one that can, and changes the text only when the writer accepts it.

## 8. Measuring

`lake exe survey` reports how much of Lean's own library is fully explained, and how many sentences from a corpus are read and proved. CI fails when either gets worse.

## 9. What comes next

**First, before more coverage and before a beta: good English and good Lean have to be translations of each other.** What Distill writes is right, but
a good English proof can become Lean that nobody would write, and a good Lean proof can become English that nobody would write. Five parts belong together:

- **One way to see more.** The outline, the steps that unfold and the details are three features for one wish. They become one: a proof is a tree. At
  the top are its main claims, below each claim the sentences that show it, below a sentence what it leaves to the reader, and at the bottom what
  Lean did. A reader opens one level at a time, and an unproved step is never hidden. The same holds for a word: the card of a definition
  first says what it is for, then its exact definition, then the definitions behind that. "By the definition of …" shows which one was used, a contrapositive
  is said, and a definition asks its author for the other ways to say it ("do not form", "is not").
  A start: a sentence whose only detail said it again now opens to the parts of the proof that was found. "Then b, a, and c form a primitive Pythagorean triple
  because a, b, and c do" has b² + a² = c², which follows from a² + b² = c² by arithmetic, and that no integer d > 1 divides all three. What is left: every step
  has the same levels, whether a sentence, a tactic or a search made it, and a level that says nothing new is skipped.
  First after the merge: **details are worked out when a reader opens the step**, and not with every check. The translation then says only whether a step has details, and
  the proof that was found stays with Lean until it is asked for. What tells an author that a step is too large or uses something unsaid is still checked with every
  step. The page already asks Lean for details that were not sent (`expandStep`), so this is that path for all of them, with the same text on an edit and on a second opening.
  A good example of how that reads is this [informalization of a proof from Rudin](https://kmill.github.io/informalization/rudin.html), which Logan pointed to:
  a step that is closed says so ("One can see that E is open."), and opening it turns the same sentence into "Claim: E is open." with its proof under it, set off by a
  line at the side. So the words change with the level, nothing is said twice, and the closed text is a proof that reads well. Every opened step can be closed where it
  starts, and there is one button for all of them. A small mark between two sentences shows what is known and what is left to show there.
  The test for this is Putnam 2024 A1 (`lean/Tests/Putnam2024A1.lean`). The short proof there is accepted, and a grader would still ask for more in four places:
  why gcd(a, b, c) = 1 can be assumed (both sides have the factor d^n), why 3 divides a and c (only 0 and 1 are squares modulo 3), why b^n is even (the other two terms
  are), and why a^n is (4 divides b^n, since n ≥ 2). So the details of these steps have to say exactly that, in words, and a setting for how large a step may be has to
  be able to ask the author for it.
- **What automation did.** "By arithmetic" and "by routine steps" can be opened: for `omega`, the facts and by what each is multiplied; for `grobner`, the
  identity that proves the equation; for `simp`, the rewriting steps with their lemmas. That is a method of `proof_method`, so a library can
  explain its own tactics, and a tactic that cannot be explained says so.
- **Automation that stays small.** This is what decides whether Distill scales to long proofs. Today a search can find a proof before the reason that was meant is
  looked at, so a step passes without it, and the details then name facts that the author did not think of. A step is first shown by what the sentence names, then by
  logic alone (`English/Logic.lean`), and only then by a search. A search that finds something that the sentence does not name says so. What is left:
  - The reason that a sentence gives is tried by itself, before anything else, and what a search used instead is told apart from it.
  - A search gets only the facts around the step, and not all of a long proof. It has a budget for each step, so the end of a long proof is as quick as its beginning.
  - Measured on whole proofs that people wrote: how many steps are shown by what they name, how many by logic, and how many need a search. CI keeps the last number from growing.
- **Idioms, both ways.** What a writer would say has a name in the library (`@[distill_fact]`: an integer that is not odd is even), and a step prefers it to a search. The
  other way round, a formula in a sentence never shows a word as a function: "`n` is even", not `Even(n)`. The measure is a set of proofs that were written well by people in
  both languages: how far the output is from what they wrote, next to whether it is right.
- **"Let n be a positive integer", and then a^n.** This can be read and is written back as `a^n`. In Lean it is `a ^ n.toNat`, and Distill asks if nothing says that n ≥ 0.
  What is left: automation has to calculate with it, `a^(n+1) = a^n * a`, and `n = 2k` in the exponent. Reading `n` as a natural number instead is no way out, since
  `n - 2` would then be 0 for n = 1.
- **What is to be shown is not taken for known.** Distill knows that b is even if b^2 is, and a proof can use it on the way to something. But "b^2 is even. Therefore b is
  even." would be the whole of an exercise, so there it asks for the reason. This was found by the student proofs with mistakes in them, which the new automation had accepted.
  The same question comes with each thing that automation learns: whether a step may use it in silence depends on what the proof is about.
- **There and back, without a change.** English that becomes Lean and is read back has to say the same, step by step, and what is translated once more must not change any more: E → L → E' → L'
  with L' = L and E' = E'' for every document that is verified. This is an invariant and not a wish: CI takes every proof in the repository there and back, and a random edit of it, and the number of steps
  that change can only fall. Today a proof of 45 steps (the theorem of primitive Pythagorean triples) has 160 lines of Lean, and comes back with 200 lines of English and unresolved steps. What broke:
  - A calculation (`calc … _ = …`) and a `have … := by` lose their continuation lines, which stay as Lean in the middle of the English.
  - The search behind one sentence comes back as a proof of its own ("By Distill.exists_eq_mul_add and …"). What a sentence left to automation has to stay one sentence, with the search below it.
  - `obtain`, `Take j = k2` and "there exists an integer y such that" are said again, though the author wrote "for some integers j and k".
  - Cases, claims and "It suffices to show" come back with other words and another indentation, and a formula in a statement falls back to `Odd a ∧ Even b` where a sentence was.
  - An `example` of what is lost: "We now show that c is odd" became "Because …, we have that c is odd", since the names of the author's sentences are not in the Lean.
    The Lean can carry what only the English knows (the wording of a step, as an attribute or a comment that Distill checks), but the way back has to work without it, for Lean that people wrote.

Then, in this order:

1. **A first course on proofs.** Someone who has never seen Lean can write their homework. A setting for beginners asks for every step, and one for readers with experience fills in the details, as now.
2. **Agents as readers and writers.** An agent that writes a proof needs what a student needs, in a form that a program can read: `lake exe distill verify FILE --json` says what is verified, what is not and why, where that is, and which sentence was probably meant, as an edit that can be applied. The exit code can be relied on. A reference of the sentences that Distill reads is made from the grammar, with examples that CI checks, so it is never out of date. An MCP server offers the same functions. For agents that develop Distill, a change has to be checked in a few minutes: `AGENTS.md` and `scripts/dev` are a start, and shorter chains of imports come next.
3. **Definitions as a textbook has them.** The sentences come from [definitions that a textbook could have](../../tests/textbook/definitions.md), and not from what Lean's declarations look like. A set with operations and laws ("A field is a set K with binary operations + and \* such that for all a, b, c ∈ K:") and inductive rules go both ways. Next: "A point consists of integers x and y.", structures that extend others, and **several declarations in Lean that are one definition for a reader**, such as a structure of operations, the instances that give them symbols, and a class of laws. One text then stands for all of them, and only if reading it makes all of them again. The older sentences, "It has an integer x.", go once the new ones cover them.
4. **Coverage** of course material, Lean's library and Mathlib.
5. **Projects with several files**, with imports, and with concepts that one file defines and another uses.
6. **Larger tests**: whole files and projects, there and back.
7. **An extension for VS Code.** Each document has three files: the mixed document, its Lean and its English. The mixed document is the source, and the other two are made from it. An edit to one of those goes through the same checks as on the website, and two edits that do not fit together are a conflict that the author resolves, never a silent choice. The logic in `src/lib/document` is shared.
8. **Algorithms and models of software.** Programs need words of their own: pre- and postconditions, invariants of loops and recursions, why something ends, states and transitions, and running times. First binary search, insertion sort and Euclid's algorithm, then a small state machine such as a lock. This needs the inductive types of 3 and the projects of 5.

**How work is organized after the merge.** Bugs and wishes are issues on GitHub, and `KNOWN_ISSUES.md` goes away. Each has a branch and a pull request of its own to a branch
`dev`, which needs a green CI and an adversarial review by an agent, and no review by a person. A branch is deleted when it is merged. A person reviews what goes from `dev` to `main`.
Testers who have not seen the guide type proofs from their head, with sentences and steps that are not finished, before each release.
