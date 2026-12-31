# Design: a subject is data

How Distill grows from sets to undergraduate mathematics and Mathlib without new machinery for every subject. Read [ARCHITECTURE.md](ARCHITECTURE.md) first.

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

**Measured on 26 December 2026**, on two cores: a statement takes about 0.03 s, a step of a proof about 0.15 s, and a wrong step up to 0.6 s. A step that needs a long search can take much longer. Lean checks the proofs of a file at the same time, and nothing in Distill waits for a proof above (`Core/Lookup.lean`). Lean with Distill has 1.7 GB of memory, but 1.5 GB of that are files that all processes share, so each further person needs about 130 MB. Words are looked up in an index, so more of them do not slow down the parser. `scripts/dev/measure.py` measures what a person waits for.

A statement is read several times to find out which kinds of numbers Lean has taken by itself (`unsaidNumbers`). That is kept, since it is the check that nothing is taken for granted.

## 7. Reading and writing at different levels

- **Step size** is a setting of a document (`set_option distill.stepSize`): how much a step may leave unsaid. `"large"` (the default) shows it as a detail. `"small"` is for a first course on proofs, and the File menu has it as "Nothing: explain every step", next to the other two. It points out facts that were said further above and that a step uses without naming them, theorems without a name, and steps that are more than one idea. It does not point out what the last two sentences said, a calculation, or the value of a variable, because nobody who grades homework would. `"medium"` does the same without the facts. No step size changes what is proved.
- **Outline**: each proof has main claims. Routine steps are folded, and unproved steps never are.
- **Suggested readings**: for a sentence that cannot be read, Distill offers the closest one that can, and changes the text only when the writer accepts it.

## 8. Measuring

`lake exe survey` reports how much of Lean's own library is fully explained, and how many sentences from a corpus are read and proved. CI fails when either gets worse.

## 9. What comes next

The [roadmap](https://github.com/lmesh91/distill/issues?q=is%3Aissue+is%3Aopen+label%3Aroadmap) is in the issues. What comes first has the label `next`.
