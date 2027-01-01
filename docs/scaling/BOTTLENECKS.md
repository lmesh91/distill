# What will hold Distill back

A review of the architecture on 26 December 2026, with what was measured. The most important comes first.

## 1. A sentence has no type of its own

`English/Grammar.lean` gives a tree of Lean's `Syntax` with 42 kinds of nodes, and what is where in a node is only written in a comment: `p[1]` is the condition of one kind and the words of another. About 670 places use such numbers, and 18 functions walk over the tree, each with its own list of kinds: what a claim supposes (`withoutClaims`), which kinds it says (`kindsClaimed`), which letters are propositions (`claimedLetters`), what an object belongs to (`hides`), what is mentioned (`mentions`), and the translation itself. A new kind of node has to be added to each of them, and nothing says when one is missing.

This is where wrong readings come from. Of eight blockers in the last review, seven were about what "for some k" belongs to, and each was in another of these functions.

**What to do:** one type for what a sentence says, with its quantifiers, what they bind and what is supposed at each place, and one function that visits its parts. The parser can stay: first a view of its nodes as this type, and then one function after another uses the view instead of numbers. A kind that a function does not know is an error of the compiler then. This comes before more grammar.

**Done so far (26 December):** `English/Nodes.lean` has the nodes and nothing else has their places: `Claim`, `Predicate` and `ObjectPhrase` say what a node is, and `Claim.parts` which objects each part is about and what is supposed there. The translation into Lean, what a statement supposes and claims, the names that are free or introduced, what a step or a reason is about, and what "it" stands for use them. That "A ⊆ B if A is a subset of a set B" was refused, and "If A is a subset of a set B, then A ⊆ B" was not, went away by itself. Noun phrases are read through `ObjectPhrase` everywhere. Only the grammar, which makes the nodes and puts them together, still knows their places.

## 2. Who has introduced a name is worked out again and again

Lean binds names by itself, and chooses types for them. A mathematician does neither. So Distill reads a statement several times to find out what Lean has decided: with each kind of number, without the claim, without the inner objects. The answers go from one part to the other as 13 internal options (`distill.given`, `distill.saidNames`, `distill.claimedLetters`, …).

**Done (26 December):** `Core/Around.lean` is one record with what a formula is told about the place where it stands: the names that are given and introduced, the letters that are propositions, the sets around it, what a step in Lean has named, and whether it is in a proof. The statement fills it before Lean reads anything, a proof for each sentence, and everything that reads a formula asks there. Eight internal options, most of them lists of names glued together with spaces, are gone.

**Left:** a statement is still read several times to find out which kinds of numbers Lean has taken by itself (`unsaidNumbers`). That is a question about Lean's types and not about names, and each reading takes some milliseconds. It is slow only for statements with many nested claims, and it is kept, since it is the check that nothing is taken for granted.

## 3. Numbers and sets beyond Lean's core

Real numbers, `√2`, infinite sets and cardinality are chapters of a first course, and Lean itself has none of them. Mathlib has all of them, but it is some gigabytes, for each person who installs the desktop app. The other way is a small library of our own for the course.

**Decided (Logan, 26 December):** perhaps a first course does without them. If not, it gets a small library of our own, made after Mathlib's definitions as the sets were, and where it applies with a proof that it is the same as Mathlib's, as for fields.

## 4. One document

A document cannot use another one of the same person. The words and theorems of a library already come with `import`, so Lean is ready for it. The page, the drafts and the desktop app each know exactly one text at a time.

## 5. The page of the sandbox

`src/lib/components/Sandbox.svelte` had 2,050 lines: the bar, menus, dialogs, three views, files, and the connection to Lean. The site and the desktop app both use it, so everything that is added for one can break the other.

**Done so far (26 December):** the menu for files, the notices, the samples and the messages of Lean have files of their own. What is left there is what connects them.

## 6. A statement and a proof have two grammars

A proof is read with wordings, one line for each way to say something, and each makes one of about 20 moves. The lines above "Then" in a statement have about 15 syntax rules of their own, with their own translation. "Let m be n^2" had to be added to both. So a sentence can be read in a proof and not in a statement, or the other way round.

**What to do:** read the lines of a statement as the moves of a proof (introduce, name a value, suppose), and make binders of those. What only a statement can say, such as "Let R be the relation on ℤ defined by …", becomes a wording, too, and works in proofs then.

## 7. What is code, and what is text

In the document, words between the declarations are comments and code is code, and nothing marks which is which. The first rules looked at each line by itself, and three reviews in a row found code that had become a comment.

**Done (26 December):** the place decides, and one small reader (`codeEnd.ts`) says whether the code above has ended. Every file of Lean in this repository is pasted and typed as a test, and none of its code may get lost.

## 8. An edit near the top checks everything below it

Lean keeps what is above an edit, and checks all commands below it again, since it cannot know that nothing changes for them. The page waits for the last of them before it shows a new translation. For 11 theorems of homework, an edit in the first took 4.6 s, and with proofs that are checked at the same time 2.8 s on two cores.

**What to do:** first answer in parts: what is above the edit and the edited command at once, the rest with its old translation until Lean is done, and no verdict before that. Then keep proofs that cannot have changed, as translations are kept already.

## What is no bottleneck now

- **Time in one theorem:** a statement takes about 0.03 s, a step of a proof about 0.15 s, and a wrong step up to 0.6 s. The time grows with the number of steps and not faster (10, 20 and 40 steps: 0.6, 1.5 and 4.3 s).
- **More cores:** Lean checks the proofs of a file at the same time (27 December), and nothing in Distill waits for a proof above (`Core/Lookup.lean`). `scripts/dev/measure.py` measures what a person waits for.
- **Memory:** Lean with Distill has 1.7 GB, but 1.5 GB of that are files that all processes share. Each further person needs about 130 MB, and more while a proof is checked.
- **The first start** takes 18 to 25 s if nothing is in the computer's memory yet, and then 1 to 2 s. That is a matter of what the app says meanwhile.
- **Growing vocabulary:** words are looked up in an index, so more of them do not slow down the parser.
