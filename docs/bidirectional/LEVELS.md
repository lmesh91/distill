# Levels of detail

A proof on the page is the text that its author wrote, in paragraphs, with small marks in it. **−** closes a part of it to one sentence, and **+** opens what is closed, or adds what a sentence leaves to the reader. There is one tree and one text. Nothing else shows or hides a part of a proof. It follows an [informalization by Kyle Miller](https://kmill.github.io/informalization/rudin.html), where opening a step also changes the text in place.

```
− Proof.
− Suppose n = 1. Let a = 1, b = 2, and c = 2. + Then 2aⁿ + 3bⁿ = 4cⁿ.
+ Conversely, if there exist positive integers a, b, and c satisfying 2aⁿ + 3bⁿ = 4cⁿ, then n = 1.    (closed: all grey)
+ Case 1: n = 2. This leads to a contradiction.    (closed: the heading is the author's, the rest is grey)
```

## What is in the tree

| Node                  | What it is                                                                                 | Closed                                            | Open                                                |
| --------------------- | ------------------------------------------------------------------------------------------ | ------------------------------------------------- | --------------------------------------------------- |
| Proof                 | All of its main parts                                                                      | "We show both directions.", and the parts, closed | The parts as they were                              |
| Part                  | What the author wrote for a direction, a case, or a claim with its proof indented under it | The author's heading, if any, and a grey sentence | The author's text                                   |
| Explanation           | What **one whole sentence** leaves to the reader                                           | Only the +                                        | An indented grey passage after the sentence         |
| Sentence between two  | What the cases below it rest on: "Either n = 2 or n ≥ 3."                                  | The sentence, in grey                             | Why that is so                                      |
| Sentence in a passage | A detail that Lean recorded or that was made from the proof that it found                  | The sentence                                      | More sentences below it, if there are any           |

- **At first, everything that the author wrote is there and nothing more.** There are two exceptions. What cases rest on is above them, if the author has not said it. And a Lean step that only announces something ("We show that P.") has its passage open, since the proof would seem to stop there.
- **Every word that is not in the source is grey.** This is not found out by comparing text. What the author wrote is the text of the editor. What Distill writes is a widget between it, and there is no third kind.
- A level that says nothing new is not there. A sentence without details has no +, a heading without steps below it is no part, and "We show both directions." is said of the proof and not again below its first sentence.

## Where it is computed

**Lean says what the parts are and what each one shows.** `Distill/Informalize/Parts.lean` looks only at goals. A step that leaves several goals begins as many parts, and each goes on until its goal, and all that came from it, is closed. If the steps of two parts are mixed, or no step is about one of the goals, there are no parts. "Case 1: n = 2." is a heading because the code that reads it says so in the `InfoTree` (`CaseHeading`).

The sentences come from `Move.say`, like every other sentence of Distill. A claim has two more manners, `stated` ("If P, then Q.") and `conversely`. The formula is the goal of the part, with what the author supposes in this part as its condition. "If n ≥ 3, then 8 divides aⁿ" opens a case with two new facts, and only the first is supposed: `supposedBetween?` reads that from the proof, where the second has one. Such a part begins with the sentence that supposes something, which can be the one before the split. If the split says "n < 3" and the author "n = 2", the part says what the author did if that is enough for it. A case with its steps indented under it says what they show. `distill.describesObjects` says "positive integers a, b, and c satisfying …" if each object has the same adjective. `Tests.Parts` and `Tests.MovesRoundTrip` read these sentences again.

**The page decides what is open.** `src/lib/document/levels.ts` puts the parts, the details of each sentence and the places in the text into one tree (`proofTrees`), and `withFold` is the only way to open or close something. `src/lib/editor/levels.ts` draws it. What is open is kept with the block document (`folds`), and not in the source.

## Rules

- **Closing hides, and never claims.** Each part has two sentences: what it has shown, and what it is there to show. The first is only used if Lean has verified the declaration. Otherwise it is "We show that …", which is true in any case. After an edit, that is so for all parts that are not above it (`changedAt`), until Lean answers.
- **Nothing wrong is hidden.** A part with a mistake or something that is not shown in it stays open, and so does every part around it (`canClose`). What else there is to know of a closed part is a label next to its sentence: a step without an explanation, or one that builds on something not shown above it.
- **The text never changes.** Closed text is still in the editor, so undo and edits work as before. If the cursor or an edit goes into a closed part, it opens.
- **Generated text cannot be edited.** It is no longer in lines of the editor, so an edit cannot end up in it. "Add to proof" puts an open explanation in the place of its sentence. That is an edit as if the author had typed it, and Lean reads it like any other.
- **One mark in one place.** The first sentence of a part has the mark of the part. What that sentence leaves to the reader comes with the next one (`withOneMark`).
- **What cases rest on is a sentence of its own.** In Lean, a proof by cases takes apart "P₁ or P₂ or …". An author can say that ("Either n = 2 or n ≥ 3.") or go straight to "Case 1: n = 2." Then Distill proves the last case from the ones before (`sayInOtherWords`), and that belongs to no sentence of the author: it is about all of the cases. So `recordAllCases` says the "or" itself, and the page shows it in grey above the first case (`Between`), with the reason below it and "Add to proof". Lean reads it without what the cases have ruled out, as it would in this place. Why there is no other case is below it, and not below the heading of the last one. It is not there if the last case is the negation of the first, where it would say nothing.
- **Identity.** A part is named after the step that it begins with, and an explanation after its step and its words. Steps keep their ids across edits. The numbers of Lean are never kept. A sentence that is changed has a new explanation, which is closed.
- **On demand.** An explanation that Lean has not sent is asked for with `expandStep` when it is opened (`toLoad`). The tree is the same before and after.
- **Lean says what an explanation is about.** What ends a case is found when the next case begins, and what all cases rest on is found with the last. So a detail has the place of its sentence (`leanSpans`, `recordAtEnd`), and the page looks for the sentence there (`aboutOf`). It never guesses that from the order of things on the page.
- **Only what says as much can take the place of a sentence.** Lean compares the claims of the explanation with what the sentence has added (`isCoveredByPassage`). Only a sentence that does nothing else can be replaced, which its syntax decides (`onlyClaims`): what names something or gives a reason has no "Add to proof".
- **Typing moves nothing.** An edit takes away what was known of the sentence that it goes into, and of no other one on its line (`stillSaying` in `project.ts`). That sentence keeps its place, and a part that begins with it is still one: else all marks of a paragraph would go with each letter and come back with Lean's answer. And if an answer adds something above the cursor, the editor scrolls by as much. The cases "small parts" and "arrow keys" of `test-typing-browser.py` write a proof and go through it as a person does.
- **Paragraphs.** Lines of one indentation run on. An empty line, a part, and what comes after a part begin a new paragraph. A line that the author has just begun stays a line until the cursor leaves it. The source keeps its lines.

## What an explanation says

"Since 2aⁿ + 3bⁿ = 4cⁿ, aⁿ is even by divisibility" explains nothing. The explanation is the longer form, also if it has only one or two steps:

```
Then aⁿ is even.
    Since b is even and n ≥ 3, 4 divides bⁿ. Since 2aⁿ + 3bⁿ = 4cⁿ, 2aⁿ = 4cⁿ - 3bⁿ. So 4 divides 2aⁿ and aⁿ is even.
```

1. **A search for a proof says that something is true, and a second one finds how to say it.** The script of a method is made for Lean and for speed. `numberSteps` (`Distill/English/NumberSteps.lean`) begins with the claim and the facts that the proof used, and goes back from the claim in the steps that a person would take: an equation solved for what the claim is about, a power of a number with a known divisor, a prime that divides a power, the remainders of squares, a common divisor.
2. **A step is a claim with its facts.** `NumberStep` has formulas and no text. Every fact is tried without the others (`neededFor?`), so a sentence names only what it needs, and "4 divides bⁿ" is not "8 divides bⁿ" if 4 is enough. A step that is more than arithmetic names its reason, such as Euclid's lemma.
3. **`Move.say` writes the sentence.** "Since P, Q." names facts from further above. "So Q." follows from what the passage has just said.
4. **Lean reads every sentence** (`recordPassage`), one after another, as if the author had written them in this place. If one is not accepted, the whole passage is dropped, and there is the one sentence that there was before. So a plan that is wrong can cost an explanation, and never makes a wrong one.

5. **Below that is its proof, in words.** `recordPassage` keeps the proof that Lean found when it read a sentence (`DetailProof`), and `proofInWords` puts it into steps, as any proof term. Cases, contradictions, objects that exist and theorems have words by themselves, so this needs nothing from a library: "x ∈ C by routine steps" becomes "we consider two cases". If that says nothing new, there is what the theorems in the proof state (`theoremsIn`), in the words of a library (`distill fact`) or else the statement itself. What is arithmetic, or has no structure, ends there.
6. **A sentence of an explanation can have one, too.** A step has `why`, which are more steps, and so on. `recordPassage` reads each of these passages in the place of its sentence, and the sentence itself without them, since "Add to proof" takes one level. A truth about all numbers ("a² ≡ 0 or a² ≡ 1 (mod 3)") says nothing about the proof, so it is below the one step that uses it (`nested`), and what each remainder gives is below that. There is no Lean on this page: a sentence with nothing below it in words has no mark, and its Lean is in Code view. What Distill cannot say yet says so (#241).
7. **"Open all" says each theorem once.** "We use that a prime that divides a power divides its base" is below the first step that needs it. The next ones stay closed, and a reader can open each (`readBefore`).

Another method gets such explanations with a function from a claim and its facts to steps. Nothing after that depends on numbers.

## What it replaces

The outline (`outline.ts`) with its button, the triangles in front of steps, the details as lines in the text with their own state in each step, and the edit of such a line that turned it into a step (`promote_detail`), which is a button now.

## What was rejected

- **Named levels** ("Outline", "As written", "With reasons") with a stepper. They made the outline a second thing next to the proof. It is the proof with its parts closed.
- **Reasons inside of a sentence** ("…, since 3 is odd, …"). They read badly, and a sentence would be partly the author's.
- **Steps nested in Lean's answer.** The blocks of the page own lines of the source, and a generated step around them would have to own none. The parts name steps instead.
- **Finding parts in the words** ("Conversely", "Case 2"). Goals do not depend on how something is said.
- **Summaries of a part** in new words. They could say more than the part, and nothing would check them.

## What is one step

English and Lean have another idea of a step. "Then x ∈ B" is one sentence, and what Distill writes for it in Lean can be five tactics. When these came back as five sentences, a proof
got three times as long with each round. So the same rules decide for every proof in Lean, whoever wrote it, and they look at what the steps do and not at who made them:

- **A claim whose proof only rearranges what is known is one sentence** (`onlyRearrange`), and its proof is the detail of that sentence. Rearranging is to take facts apart, to use a
  definition, to look at the cases of a fact and to put the parts together. A claim of the author (`have h : P`) or a new object that the claim does not determine, such as
  `k + m` or 42, is an idea, and then the proof is told. So are cases that are all that a proof consists of.
- **A proof that cites a theorem is told** (`citesTheorem`), and not put into one sentence. That could leave the theorem out, give what it says for a fact that is known, or say "by T"
  where T is the reason for one case. The laws of logic and the lemmas that Distill searches with are no theorems to cite.
- **A conclusion is one sentence if it only puts facts together** (`onlyPutTogether`). That x ∈ A, from C ⊆ A and x ∈ C, is a step.
- **A search at the end of a proof is one sentence** (`closingSearch?`): a tactic such as `omega`, and what is rewritten before it so that it finds the proof.
- **"Without loss of generality" is known by what it does** (`newFact?`): after some steps everything is the same, about objects with the same names, and one fact more is known. This
  does not depend on how the steps do it. A fact about all others is none that can be supposed so: it is the hypothesis of an induction. One of them is an exception: if it says that a number is as small as possible among
  all objects of which the same is known, the sentence chooses a smallest solution.
- **A fact gives way to its parts** (`partsSaidBy?`): beside "n = 2q + r", "0 ≤ r" and "r < 2" nobody is told that such q and r exist. Facts
  are replaced one after the other, and only by what stays.

The details are checked as every step is (`checkedSteps`), and nothing is left out: whoever opens the sentence finds them. `scripts/round-trip.ts` measures whole files: what comes back after English →
Lean → English has to be as good, and not the same.
