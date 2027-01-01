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
| Sentence in a passage | A detail that Lean recorded or that was made from the proof that it found                  | The sentence                                      | More sentences below it, and at the bottom the Lean |

- **At first, everything that the author wrote is there and nothing more.** The one exception is a Lean step that only announces something ("We show that P."): its passage is open, since the proof would seem to stop there.
- **Every word that is not in the source is grey.** This is not found out by comparing text. What the author wrote is the text of the editor. What Distill writes is a widget between it, and there is no third kind.
- A level that says nothing new is not there. A sentence without details has no +, a heading without steps below it is no part, and "We show both directions." is said of the proof and not again below its first sentence.

## Where it is computed

**Lean says what the parts are and what each one shows.** `Distill/Informalize/Parts.lean` looks only at goals. A step that leaves several goals begins as many parts, and each goes on until its goal, and all that came from it, is closed. If the steps of two parts are mixed, or no step is about one of the goals, there are no parts. "Case 1: n = 2." is a heading because the code that reads it says so in the `InfoTree` (`CaseHeading`).

The sentences come from `Move.say`, like every other sentence of Distill. A claim has two more manners, `stated` ("If P, then Q.") and `conversely`. The formula is the goal of the part, with what the step supposes in this part as its condition. `distill.describesObjects` says "positive integers a, b, and c satisfying …" if each object has the same adjective. `Tests.Parts` and `Tests.MovesRoundTrip` read these sentences again.

**The page decides what is open.** `src/lib/document/levels.ts` puts the parts, the details of each sentence and the places in the text into one tree (`proofTrees`), and `withFold` is the only way to open or close something. `src/lib/editor/levels.ts` draws it. What is open is kept with the block document (`folds`), and not in the source.

## Rules

- **Closing hides, and never claims.** Each part has two sentences: what it has shown, and what it is there to show. The first is only used if Lean has verified the declaration. Otherwise it is "We show that …", which is true in any case.
- **Nothing wrong is hidden.** A closed part has the worst status of what is in it, as a label next to its sentence: a mistake, something not shown, something without an explanation.
- **The text never changes.** Closed text is still in the editor, so undo and edits work as before. If the cursor or an edit goes into a closed part, it opens.
- **Generated text cannot be edited.** It is no longer in lines of the editor, so an edit cannot end up in it.
- **Identity.** A part is named after the step that it begins with, and an explanation after its step and its words. Steps keep their ids across edits. The numbers of Lean are never kept. A sentence that is changed has a new explanation, which is closed.
- **On demand.** An explanation that Lean has not sent is asked for with `expandStep` when it is opened (`toLoad`). The tree is the same before and after.
- **Paragraphs.** Lines of one indentation run on. An empty line, a part, and what comes after a part begin a new paragraph. A line that the author has just begun stays a line until the cursor leaves it. The source keeps its lines.

## What it replaces

The outline (`outline.ts`) with its button, the triangles in front of steps, the details as lines in the text with their own state in each step, and the edit that turned such a line into a step (`promote_detail`).

## What was rejected

- **Named levels** ("Outline", "As written", "With reasons") with a stepper. They made the outline a second thing next to the proof. It is the proof with its parts closed.
- **Reasons inside of a sentence** ("…, since 3 is odd, …"). They read badly, and a sentence would be partly the author's.
- **Steps nested in Lean's answer.** The blocks of the page own lines of the source, and a generated step around them would have to own none. The parts name steps instead.
- **Finding parts in the words** ("Conversely", "Case 2"). Goals do not depend on how something is said.
- **Summaries of a part** in new words. They could say more than the part, and nothing would check them.
