# What "Verified" means

For teachers, and for everyone who wants to know how far to trust Distill.

## What happens to a proof

1. Distill reads each sentence of the theorem and of its proof. It reads a controlled English with fixed rules, and there is no language model in it: the same text always means the same.
2. The theorem becomes a statement in [Lean](https://lean-lang.org), and each sentence of the proof becomes a step of a Lean proof.
3. Lean checks the finished proof with its kernel, which does not know about Distill.

"Verified" is only said if Lean has accepted all of it, nothing was left out, and it uses no axioms but the usual three of Lean. A step that is only claimed, a case that is missing or a proof that was cut short is never verified.

## What you have to look at yourself

**Lean checks the theorem that Distill has read.** If a sentence of the theorem were read in another way than its author means it, the proof would be right, and about something else. This is the one place where a mistake of Distill's could make something wrong look right. So:

- The Lean beside the English says exactly what was proved. It is worth a look for a theorem that matters.
- Where a sentence can be read in two ways that both make sense, Distill does not choose. It says so, and asks for another sentence.
- A letter that nobody has introduced is taken for any object of the kind that the sentence needs. If the sentence does not decide the kind, Distill asks. There is one exception: inside of "there is", such a letter can become an integer without a question, which is described in [an issue](https://github.com/lmesh91/distill/issues/223). An unknown word is an error.
- Each change to how sentences are read is attacked by a reviewer who looks for false theorems before it is used. [What they found](REVIEWS.md) is public, and so are the [known limits](https://github.com/lmesh91/distill/issues?q=is%3Aissue+is%3Aopen+label%3A%22known+limit%22).
- **Examples beside programs:** everything that a document adds to Lean is checked by Lean's kernel once more, so a program in the document cannot put a wrong theorem there. An `example` adds nothing. A document with a program that is made to hide Lean's messages can hide an error in an example. Count theorems, not examples, if you check what somebody else has written.
- **Files with programs:** `distill verify` does not check a file that could run a program (`#eval`, `macro`, new attributes) unless you say `--trust`. The app keeps programs away from your files, or asks first.

**"Verified" is no grade.** A verified proof can be clumsy, skip more than you would allow in class, or use a fact that you wanted to be shown. Small steps are filled in, such as arithmetic, or that `x ∈ A` follows from `x ∈ A ∩ B`. A larger one is refused, with a message that asks for the step between. What is filled in can be seen under the step.

**"Not verified" does not mean wrong.** A right proof can use a sentence that is not read, or take a step that is larger than what Distill fills in. The message says which of the two it is.

## What it can and cannot do today

It covers what a first course on proofs begins with: parity and divisibility, congruence, sets, functions, relations, induction, contrapositive and contradiction, with proofs of about ten sentences. It does not read figures, proofs that refer to pictures, or free prose around the argument. Textbooks say most things in a way that is close to what is read, and not the same, so expect to rewrite a sentence here and there. [Your first proof](first-proof.md) shows how.
