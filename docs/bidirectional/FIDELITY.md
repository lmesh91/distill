# Fidelity

Lean's kernel checks the theorem that Lean was given. Distill also has to know that this is the theorem the author wrote, that the Lean it shows is the same theorem, and that the formulas on the page say what Lean means. These are separate questions. A perfect copy of a misunderstood statement is still wrong, so an answer to one of them never counts as an answer to another.

| Question                                             | Where it is answered                                            | If the answer is no                                         |
| ---------------------------------------------------- | --------------------------------------------------------------- | ----------------------------------------------------------- |
| Did Lean understand the author?                      | `English/Statement.lean`, `English/Understood.lean`             | an error at the sentence                                    |
| Does the generated Lean say the same?                | `Core/Faithful.lean`, `Core/Meaning.lean`                       | there is no generated Lean, and the author's text is shown  |
| Does the English of a Lean declaration say the same? | `English/ReadAgain.lean`, `Core/Interface.lean`                 | it is marked, or the Lean is shown                          |
| Does an explanation say what the step does?          | `Informalize/StepCheck.lean`                                    | the step is shown as Lean                                   |
| Does the picture say the same?                       | `Core/HiddenConversions.lean`, `Core/UsualInstances.lean`       | the operation says where it takes place, or which one it is |
| Is everything checked?                               | `Translation/Accounting.lean`, `DocumentInspection.unfinished?` | not verified                                                |

There is no second representation of mathematics for this. Statements become Lean binders and terms, and every comparison is between Lean expressions.

## Did Lean understand the author?

**A statement has one form.** `formOfLines` sorts the lines into an `Array SettingLine`, which introduces objects and supposes facts, and one conclusion. All the ways to begin a sentence are reduced to these first, so a rule about the order holds for all of them. A definition only takes the setting. A line that fits nowhere is an error, because there is no place to put it.

**A definition of a function says its value at every argument, once.** So `f` is applied to new variables only. "f(n + k) = n" with a known `k` is a claim about `f`, which can be supposed but not defined.

**A name stands for one thing.** `checkNames` looks at what Lean understood: if a quantifier inside the statement has the name of something that is known already, the author has to rename one. It does not matter which code would have bound the name.

**One definition can be several declarations.** A class of operations, the instances that give them their symbols, and the class of laws are shown as one definition (`Informalize/Groups.lean`) only if reading its text declares all of them again, each the same for whoever uses it, and nothing else. A comment, documentation, an attribute or a priority on one of them keeps them apart, since the text would not show it.

**Nothing is left out.** Lean records every variable, constant and literal that it reads, with its place in the text. `leftOut` compares that record with the text of the statement and of every sentence in the proof. Whatever is written and was not read is an error. This does not depend on how a sentence is processed, so it also covers sentences that are added later. In a proof it matters even more: the kernel checks the theorem, so it would never notice that "Base case: n = 5." was skipped in an induction that begins at 0 (`Tests/NothingDropped.lean`).

**What was understood is not read again.** A definition is elaborated part by part, and the parts become a declaration. On the way, no expression may turn into text: `(0 : K) ≠ 1` is printed as `0 ≠ 1`, and read again it is about natural numbers, so that a field could have one element. `keep` (`English/Kept.lean`) stores the expression, and the command that makes the declaration only has a mark for it. `checkKept` then compares each member of the declaration with what was kept. Text is made from kept expressions only to show it, and has to pass `Faithful`.

**What was guessed is said.** If Lean had to choose the kind of number, or arithmetic rounds, the statement is not verified before the author has said what is meant.

## Does the generated Lean say the same?

A `Faithful` is a text, and nothing else. Its constructor is private, and each way to one reads the _finished_ text with Lean's parser and elaborator: what is pasted together afterwards could mean something else. There are two kinds. The author's own text needs no check. Every other text has to declare the same thing when Lean reads it again. `InteractiveDecl.leanHeader?` has this type, so there is no way to show Lean that was not read again.

The comparison covers

- types and values, constructors and fields
- universes: they stay fixed, and only their names may differ (`Core/Universes.lean`)
- which arguments are implicit, also inside a type
- documentation and `protected`
- what the file itself defines and the declaration uses, however deep
- default values and tactics for arguments, with one comparison for theorems and for definitions (`haveSameDefaults`)
- what Lean defines inside of the declaration, such as `it.go` for `where go`, which has the same name whatever it is
- that the text declares nothing else.

If the usual text does not pass, it gets more types, and finally all arguments. If that does not pass either, there is no text.

## Does the English say the same as Lean that somebody wrote?

`Sentences` answers this for the statement of every theorem and definition. The English is read with Distill's own grammar and compared with the declaration (`English/ReadAgain.lean`, `Core/Interface.lean`). There are four results:

| Result                                                                         | What the page shows                                                                                    |
| ------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------ |
| the same declaration, and used in the same way                                 | the English. It can take the place of the Lean.                                                        |
| the same meaning, but used differently, such as another order of the arguments | the English, which cannot be edited: the title bar says so. An edit would break what uses the theorem. |
| it cannot be read back                                                         | the English, with the mark "not checked"                                                               |
| another theorem                                                                | the Lean                                                                                               |

How a declaration is used is more than its meaning: the order, names and kinds of its arguments, default values, fields and constructors, universes, and modifiers. `Tests/Consumers.lean` replaces declarations by what Distill writes for them, and what uses them below has to compile.

## Does the picture say the same?

A reader takes an operation to be about the numbers that its variables are. If Lean means other numbers, the conversion may only be hidden if a theorem says that it makes no difference, such as `((a + b : ℕ) : ℤ) = a + b`. The theorems are those of Lean's `norm_cast`, so there is no list in Distill that could be wrong, and other libraries bring their own. The question is asked for the relation, too: `a + b = c` among integers may only be shown without types if it is the same for natural numbers. If there is no theorem, the operation says where it takes place, as operations in algebra do: a −<sub>ℕ</sub> b > a −<sub>ℤ</sub> b. On hover, it says what it does, and the subscript says which function converts the result.

A numeral is not the same number everywhere: `(5 : Fin 5)` is 0, and `255 + 1` is 0 in `UInt8` and not in `UInt16`. Only the kinds of numbers that everybody knows (`isUsualNumbers`) can go without a type. Every other number says its kind, 5<sub>Fin(5)</sub>, if it is converted or stands alone, unless a variable beside it does.

A symbol also has to stand for the operation that everybody means, and in Lean the instance decides that (`Core/UsualInstances.lean`). If an instance is not from a library, Lean is asked what it would find without it. If that is something else, or if it is a new operation of the usual numbers, the operation is written with its type and the name of the instance, and so are all others in the formula, since nothing in it can be taken for granted any more: with `hDiv _ _ := 7`, the page says 1 /<sub>ℕ, strangeDivision</sub> 2 = 7.

A quotient is the exception, because mathematics has a notation for it. Every reader takes "a / b" for a fraction, also if `a` and `b` are integers, so a fraction needs no type, and Lean's quotient of natural numbers, which rounds, is written ⌊a / b⌋.

Rounding is a question of values (`Core/WholeNumbers.lean`). The value that Lean gives an operation depends on its type, and it is compared with the one that a reader finds. If one of them is not known, as for a very large power, that counts as rounding, and the author has to say what is meant.

## Does an explanation say what the step does?

What a step of a Lean proof does is known: the goals before and after it, the proof between them, and the theorems in that. `Informalize/StepCheck.lean` compares it with the move that the English is written from. Everything the move claims, supposes, uses, cites or leaves to show has to occur there in its role. If something does not, the step is shown as Lean.

Two steps that get one explanation are first made into one step, from the goals before the first to the goals after the last (`PlannedStep.mergedWith`).

This does not ask whether everything was said: a step can do more than its sentence tells. It also does not cover the steps that are worked out from a proof term, and what automation did inside a step.

## What is certain by construction, by proof, and by test

By construction:

- an assumption after the conclusion, a second conclusion, and a claim in a definition have no place in a statement
- Lean that was not read again cannot be shown.

By proof, checked by the kernel:

- `Accounting.compute_verified`: a document in which Lean reports an error, or that it has not read to the end, is not verified
- `Core/Invariants.lean`: a proof with `sorry`, open goals or another axiom is not verified.

By test:

- `Tests/Counterexamples.lean`: every document that was once misunderstood goes the whole way, from the English to its Lean and back to the kernel. Nothing is ever removed from it.
- `Tests/Mutations.lean`: theorems, definitions and sentences are changed in one place each, and every check has to notice
- `Tests/StepMutations.lean`: one thing in each explanation is changed, and `problemsOf` has to find it
- `Tests/Textbook.lean`: the definitions of `tests/textbook/definitions.md` are read as they are, several ways to write one mean the same, and a claim about integers is about integers in every kind of definition
- `Tests/Consumers.lean`: what uses a declaration still compiles when Distill's text takes its place
- `Tests/Pictures.lean`: all formulas of a certain size are drawn, and no two with different values may look alike
- `Tests/HiddenKinds.lean`: the same for finite types, machine integers and bit vectors, and for instances that nobody expects.

A test of how one function works can go once one of these covers what it was for.

## Not yet

- **Whether an explanation says everything** that its step does, and the two exceptions above.
- **A difference or quotient of natural numbers by itself**, `a - b`, is shown without its type, since its variables say what it is about. The reader still has to know that it is never negative.
