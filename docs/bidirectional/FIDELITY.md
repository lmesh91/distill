# Fidelity

Lean's kernel checks the theorem that Lean was given. Distill also has to know that this is the theorem the author wrote, that the Lean it shows is the same theorem, and that the formulas on the page say what Lean means. These are separate questions. A perfect copy of a misunderstood statement is still wrong, so an answer to one of them never counts as an answer to another.

| Question | Where it is answered | If the answer is no |
| --- | --- | --- |
| Did Lean understand the author? | `English/Statement.lean`, `English/Understood.lean` | an error at the sentence |
| Does the generated Lean say the same? | `Core/Faithful.lean`, `Core/Meaning.lean` | there is no generated Lean, and the author's text is shown |
| Does the picture say the same? | `Core/HiddenConversions.lean` | the operation says where it takes place |
| Is everything checked? | `Translation/Accounting.lean`, `DocumentInspection.unfinished?` | not verified |

There is no second representation of mathematics for this. Statements become Lean binders and terms, and every comparison is between Lean expressions.

## Did Lean understand the author?

**A statement has one form.** `formOfLines` sorts the lines into an `Array SettingLine`, which introduces objects and supposes facts, and one conclusion. All the ways to begin a sentence are reduced to these first, so a rule about the order holds for all of them. A definition only takes the setting. A line that fits nowhere is an error, because there is no place to put it.

**A definition of a function says its value at every argument, once.** So `f` is applied to new variables only. "f(n + k) = n" with a known `k` is a claim about `f`, which can be supposed but not defined.

**A name stands for one thing.** `checkNames` looks at what Lean understood: if a quantifier inside the statement has the name of something that is known already, the author has to rename one. It does not matter which code would have bound the name.

**Nothing is left out.** Lean records every variable, constant and literal that it reads, with its place in the text. `leftOut` compares that record with the text of the statement. Whatever is written and was not read is an error. This does not depend on how a sentence is processed, so it also covers sentences that are added later.

**What was guessed is said.** If Lean had to choose the kind of number, or arithmetic rounds, the statement is not verified before the author has said what is meant.

## Does the generated Lean say the same?

A `Faithful` is a text together with what it was found to say. Its constructor is private, and there are only two ways to one: Lean reads the text again and gets the same declaration, or the text is the author's own. `InteractiveDecl.leanHeader?` has this type, so a text that nobody has read again cannot reach the page.

The comparison covers

- types and values, constructors and fields
- universes: they stay fixed, and only their names may differ (`Core/Universes.lean`)
- which arguments are implicit, also inside a type
- documentation and `protected`
- what the file itself defines and the declaration uses, however deep
- that the text declares nothing else.

If the usual text does not pass, it gets more types, and finally all arguments. If that does not pass either, there is no text. A translation belongs to the state of Lean after its command, so an edit above it makes a new one. `Faithful.isCurrent` asks the same question about any environment.

## Does the picture say the same?

A reader takes an operation to be about the numbers that its variables are. If Lean means other numbers, the conversion may only be hidden if a theorem says that it makes no difference, such as `((a + b : ℕ) : ℤ) = a + b`. The theorems are those of Lean's `norm_cast`, so there is no list in Distill that could be wrong, and other libraries bring their own. The question is asked for the relation, too: `a + b = c` among integers may only be shown without types if it is the same for natural numbers. If there is no theorem, the operation says where it takes place, as operations in algebra do: a −<sub>ℕ</sub> b > a −<sub>ℤ</sub> b. On hover, it says what it does, and the subscript says which function converts the result.

A quotient is the exception, because mathematics has a notation for it. Every reader takes "a / b" for a fraction, also if `a` and `b` are integers, so a fraction needs no type, and Lean's quotient of natural numbers, which rounds, is written ⌊a / b⌋.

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
- `Tests/Pictures.lean`: all formulas of a certain size are drawn, and no two with different values may look alike.

A test of how one function works can go once one of these covers what it was for.

## Not yet

- **English for a theorem that is written in Lean** is not read again before it is shown. The survey counts how many of these statements can be read back as the same theorem. The aim is a `Faithful` for English too, and a mark on the page where there is none.
- **Steps of a proof.** What a step does is known: the goals before and after it, the proof term between them, and the constants in that. `Informalize/Plan.lean` keeps the claims of an explanation as Lean expressions until they are written down, so three things can be asked of each step without reading any text: that every claim is an assumption that the step adds or a goal that it leaves, that nothing it adds goes unsaid, and that every theorem it cites is in the proof term. The result belongs beside the step, as `Faithful` does beside a header.
- **A difference or quotient of natural numbers by itself**, `a - b`, is shown without its type, since its variables say what it is about. The reader still has to know that it is never negative.
