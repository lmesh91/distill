# Definitions that are better for a beginner

A library defines things so that Lean works well with them. Mathlib's `Field` extends two classes, behind them are twenty more, and it has parts such as `nnqsmul` that only Lean needs. A textbook has a set, two operations and ten laws. A reader should get the definition that helps, and it has to be the same thing.

**The rule: another definition is only shown if it is known to describe the same objects, and the original is always there to see.** "Known" means one of these three, and nothing else:

1. **It is what the author wrote.** The English, read again, makes the same declaration. For `Field` that is "A field is a commutative ring K that is also a division ring."
2. **It says everything in one piece.** Distill flattens all the classes, writes one definition, reads it again and compares it law by law (`describes` in `lean/Distill/English/Textbook.lean`). What the text leaves out has to follow from what it says (`lean/Distill/Core/Determined.lean`): `a - b = a + -b` determines the difference, and the two laws of `npow` determine the powers. This works without anybody's help, for example for Mathlib's monoids, groups, rings, division rings, fields and orders. It never leaves out something because of its name.
3. **Somebody has proved it.** For a definition that is really another one, such as a field whose inverses only exist, there is a theorem of the form `InFull (text) (fun c => c.toAdd = _ ∧ …)`, and `distill_in_full` registers it (`lean/Distill/Core/InFull.lean`). The theorem has two parts. The text holds exactly if there is such a structure. And there is only one such structure, for otherwise the library's definition would say something that the text does not mention. It may only use Lean's three usual axioms.

`lean/mathlib/DistillMathlib/InFull/Field.lean` is the example to follow for the third way. The text says "there exists b ∈ K such that a + b = 0". Mathlib has a function that gives `-a`. So the proof chooses inverses, takes Mathlib's convention that `0⁻¹ = 0`, and shows that nothing else is free.

## When coverage grows

- Try the second way first. It costs nothing, and the test in `lean/mathlib/DistillMathlibTests/InFull.lean` only needs one more line.
- If a class is not said in one piece, look at which part is not determined. Either it is mathematics, and then the text has to say it, or `Determined.lean` lacks a reason, and then the reason belongs there and not in a list of names.
- A definition for beginners is worth a proof if it has fewer laws, or weaker ones that are easier to check, or if it is the one in the books.

## What is still missing

- **A switch to the original.** On the page, a definition that is said in one piece keeps its Lean in Code view. A hover card shows only one definition. It should offer the other ones that are known: as the library has it, in one piece, and the one for beginners.
- **Theorems about it.** "By the definition of field, …" should work with the laws of whichever definition the reader sees.
