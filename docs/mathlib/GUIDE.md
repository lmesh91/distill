# Adding an area of mathematics

What to do for one area, such as groups or topology. Everything is data and tests: if an area seems to need code, the core is missing something general, which is [an issue](https://github.com/lmesh91/distill/issues) with the label `area: Mathlib`.

## Files

| File | Contents |
| --- | --- |
| `lean/mathlib/DistillMathlib/Names/<Area>.lean` | Names for definitions and theorems |
| `lean/mathlib/DistillMathlibTests/<Area>.lean` | Examples, written in English and read from Lean |

A new names file is also imported in `lean/mathlib/DistillMathlib.lean`. A test file is found by itself.

## Names

```lean
attribute [distill_name subset, distill_unfold HasSubset.Subset LE.le] Set.Subset
```

- `distill_name` is how a mathematician says it: "injective", "greatest common divisor", "the triangle inequality" (without "the"). It has to read well in "by the definition of …" for a definition, and in "by …" for a theorem. The first name is the one that is written, and all of them can be read.
- Name what Mathlib uses in statements. Look at how a real theorem is elaborated, not only at what the definition is called: `a ∣ b` is `Dvd.dvd`, which for integers unfolds to `∃ c, b = a * c`.
- `distill_unfold` lists the notation that stands for the definition.
- `distill_ext` is for lemmas that split a goal the way it is done on paper.
- `distill_latex "#1 \\mid #2"` is for definitions whose Lean notation is not what is printed in a book. `#1` and `#2` are the explicit arguments, and there are no others.
- Two definitions in one file cannot have the same name. Different files can share one.
- Only name theorems that are cited by name on paper. A wrong or invented name is worse than none.
- Import the few Mathlib files that are needed, never `Mathlib`.

## Tests

```lean
distill theorem …            -- English that has to verify
#guard_msgs in explain in …  -- a Lean proof, and exactly the English it has to become
```

`explain` fails if a step is shown as Lean, or if the English is not read back as a complete proof of the same statement. `(one_way)` skips reading back and `(partial)` allows steps in Lean. Both fail once they are not needed, so nothing stays weaker than what works.

Use real theorems from the area, some with proofs taken from Mathlib. Read the English as a mathematician who has never seen Lean. If it is wrong, misleading or clumsy because of the core, do not work around it in the example: keep the example, and write a request.
