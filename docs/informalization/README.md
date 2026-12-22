# Informalizer

The informalizer translates Lean proofs into English. It runs inside Lean's language server, on what Lean recorded while checking the proof, and its English is itself valid Distill source: pasting it back gives a proof that Lean checks again.

```mermaid
flowchart LR
    S[Lean or English source] --> T[Lean <code>InfoTree</code>s]
    T -- extract --> X[ExtractedDecl]
    X -- plan --> P[PlannedStep]
    P -- render --> I[InteractiveDecl]
    I --> E[English, Lean and hover data]
```

| Stage   | Module                                                        | What it decides                                           |
| ------- | ------------------------------------------------------------- | --------------------------------------------------------- |
| Extract | `Distill.Informalize.Extract`                                 | What was proved, step by step                             |
| Plan    | `Distill.Informalize.Plan`                                    | What each step means mathematically                       |
| Render  | `Distill.Core.Moves`, `Distill.Informalize.Render`, `Symbols` | How it is worded, and what each word and symbol refers to |

The plan is made of _moves_, such as claiming something or reducing the goal, and holds formulas as Lean expressions. English sentences are read as the same moves.

`informalizeDecl` in `Distill.Informalize` runs the stages on one declaration, and `Distill.inspectTrees` (`Distill/Translate.lean`) runs them on a whole file.

More details:

- The data each stage works with, and how tactics work in Lean: [ir.md](ir.md)
- How steps are read from Lean: [extraction.md](extraction.md)
- How steps become English, and how to extend it: [pipeline.md](pipeline.md)
- What the demo levels need, and what they look like in English: [demo-coverage.md](demo-coverage.md)
- How long it takes: [benchmark.md](benchmark.md)
- How it fits into the two-way editor: [../bidirectional/ARCHITECTURE.md](../bidirectional/ARCHITECTURE.md)
