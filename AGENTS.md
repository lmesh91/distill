# Distill agent guidelines

Read [`CONSTITUTION.md`](CONSTITUTION.md) first. It takes precedence over this file and over any plan. When requirements conflict, keep the mathematics and the author's intent intact, show the limitation honestly, and ask a maintainer.

## Where to read more

- [`docs/bidirectional/ARCHITECTURE.md`](docs/bidirectional/ARCHITECTURE.md): how the pieces fit together, and why.
- [`docs/bidirectional/SPECIFICATION.md`](docs/bidirectional/SPECIFICATION.md): the rules the English and Lean views must keep.
- [`docs/informalization/README.md`](docs/informalization/README.md): how Lean becomes English.
- [`docs/command-line.md`](docs/command-line.md): translating files without the editor.
- [`docs/api/README.md`](docs/api/README.md): sign-in, submissions, sandboxing and which theorems a level may cite.
- [`KNOWN_ISSUES.md`](KNOWN_ISSUES.md): current limits.

## Rules

- **Lean decides what is correct.** Never show a proof as verified if it has `sorry`, open goals, errors or disallowed axioms, including through a theorem it uses.
- **Never weaken a test or a check to make a change pass.** That includes `#guard_msgs`, the theorems in `Distill.Core.Invariants`, submission checks, visual baselines and the benchmark's thresholds. Visual baselines are only replaced once a maintainer has approved the new image.
- **Read meaning from proof terms and `InfoTree`s, not from text.** Do not decide what a step does from a tactic's name, printed output or the rendered English.
- **Keep formulas as expressions.** Print them only in `Move.say` and the renderer. A new way of saying something is one line in `Wordings.lean`, not new code.
- **Do not guess.** A step that cannot be explained is shown as Lean.
- **The source text is the only thing that is stored.** Steps, translations and IDs are rebuilt from it. `MVarId` and `FVarId` change every time Lean runs, so never keep them.
- **No global mutable state in `Distill.*`.** `Tests.NoGlobalState` enforces this. Use environment extensions, or notes in the `InfoTree`.
- **The core works without an LLM.**

## Layout

- `lean/`: the Lean 4.36.0 package.
  - `Distill/Core/`: the shared document model, the moves that proofs are made of and their wording, the registry of names and notation, and proven invariants.
  - `Distill/English/`: the sentences that can be read (`Wordings.lean`) and what each move does.
  - `Distill/Informalize/`: Lean to English.
  - `Distill/Translate.lean`: what the editor can ask the language server.
  - `Tests/`: run by `lake test`.
- `relay/`: connects the browser to `lake serve`.
- `src/`: the SvelteKit app.
  - `src/lib/document/`: the document as blocks and steps, and its two views.
  - `src/lib/editor/`, `src/lib/math/`: the Document view, hover cards and formulas.
  - `src/lib/lean/`: the language server client and Lean editor extensions.
  - `src/lib/components/`: shared components.
- `scripts/`: browser tests, the benchmark and level tools.

## Checks

```bash
cd lean && lake test          # Lean suites; a panic fails the run
npm run test                  # TypeScript tests
npm run check                 # Svelte and TypeScript types
npm run lint
npm run build && npm run test:browser   # browser suites, on the production build
```

`npm run test:browser` needs the packages in `scripts/requirements-browser-tests.txt`. When the English or Lean of a proof changes, run `npm run test:views`: every proof that is verified in Document view must also compile as shown in Code view.

## Lean pitfall

`(← x)` inside a condition is lifted out and runs before the rest of it, so `if e.isArrow && (← whnf e.bindingBody!).isProp` calls `bindingBody!` even when `e` is not an arrow, and panics. In production a panic ends the server. Use a pattern match or nested `if`s.
