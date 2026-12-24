# Distill agent guidelines

Read [`CONSTITUTION.md`](CONSTITUTION.md) first. It takes precedence over this file and over any plan. When requirements conflict, keep the mathematics and the author's intent intact, show the limitation honestly, and ask a maintainer.

## Where to read more

- [`docs/bidirectional/ARCHITECTURE.md`](docs/bidirectional/ARCHITECTURE.md): how the pieces fit together, and why.
- [`docs/bidirectional/SPECIFICATION.md`](docs/bidirectional/SPECIFICATION.md): the rules the English and Lean views must keep.
- [`docs/informalization/README.md`](docs/informalization/README.md): how Lean becomes English.
- [`docs/command-line.md`](docs/command-line.md): translating and verifying files without the editor.
- [`docs/sentences.md`](docs/sentences.md): every sentence that Distill reads, made from the grammar by `scripts/make-reference.py`.
- [`docs/new-project.md`](docs/new-project.md): a Lean project that uses Distill.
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

## Working without waiting

The target is less than 2.5 minutes of blocked time for each commit, with the same tests as before. Read this section again at the start of every turn, and after a restart or a compaction of the context.

- **Never sleep or poll in the foreground.** That includes `sleep N; tail log`, and loops with `sleep` around a log or `gh run list`.
- **For a change, block only on one `lake build Distill` and the light suites**: `scripts/dev/light.sh`, with the suites that the change is about, such as `light.sh StepSize`. Make related edits together before building.
- **Everything else runs in the background or in CI**, while the next piece is written in this worktree and the job runs in a second one: `scripts/dev/bg.sh NAME scripts/dev/at.sh HEAD COMMAND`. Look at the results between edits with `bg.sh status`.
- **One heavy local job at a time.** There are two cores.
- **After starting a job, see that it runs**, or read its exit code, before going on. `bg.sh` does this, and fails if the job ends at once.
- **If nothing useful is left to do, wait once, for the job to end**: `bg.sh wait NAME`, `wait` or `gh run watch --exit-status`. Never for a fixed time. Do this before a turn ends if a result is still missing, since a job in the background may not survive the turn.

**CI is the full gate.** Do not run all Lean suites, the survey or the browser suites here, unless to find out why CI failed.

1. `scripts/dev/ci.sh push TOPIC` sends a finished change to `ci/TOPIC`. Go on with the next piece. A newer push to the same branch cancels the run before it.
2. `scripts/dev/ci.sh status` shows the runs.
3. `scripts/dev/ci.sh land TOPIC` fast-forwards `lmesh/scaling`, and only to a commit whose own run is green. If the branch has moved, rebase and let CI run again. Never force-push it.

Before a build, compile the file that you changed by itself: `lake env lean Distill/….lean` takes seconds. A new module should import only what it uses, since every module after it waits for its imports: `scripts/dev/imports.py` shows the longest chain.

`run.sh NAME COMMAND` runs anything else in the foreground. All of these write to `.dev/timing.tsv` in the main worktree, and `scripts/dev/timing.sh` adds up what each commit waited.

## Checks

```bash
cd lean && lake test          # Lean suites; a panic fails the run
npm run test                  # TypeScript tests
npm run check                 # Svelte and TypeScript types
npm run lint
npm run build && npm run test:browser   # browser suites, on the production build
```

`npm run test:browser` needs the packages in `scripts/requirements-browser-tests.txt`. Each browser suite has its own ports (`scripts/servers.py`), so several can run side by side. When the English or Lean of a proof changes, run `npm run test:views`: every proof that is verified in Document view must also compile as shown in Code view.

## Lean pitfall

`(← x)` inside a condition is lifted out and runs before the rest of it, so `if e.isArrow && (← whnf e.bindingBody!).isProp` calls `bindingBody!` even when `e` is not an arrow, and panics. In production a panic ends the server. Use a pattern match or nested `if`s.
