# Distill agent guidelines

Read [`CONSTITUTION.md`](CONSTITUTION.md) first. It takes precedence over this file and over any plan. When requirements conflict, keep the mathematics and the author's intent intact, show the limitation honestly, and ask a maintainer.

## Where to read more

- [`docs/bidirectional/ARCHITECTURE.md`](docs/bidirectional/ARCHITECTURE.md): how the pieces fit together, and why.
- [`docs/bidirectional/SPECIFICATION.md`](docs/bidirectional/SPECIFICATION.md): the rules the English and Lean views must keep.
- [`docs/informalization/README.md`](docs/informalization/README.md): how Lean becomes English.
- [`docs/command-line.md`](docs/command-line.md): translating and verifying files without the editor.
- [`docs/sentences.md`](docs/sentences.md): every sentence that Distill reads, made from the grammar by `scripts/make-reference.py`.
- [`docs/desktop.md`](docs/desktop.md): the desktop app: what it shares with the site, how Lean runs there, and its packages.
- [`docs/new-project.md`](docs/new-project.md): a Lean project that uses Distill.
- [`docs/api/README.md`](docs/api/README.md): sign-in, submissions, sandboxing and which theorems a level may cite.
- [Known limits](https://github.com/lmesh91/distill/issues?q=is%3Aissue+is%3Aopen+label%3A%22known+limit%22) and [the roadmap](https://github.com/lmesh91/distill/issues?q=is%3Aissue+is%3Aopen+label%3Aroadmap): issues on GitHub, with a label for each area. What comes first has the label `next`.
- [`docs/bidirectional/DESIGN.md`](docs/bidirectional/DESIGN.md): how a new subject is added, and what Distill reads and leaves out.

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
- `desktop/`: the sandbox as an app, with Lean on the user's computer. Its components are those of `src/lib/`.
- `src/`: the SvelteKit app.
  - `src/lib/document/`: the document as blocks and steps, and its two views.
  - `src/lib/editor/`, `src/lib/math/`: the Document view, hover cards and formulas.
  - `src/lib/lean/`: the language server client and Lean editor extensions.
  - `src/lib/components/`: shared components.
  - `src/lib/platform/`: what differs between the site and the app. Components do not ask where they are.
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

Work begins at `dev`, on a branch of its own, and ends in a pull request to `dev`:

1. `scripts/dev/ci.sh push` sends the branch and opens a pull request, which starts CI. Go on with the next piece. A newer push cancels the run before it.
2. `scripts/dev/ci.sh status` shows the pull requests and what CI says.
3. `scripts/dev/ci.sh land` merges the pull request into `dev`, and only a commit whose CI is green, with the review in it. If `dev` has moved, merge it into the branch, without a rebase, and let CI run again. Never force-push `dev`, and never push to `main`: a person approves what goes there.

Before a build, compile the file that you changed by itself: `lake env lean Distill/….lean` takes seconds. A new module should import only what it uses, since every module after it waits for its imports: `scripts/dev/imports.py` shows the longest chain.

`run.sh NAME COMMAND` runs anything else in the foreground. All of these write to `.dev/timing.tsv` in the main worktree, and `scripts/dev/timing.sh` adds up what each commit waited.

## Review before a merge

**Nothing is merged into `dev` before a reviewer that did not write it has tried to break it.** A change is reviewed as a whole, once it is committed and the light suites pass. The pull request can be opened before, so that CI and the reviewer work at the same time. When the review has no blocker left, `scripts/dev/review.py record COMMIT "what it found"` says so in a commit, with the commit that the reviewer had, and CI checks that this is about the change as it is now. That commit starts CI once more.

1. Start an agent with a fresh context. It gets what the change is meant to do, `CONSTITUTION.md` and the diff. **It does not get the author's reasons why the change is right**, what was tried, or which cases the author has thought of. It works in a copy of its own (`/tmp/review-TOPIC`) and changes nothing in the worktrees.
   The reviewers take turns with these roles. A change to how English is understood gets the second one always, one to what an author can write gets the third one too, and a large change gets two:
   - _Architecture_: patches for one case, two places that have to agree, something that a later feature can break without a test.
   - _Mathematical fidelity_: countermodels, and formulations that mean the same or nearly the same.
   - _A beginner_: somebody in a first proof course, in the browser, who has never seen Lean. Are the words the ones of a textbook? Does the message say what to do?
   - _An adversary_: mutations of the code that no test notices, input that nobody expects, two features at once.
2. It has to attack, and not only to read:
   - **Meaning before the first expression.** Does Lean say what the English says? Later checks compare with what was understood, so they cannot see a mistake there. Try sentences where Lean decides something by itself: numerals, types of variables, unused variables, implicit arguments, words that are taken.
   - **Models.** For a definition or a theorem: the empty type, one element, two elements (where 2 = 0), a type with a strange instance. A wrong model that Lean accepts without `sorry` is the best finding.
   - **The next thing a person does.** Use a new definition in a theorem, with the notation that it introduced. Edit it on the page. Go back to Lean.
   - **Neighbours.** If a mistake is possible in laws, is it possible in assumptions, claims, proofs, instances? Is there one place where it can be ruled out for all of them? Put the claim into every kind of sentence, such as "if P, then Q", "either P or Q" and "for every n, P".
   - **What is hidden.** If something is left out for the reader, does anything below it on the page name it? Are comments, unread text and messages still there?
   - **What is half typed.** Leave out the full stop, make a mistake in the line above, go on typing. Does the page still have the author's text, and only that?
   - **Checks that share code with what they check.** Break the shared part. Does a test notice?
   - **The architecture.** Is this a patch for one case? What will the next feature have to know about it?
3. **A finding is a demonstration**: input that can be run (a file, a countermodel without `sorry`, a mutation, steps in the browser with a screenshot), what happens, and what should happen. An opinion about the architecture names the change that would go wrong. The author runs each one. A real one is fixed before the merge, or becomes an issue if it is not from this change. Each stays as a test.
   Codex reviews as well, when a pull request to `dev` is opened. This comes in addition to the agent and does not replace it: Codex only shows what it thinks is serious. What it finds is answered in its thread, and the thread is resolved when it is fixed or refuted. The check "Codex review" waits for it. If the change is another one by then, comment `@codex review` once, when the agent has no blocker left, and not after every push, since each review uses up Logan's limit. An answer starts no check: run "Codex review" again, or edit the description, which does the same.
4. A fix is reviewed again, at least by a reviewer who only looks at it. CI asks for a record of the last commit that changes anything.
5. **The second blocker of one kind is not patched.** If reviews find the same kind of mistake twice, such as something that Lean decided and the author did not, or Lean on the page that does not check, then the next change makes that kind impossible, or makes it show itself wherever it happens: one place that everything goes through, which refuses what it does not know. A list of cases that are handled is not that. The entry in `REVIEWS.md` names the kind, and the place that rules it out now.

`docs/REVIEWS.md` has a line for each review: what it found, what was real, what it cost, and what somebody else found later that it had missed. **What it missed decides how the next one is done.** When Astra, Logan or anybody else finds something in a change that was reviewed, find out why the review did not: was the role missing, was the attack not on the list, did the instructions lead away from it, or was it tried and misjudged? Write that down there, and change the instructions so that it would be found. If a kind of attack finds nothing in five reviews in a row, take it out.

## Code Review Rules

For Codex, which reviews pull requests to `dev`. It is another model than the one that writes most of the code, so it should not take the reasons in a description or a comment for granted.

- **The worst mistake is a proof that is shown as verified and is not, or a sentence that means something else in Lean than in English.** Look for it first, and give the sentence that shows it.
- A test, threshold, `#guard_msgs` or visual baseline that a change weakens, skips or deletes is always a finding.
- So is a list of cases where one rule could decide, a name of a tactic or printed text that is used to find out what a step means, and new global state in `Distill.*`.
- What the author has supposed, claimed or left open has to stay visible. A step that is not proved is never hidden.
- Say how to see the mistake: input, what happens, and what should happen. Leave the style to the linter.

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
