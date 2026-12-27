# Reviewing this branch

For contributors who have worked on `main` and have not followed `lmesh/scaling`. It is far too large to be read line by line, and it does not have to be. This says what is new, what it does to your part, and what is worth your time.

## What is new

Before, Distill translated finished Lean proofs into English. Now a document can be written in English, in Lean or in both, and each side is made from the other. Lean checks everything: an English proof is only "Verified" if the Lean that it stands for is.

This is meant to become an alpha: first for other contributors, then for people who know mathematics, and at the beginning of the spring semester for professors who teach Reasoning and Proof and for their students. There is also a desktop app now, for Windows, macOS and Linux, in which Lean runs in a sandbox ([docs/desktop.md](desktop.md)).

Try it before you read code: [open it in a Codespace](try-it.md), [install the app](install.md), or run `npm run relay` and `npm run dev` and open `/app/lean`. The **?** opens a document that shows everything. Or choose "Blank document", type `/`, and write

```
distill theorem subset of a union
  Let A, B and C be sets. Suppose that A ⊆ B.
  Then A ⊆ B ∪ C.
proof
  Let x ∈ A.
  Since A ⊆ B, x ∈ B.
  Therefore, x ∈ B ∪ C.
```

Then break it: delete the line with "Since", or claim that A ⊆ C. If a sentence is not read that you find ordinary, File → Report a problem… opens an issue with it.

Text outside of the theorems is Markdown with LaTeX, and a comment in the Lean file.

## What it does to your part

| Part                                 | What changes                                                                                                                                          |
| ------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| Accounts, profiles, progress, admin  | Nothing. No table, route or API has changed                                                                                                           |
| Submissions and sandboxing           | Nothing                                                                                                                                               |
| `hooks.server.ts`, `/e2e-lean`       | The editor without sign-in, for browser tests. It only exists if the server was started with `DISTILL_E2E=1`. **Worth a careful look**                |
| Level pages                          | They use the new editor and link a theorem to the level that proves it. Stored levels, saved work and verification have the format that they had      |
| Lean definitions                     | `Distill.Definitions.Sets` is now `Distill.Library.Sets`, and comes with `import Distill`. A stored level that imports the old name has to be changed |
| Translation (`Distill.Informalizer`) | Replaced by `Distill.Informalize`                                                                                                                     |
| Desktop app (`desktop/`)             | New. It uses the components of the site, and adds files, drafts and the sandbox. Its workflow, `desktop.yaml`, only runs for changes to it            |
| Licence                              | New: Apache 2.0, as Lean and Mathlib. **Everybody who has written a part of `main` has to agree to that before this is merged**                       |
| Relay                                | It accepts one more host, for Codespaces                                                                                                              |

## What to read

About a third of the added lines are tests, a tenth is documentation, and most of that is generated (`docs/mathlib`). In this order, each step makes sense without the next:

1. [`CONSTITUTION.md`](../CONSTITUTION.md), two pages: what may never happen.
2. [`docs/bidirectional/ARCHITECTURE.md`](bidirectional/ARCHITECTURE.md): how the pieces fit together.
3. The part next to yours:
   - **App and design:** `src/lib/components/EnglishEditor.svelte`, `LeanEditor.svelte`, `src/routes/app/lean/+page.svelte`.
   - **Editor logic:** `src/lib/document/`, beginning with `hybridDocument.ts`. The page never decides what is verified.
   - **Lean:** `lean/Distill/English/Wordings.lean`, a list of the sentences for each step, and `lean/Distill/Core/Moves.lean`. Then `Statement.lean`.
   - **Server and security:** the two rows above that say so.
4. [`docs/scaling/REVIEWS.md`](scaling/REVIEWS.md), if you want to know what has been attacked already and what was found.

The best review is a proof from a course that Distill gets wrong: one that it calls verified and should not, or an ordinary sentence whose message does not help. `lake exe distill verify FILE.lean` gives the same answer as the page.

## What nobody has tried yet

- No person has installed the app on Windows or macOS. The tests of the packages run there, on machines of GitHub.
- Nobody has attacked the sandbox on Windows. On all three systems, treat a document from a stranger as a program from a stranger.
- No student has written a proof in it. The sentences come from textbooks, homework and lists, and the first users will write others.
- Real numbers are not there. `docs/scaling/BOTTLENECKS.md` says what else will be in the way later.

## Checking it yourself

```sh
npm install && npm run test && npm run check && npm run lint
cd lean && lake test
```

CI runs these, the browser suites and Mathlib's part for each push. The first `lake build` takes about ten minutes.

## After the merge

- Search the `levels` collection for `Distill.Definitions`.
- Run `lake build` on the machine that checks submissions, before the app is deployed.
- `docs/scaling/DESIGN.md` has the roadmap. Its parts depend on each other only where it says so.
