# Helping with Distill

Distill is an alpha. What helps most now is to use it, and to say where it got in the way.

## Without code

Write a proof that you would hand in for homework, and see how far it is read. [Your first proof](docs/first-proof.md) shows how. If a sentence is not read, a message does not help, or something on the page is wrong, [open an issue](https://github.com/lmesh91/distill/issues/new/choose). "Report a problem" on the page and in the app fills in most of it, and shows you what it sends.

The most serious mistake that Distill can make is a **sentence that says something else in Lean than in English**. If you find one, please report it even if you are not sure.

## With code

1. Read [the constitution](CONSTITUTION.md). It is short, and it comes before everything else here. Then [how the parts fit together](docs/bidirectional/ARCHITECTURE.md).
2. Set up Lean and Node as in [the README](README.md#lean). For the editor by itself, without accounts and a database: `scripts/try/prepare.sh`, then `scripts/try/start.sh`.
3. For anything larger than a small fix, open an issue first, so that nobody does the same work twice.

Good places to begin:

| What                                            | Where                                                                                                                 |
| ----------------------------------------------- | --------------------------------------------------------------------------------------------------------------------- |
| A word for something, such as "disjoint"        | One line in `lean/Distill/Course.lean` or `lean/Distill/Library/Base.lean`: `distill adjective "disjoint from {B}" …` |
| Another way to say a step of a proof            | One line in `lean/Distill/English/Wordings.lean`                                                                      |
| A proof from a course that should be read as is | `lean/Tests/OrdinaryHomework.lean`                                                                                    |
| What it cannot do yet                           | [Known issues](KNOWN_ISSUES.md), and [what will hold it back](docs/scaling/BOTTLENECKS.md)                            |

A new word or wording also works the other way round, from Lean to English, or a test says so.

### Before a pull request

```bash
cd lean && lake test          # all Lean suites
npm run test && npm run check
npx eslint . && npx prettier --write FILES   # the files that you changed
npm run build && npm run test:browser
```

- Each fix has a test that failed before it.
- No test, threshold or picture is changed to make something pass. If a picture has to change, show the new one in the pull request.
- Try to break it: write the sentences next to yours, and see that Lean says the same as the English. [The guidelines](AGENTS.md#review-before-a-push) have a list of ways to attack a change that have found something before.

What you contribute is under the [Apache License 2.0](LICENSE), like the rest.
