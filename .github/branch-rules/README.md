# Rules of the branches

| Branch | What a pull request needs                                                   |
| ------ | --------------------------------------------------------------------------- |
| `main` | An approval by one person. It gets what is on `dev`, as a merge commit      |
| `dev`  | Green CI, with an AI review of exactly this change. No approval by a person |

GitHub does not read these files. Somebody with admin rights applies the rules of `dev` with

```bash
gh api -X PUT repos/lmesh91/distill/branches/dev/protection --input .github/branch-rules/dev.json
```

or under Settings → Branches: require a pull request with 0 approvals, require the checks "CI passed" and "AI review" and an up-to-date branch, and allow neither force pushes nor deletion. Without the last one, GitHub deletes `dev` when it is merged into `main`.

The rules of `main` do not ask for CI. Whoever approves looks at it, and at the packages of the desktop app, which are tested in a pull request from `dev`.
