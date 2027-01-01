#!/usr/bin/env python3
"""Whether the change that is merged into `dev` is the one that was reviewed.

    review.py record COMMIT "what it found"   after a review of COMMIT without blockers: an empty commit that says so
    review.py check BASE                      what CI asks: has exactly this been reviewed?
    review.py codex BASE < COMMENTS           the same for Codex, from the comments of the pull request: exit code 3 if its review can still come

Both reviews name the commit that the reviewer had, which is not always the last one. After it, nothing may have changed but docs/REVIEWS.md and what came with a
merge of `dev` that Git can do by itself. A conflict that somebody has resolved needs another review, and so does a
rebase, since the reviewed commit is gone then. So merge `dev` into a branch, and do not rebase it.
The record is a statement of the author, as a signature is. It shows a review that was forgotten, not one that was made up."""

import json
import re
import subprocess
import sys

LEDGER = "docs/REVIEWS.md"
EVERYTHING_ELSE = ["--", ":(top)", f":(top,exclude,literal){LEDGER}"]
TRAILER = re.compile(r"^AI-review: ([0-9a-f]{40}) no blocker$", re.MULTILINE)

# Codex keeps one comment up to date, and this is how it begins. Text that it quotes comes later.
STATE = re.compile(r"<!-- codex-pull-request-review-summary -->\s*<!-- codex-review-state:v1 (\{.*\}) -->")
CODEX = ("chatgpt-codex-connector[bot]", "Bot")


def run(*args: str, given: str = "") -> subprocess.CompletedProcess:
    """Runs Git. What somebody typed is `given` on standard input and never an argument, since Git takes a name such as `--all` for an option."""
    return subprocess.run(["git", *args], input=given, capture_output=True, text=True)


def git(*args: str, given: str = "") -> str:
    done = run(*args, given=given)
    if done.returncode != 0:
        sys.exit(f"git {' '.join(args[:3])}: {done.stderr.strip()}")
    return done.stdout.strip()


def commit(name: str) -> str:
    """The hash of a commit that somebody has named"""
    found = run("cat-file", "--batch-check=%(objecttype) %(objectname)", given=f"{name}^{{commit}}").stdout
    hash = re.fullmatch(r"commit ([0-9a-f]{40})\n", found)
    return hash[1] if hash else sys.exit(f"There is no commit {name!r} here.")


def conflicts(output: str) -> set[str]:
    """The files that `git merge-tree` could not merge: lines of mode, object, stage, a tab and the name, up to an empty line"""
    return {line.split("\t", 1)[1] for line in output.split("\n\n")[0].split("\n")[1:] if "\t" in line}


def is_what_was_reviewed(reviewed: str, start: str) -> bool:
    """Whether HEAD is `reviewed`, with `start` merged into it by Git alone."""
    if run("merge-base", "--is-ancestor", reviewed, "HEAD").returncode != 0:
        return False
    merged = run("merge-tree", "--write-tree", reviewed, start)
    if merged.returncode != 0 and conflicts(merged.stdout) != {LEDGER}:
        return False
    return run("diff", "--quiet", "--no-ext-diff", "--ignore-submodules=none", merged.stdout.split()[0], "HEAD", *EVERYTHING_ELSE).returncode == 0


def codex_reviews(comments: list) -> list[dict]:
    """What Codex says of its reviews of code and of security, which are both in one comment"""
    reviews = []
    for comment in comments:
        user = comment.get("user") or {}
        state = STATE.match(comment.get("body") or "") if (user.get("login"), user.get("type")) == CODEX else None
        said = json.loads(state[1]) if state else {}
        reviews += [{"kind": kind, **review} for kind, review in said.items() if isinstance(review, dict) and re.fullmatch("[0-9a-f]{40}", str(review.get("commit_sha")))]
    return reviews


def codex(start: str) -> int:
    try:
        # `gh api --paginate --slurp` gives a list of pages.
        reviews = codex_reviews([comment for page in json.load(sys.stdin) for comment in page])
    except (ValueError, TypeError, AttributeError) as e:
        print(f"The comments cannot be read: {e}")
        return 3
    # Anything but a clear no is a yes, once a review is done. Nothing is left open in an earlier version either.
    found = [review for review in reviews if review.get("status") == "completed" and review.get("has_unresolved_findings") is not False]
    for review in found:
        print(f"Something that Codex found in {review['commit_sha'][:7]} is still open. Fix it, or answer in its thread and resolve that, and comment `@codex review`.")
    about_this = [review for review in reviews if is_what_was_reviewed(review["commit_sha"], start)]
    if not any(review["kind"] == "code_review" and review.get("status") == "completed" for review in about_this):
        print("Codex has not reviewed this change yet. If it does not start by itself, comment `@codex review` on the pull request.")
        return 3
    if any(review in found for review in about_this):
        return 1
    print("Codex has reviewed this change, and nothing that it found is open.")
    return 0


def main() -> int:
    if [*sys.argv[1:2], len(sys.argv)] not in (["record", 4], ["check", 3], ["codex", 3]):
        print(__doc__)
        return 2
    if sys.argv[1] == "record":
        if git("status", "--porcelain"):
            print("Commit first: the review is about what is committed.")
            return 1
        reviewed = commit(sys.argv[2])
        if run("merge-base", "--is-ancestor", reviewed, "HEAD").returncode != 0:
            print("The reviewed commit is not in this branch any more, after a rebase or an amended commit.")
            return 1
        # On one line, since a report that somebody pastes can hold a record of another commit.
        message = " ".join(sys.argv[3].split())
        git("commit", "--allow-empty", "--cleanup=verbatim", "--file=-", given=f"Review: {message}\n\nAI-review: {reviewed} no blocker\n")
        if TRAILER.findall(git("log", "-1", "--format=%B")) != [reviewed]:
            sys.exit("The commit does not hold the record. A hook or a setting of Git has changed its message.")
        print(git("log", "-1", "--format=%h %s"))
        if run("diff", "--quiet", reviewed, "HEAD", *EVERYTHING_ELSE).returncode != 0:
            print("There are changes after the reviewed commit. Unless they came with a merge of dev, CI will ask for another review.")
        return 0
    # What of `dev` is in this branch
    start = run("merge-base", commit(sys.argv[2]), "HEAD").stdout.strip()
    if not start:
        sys.exit("This branch and dev have no commit in common here. If the clone is shallow, run: git fetch --unshallow")
    if sys.argv[1] == "codex":
        return codex(start)
    records = TRAILER.findall(git("log", "--format=%B", f"{start}..HEAD"))
    if any(is_what_was_reviewed(reviewed, start) for reviewed in records):
        print("This change is the one that was reviewed.")
        return 0
    print("The branch has changed since its review." if records else "No review is recorded.")
    print(
        'Let an agent with a fresh context attack the change as it is now (AGENTS.md, "Review before a merge"), and then run\n'
        '    python3 scripts/dev/review.py record COMMIT "what it found"'
    )
    return 1


if __name__ == "__main__":
    sys.exit(main())
