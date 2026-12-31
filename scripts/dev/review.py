#!/usr/bin/env python3
"""Whether the change that is merged into `dev` is the one that was reviewed.

    review.py record "what the review found"   after a review of HEAD without blockers: an empty commit that says so
    review.py check BASE                       what CI asks: has exactly this been reviewed?

The record names the commit that was reviewed. After it, nothing may have changed but docs/REVIEWS.md and what came with a
merge of `dev` that Git could do by itself. A conflict that somebody has resolved needs another review, and so does a
rebase, since the reviewed commit is gone then. So merge `dev` into a branch, and do not rebase it.
It is a statement of the author, as a signature is. It shows a review that was forgotten, not one that was made up."""

import re
import subprocess
import sys

EVERYTHING_ELSE = ["--", ":(top)", ":(top,exclude)docs/REVIEWS.md"]
TRAILER = re.compile(r"^AI-review: ([0-9a-f]{40}) no blocker$", re.MULTILINE)


def run(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *args], capture_output=True, text=True)


def git(*args: str) -> str:
    done = run(*args)
    if done.returncode != 0:
        sys.exit(f"git {' '.join(args[:3])}: {done.stderr.strip()}")
    return done.stdout.strip()


def is_what_was_reviewed(reviewed: str, start: str) -> bool:
    """Whether HEAD is `reviewed`, with `start` merged into it by Git alone."""
    if run("merge-base", "--is-ancestor", reviewed, "HEAD").returncode != 0:
        return False
    merged = run("merge-tree", "--write-tree", reviewed, start)
    if merged.returncode != 0:
        return False
    return run("diff", "--quiet", "--no-ext-diff", "--ignore-submodules=none", merged.stdout.split()[0], "HEAD", *EVERYTHING_ELSE).returncode == 0


def main() -> int:
    if len(sys.argv) != 3 or sys.argv[1] not in ("record", "check"):
        print(__doc__)
        return 2
    if sys.argv[1] == "record":
        if git("status", "--porcelain"):
            print("Commit first: the review is about what is committed.")
            return 1
        git("commit", "--allow-empty", "-m", f"Review: {sys.argv[2]}\n\nAI-review: {git('rev-parse', 'HEAD')} no blocker")
        print(git("log", "-1", "--format=%h %s"))
        return 0
    # What of `dev` is in this branch
    start = git("merge-base", sys.argv[2], "HEAD")
    records = TRAILER.findall(git("log", "--format=%B", f"{start}..HEAD"))
    if any(is_what_was_reviewed(reviewed, start) for reviewed in records):
        print("This change is the one that was reviewed.")
        return 0
    print("The branch has changed since its review." if records else "No review is recorded.")
    print(
        'Let an agent with a fresh context attack the change as it is now (AGENTS.md, "Review before a merge"), and then run\n'
        '    python3 scripts/dev/review.py record "what it found"'
    )
    return 1


if __name__ == "__main__":
    sys.exit(main())
