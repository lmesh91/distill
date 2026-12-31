#!/usr/bin/env python3
"""Whether the change that is merged into `dev` is the one that was reviewed.

    review.py record "what the review found"   after a review without blockers: an empty commit that says so
    review.py check BASE                       what CI asks: is there such a commit for exactly this change?

The record names the change by a hash of its diff, and not by a commit. So a merge of `dev` into the branch, or a rebase,
does not ask for another review, and one changed character does. Only docs/REVIEWS.md can change after the review.
It is a statement of the author, as a signature is. It shows a review that was forgotten, not one that was made up."""

import hashlib
import re
import subprocess
import sys

LEDGER = "docs/REVIEWS.md"
TRAILER = re.compile(r"^AI-review: ([0-9a-f]{64}) no blocker$", re.MULTILINE)


def git(*args: str) -> bytes:
    return subprocess.run(["git", *args], capture_output=True, check=True).stdout


def change(base: str, head: str = "HEAD") -> str:
    """A hash of what `head` changes since it left `base`. Where in a file a change is, is not a part of it."""
    start = git("merge-base", base, head).decode().strip()
    settings = ["-c", "diff.noprefix=false", "-c", "diff.mnemonicPrefix=false", "-c", "core.quotePath=true"]
    diff = git(
        *settings, "diff", "--binary", "--full-index", "--no-renames", "--no-color", "--no-ext-diff", "--no-textconv",
        "--diff-algorithm=myers", "-U3", start, head, "--", ".", f":(exclude){LEDGER}",
    )
    # Changed lines begin with "+", "-" or " ", so these two are never a part of a file.
    lines = [b"@@" if line.startswith(b"@@ ") else line for line in diff.split(b"\n") if not line.startswith(b"index ")]
    return hashlib.sha256(b"\n".join(lines)).hexdigest()


def is_reviewed(base: str, head: str = "HEAD") -> bool:
    messages = git("log", "--format=%B", f"{base}..{head}").decode()
    return change(base, head) in TRAILER.findall(messages)


def main() -> int:
    if len(sys.argv) != 3 or sys.argv[1] not in ("record", "check"):
        print(__doc__)
        return 2
    if sys.argv[1] == "record":
        if git("status", "--porcelain"):
            print("Commit first: the review is about what is committed.")
            return 1
        message = f"Review: {sys.argv[2]}\n\nAI-review: {change('origin/dev')} no blocker"
        git("commit", "--allow-empty", "-m", message)
        print(git("log", "-1", "--format=%h %s").decode().strip())
        return 0
    if is_reviewed(sys.argv[2]):
        print("This change is the one that was reviewed.")
        return 0
    print(
        "No review is recorded for this change as it is now. Let an agent with a fresh context attack it "
        "(AGENTS.md, \"Review before a merge\"), and then run: python3 scripts/dev/review.py record \"what it found\""
    )
    return 1


if __name__ == "__main__":
    sys.exit(main())
