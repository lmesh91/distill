#!/usr/bin/env python3
"""Write `docs/sentences.md`: the sentences that Distill reads. The forms come from `Wordings.lean`, which the parser is made
from, and the examples from `tests/student/proofs.txt`, which `Tests/StudentProofs.lean` checks. With `--check`, fail if the page
is not up to date."""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGE = ROOT / "docs/sentences.md"
WORDINGS = ROOT / "lean/Distill/English/Wordings.lean"
PROOFS = ROOT / "tests/student/proofs.txt"

# What stands for something else in a form.
SLOTS = {
    "claim": "a statement: `x ∈ A`, `n is even`, `there is an integer k such that n = 2k`",
    "goal": "a statement that is left to show",
    "facts": "one or more statements: `P`, `P and Q`, `P, Q, and R`",
    "reason": "`by` and a name: `by the definition of subset`, `by arithmetic`, `by sum of evens`",
    "notes": "remarks in parentheses: `(by arithmetic)`, `(since x ∈ A)`",
    "described": "an object and what it is: `x ∈ A`, `an even integer n`, `a set A such that A ⊆ B`",
    "description": "what something is: `an integer`, `an odd natural number`",
    "objects": "names: `x`, `x and y`",
    "object": "a name",
    "calculation": "a chain: `a = b (since P) = c`, `a < b ≤ c`",
}

# Proofs that show most of the forms, one for each kind of proof.
EXAMPLES = [
    ("A direct proof", "sum of evens"),
    ("The contrapositive", "square even"),
    ("Cases", "n squared plus n"),
    ("Two sets are equal", "distributive sets"),
    ("Sets that are listed", "two element subset"),
]


def forms() -> list[tuple[str, list[str]]]:
    """The forms in each section of `Wordings.lean`."""
    text = WORDINGS.read_text()
    sections = []
    for part in re.split(r"^/-! ## ", text, flags=re.MULTILINE)[1:]:
        title, body = part.split(" -/", 1)
        found = re.findall(r'^(?:scoped )?wording (?:\([^)]*\) )?Move\.\w+\s+"((?:[^"\\]|\\.)*)"', body, re.MULTILINE)
        sections.append((title, [readable(form) for form in found]))
    return sections


def readable(form: str) -> str:
    # `!(a|b)` only keeps the parser from another reading, and `~` is where an adverb such as "clearly" can be.
    form = re.sub(r"!\([^()]*\)", "", form)
    form = re.sub(r"\s+", " ", form.replace("~", " "))
    return re.sub(r"\s+([,.:])", r"\1", form).strip()


def examples() -> dict[str, str]:
    found = {}
    for part in PROOFS.read_text().split("=== ")[1:]:
        head, body = part.split("\n", 1)
        kind, name = head.split(" ", 1)
        if kind == "ok":
            found[name] = body.rstrip()
    return found


def page() -> str:
    proofs = examples()
    out = [
        "# The sentences that Distill reads",
        "",
        "<!-- Made by scripts/make-reference.py. Change lean/Distill/English/Wordings.lean and run it again. -->",
        "",
        "A file that is written in English begins with",
        "",
        "```lean",
        "import Distill",
        "open Distill Distill.Set Distill.English",
        "```",
        "",
        "A theorem has a title, its statement, `proof`, and the sentences of the proof. Each sentence ends with a full stop. What",
        "belongs to a case or to a part of the proof is indented under its first sentence. To see whether a file is verified, run",
        "`lake exe distill verify FILE.lean`: see [the command line](command-line.md).",
        "",
        "## Examples",
        "",
        "Each of these is checked by a test. Words such as \"even\" are not built in: a file or one that it imports defines them. See",
        "[a project of your own](new-project.md), and `scripts/survey/corpus/Preliminaries.lean` for many more.",
        "",
    ]
    for title, name in EXAMPLES:
        out += [f"{title}:", "", "```", f"distill theorem {name}", proofs[name], "```", ""]
    out += [
        "## Statements",
        "",
        "- `Let x ∈ A.`, `Let n be an integer.`, `Let A, B, and C be sets.`, `Let f : ℤ → ℤ be given by f(n) = 2n + 1.`",
        "- `Suppose that P.`, `Suppose P and Q.`",
        "- `Then P.`, or only `P.` The last sentence is what the theorem says.",
        "",
        "## Sentences of a proof",
        "",
        "In a form, `(a|b)` is one of the two, and `[a]` can be left out. A sentence can also begin with a small letter after another",
        "one, as in `Then P, so Q.`, and have an adverb, such as `clearly`. In braces is what the writer fills in:",
        "",
    ]
    out += [f"- `{{{slot}}}`: {meaning}" for slot, meaning in SLOTS.items()]
    out.append("")
    for title, lines in forms():
        out += [f"### {title}", ""]
        out += [f"- `{line}`" for line in lines]
        out.append("")
    return "\n".join(out)


def main() -> int:
    text = page()
    if "--check" in sys.argv[1:]:
        if PAGE.exists() and PAGE.read_text() == text:
            return 0
        print("docs/sentences.md is not up to date. Run scripts/make-reference.py.")
        return 1
    PAGE.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
