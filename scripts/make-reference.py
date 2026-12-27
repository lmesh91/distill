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


# Declarations that are not theorems. `Tests/Textbook.lean`, `Tests/Instances.lean` and `Tests/Definitions.lean` check such sentences.
DECLARATIONS = """## Definitions, structures and inductive types

```
distill def even
  Let n be an integer.
  We say that n is even if there exists k such that n = 2 * k.

distill def interval
  An interval consists of integers lo and hi such that lo ≤ hi.

distill def group
  A group is a set G with a binary operation *, an element 1 and a unary operation ⁻¹ such that for all a, b, c ∈ G:
  - (a * b) * c = a * (b * c).
  - a * 1 = a and 1 * a = a.
  - a * a⁻¹ = 1 and a⁻¹ * a = 1.

distill def natural numbers
  The natural numbers are defined inductively by the following rules:
  - 0 is a natural number.
  - If n is a natural number, then its successor S(n) is a natural number.
  These are the only natural numbers.

distill instance
  Let I and J be elements of Interval.
  We define I ≤ J to mean that J.lo ≤ I.lo and I.hi ≤ J.hi.
```

An instance gives a type an operation or a relation that it does not have yet: "We define p + q to be …", "We define the element 0 of Point to be …".

A definition can also say "We define the square of n to be n * n.", "We define Big n to mean that n > 100.", "A subset of B is a set A such that
A ⊆ B." and "We define a function f from ℕ to ℕ by f 0 = 1 and f (n + 1) = (n + 1) * f n."

"""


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
        "## Text between the declarations",
        "",
        "Everything outside of a declaration that no command starts is a comment, written in Markdown: headings, **bold** and _italic_ words, lists, quotations, links, `code`, blocks of code, and formulas in LaTeX between `$` or `$$`. The Document shows it as rich text, and the signs come back where the cursor is. Code view shows it as it is written.",
        "",
        "- In the file, plain text is `-- …`, line by line. Text with a heading, a list, code or a formula of its own is `/- … -/`. Lean reads neither, so text can stand anywhere, also above the imports. A comment that you wrote yourself keeps its form.",
        "- Lean says what a command can start with, so commands that you have made with `syntax` or `macro` are no text. To write a comment that starts with such a word, put `-- ` before it. A comment stays one, whatever you change in it. Under a declaration in Lean, leave an empty line first, since a line right below can still be a part of it.",
        "- A formula in a comment is LaTeX, so `\\inf` stays as it is there. In sentences and in proofs, it becomes the symbol.",
        "- Comments inside of a proof are shown as they are written.",
        "",
        "## Statements",
        "",
        "- `Let x ∈ A.`, `Let n be an integer.`, `Let A, B, and C be sets.`, `Let f : ℤ → ℤ be given by f(n) = 2n + 1.`",
        "- `Let m be n^2.`, `Let X be the range of f.` give a name to a value. So does `Let m = n^2.`",
        "- `Let A be a set of even integers.`, `Let A be the set of all integers n such that n is even.`",
        "- With `import Distill.Course`: `f(X)` and `f⁻¹(Y)` are the image and the preimage of a set, and `Aᶜ` is everything that is not in `A`.",
        "- `Suppose that P.`, `Suppose P and Q.`",
        "- `Then P.`, or only `P.` The last sentence is what the theorem says.",
        "",
        *DECLARATIONS.split("\n")[:-1],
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
