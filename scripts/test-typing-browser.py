#!/usr/bin/env python3
"""
What an author types stays as typed, whatever Lean says about it.

Types unfinished tactics and sentences one key at a time, waits for Lean's answer after each
prefix, and checks after every answer that:
  - the text in the editor is the text that was typed, on the same line, with the cursor behind it;
  - the source has the typed text and no other change;
  - no other step of the view turned into a placeholder.

Every case runs at one position: the start, middle or end of a proof, inside a section, over the
closing `sorry`, or in an empty document; in Code, Split or Document view.

Pass part of a case's name to run only the cases that contain it. KEEP_GOING=1 reports every
failure instead of stopping at the first.
"""

import difflib
import os
import re
import sys
import time
from pathlib import Path

from servers import running_servers

from playwright.sync_api import sync_playwright

from test_browser import launch_browser

ROOT = Path(__file__).resolve().parent.parent
HEAD = "import Distill\nopen Distill Distill.Set Distill.English\n\n"

ENGLISH = HEAD + """distill theorem two subsets
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Let x ∈ C.
  Since C ⊆ A and x ∈ C, x ∈ A.
  Since C ⊆ B and x ∈ C, x ∈ B.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B.
"""

ENGLISH_CASES = HEAD + """distill theorem or swap
  Let P and Q be propositions.
  Suppose that P ∨ Q.
  Then Q ∨ P.
proof
  Since P ∨ Q, we consider two cases.
  Case P holds.
    Since P, Q ∨ P.
  Case Q holds.
    Since Q, Q ∨ P.
"""

UNFINISHED = HEAD + """distill theorem inter left
  Let A and B be sets.
  Then A ∩ B ⊆ A.
proof
  Let x ∈ A ∩ B.
"""

UNFINISHED_SECTION = HEAD + """distill theorem in a section
  Let A, B, and C be sets.
  Suppose that A ⊆ B and B ⊆ C.
  Then A ⊆ C.
proof
  We show that A ⊆ B.
    Let x ∈ A.
  Let y ∈ A.
  Since A ⊆ B and y ∈ A, y ∈ B.
  Since B ⊆ C and y ∈ B, y ∈ C.
"""

LEAN = HEAD + """theorem two_subsets {α : Type} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) :
    C ⊆ A ∩ B := by
  intro x hx
  have hA : x ∈ A := hCA x hx
  have hB : x ∈ B := hCB x hx
  exact ⟨hA, hB⟩
"""

LEAN_CASES = HEAD + """theorem or_swap (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp =>
    exact Or.inr hp
  | inr hq =>
    exact Or.inl hq
"""

LEAN_SECTION = HEAD + """theorem nested {α : Type} {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C := by
  have hAC : A ⊆ C := by
    intro x hx
    exact hBC x (hAB x hx)
  exact hAC
"""

EMPTY = HEAD + "\n"

# Prefixes that Lean reads differently from each other: `|` marks a pause.
HAVE = "hav|e| h9| :| x ∈| A| :=| by| ex|act| hx"
RCASES = "rc|ases| hq9| with| ⟨|a, b|⟩"
SHORT = "in|t|ro| y"
CASES = "cases| h9| with"
SENTENCE = "Si|nce| x ∈ C|,| x ∈| C|."
CLAIM = "We ha|ve| that| x|."

#: name, source, view, the line to start from, how to start there, the indentation, what to type
CASES_TO_RUN = [
    ("code english start", ENGLISH, "code", ":= by", "below", "  ", HAVE),
    ("code english middle", ENGLISH, "code", "hxA", "below", "  ", HAVE),
    ("code english middle above", ENGLISH, "code", "hxA", "above", "  ", SHORT),
    ("code english end", ENGLISH, "code", "⟨hxA, hxB⟩", "below", "  ", RCASES),
    ("code english over a step", ENGLISH, "code", "hxA", "over", "  ", HAVE),
    ("split english middle", ENGLISH, "split", "hxA", "below", "  ", RCASES),
    ("split english end", ENGLISH, "split", "⟨hxA, hxB⟩", "below", "  ", CASES),
    ("code english case start", ENGLISH_CASES, "code", "rcases", "below", "  ", CASES),
    ("code english case over", ENGLISH_CASES, "code", "· ", "over", "  · ", HAVE),
    ("code english case below", ENGLISH_CASES, "code", "· ", "below", "    ", HAVE),
    ("code sorry", UNFINISHED, "code", "  sorry", "over", "  ", "ex|act| hxAB|.le|ft"),
    ("split sorry", UNFINISHED, "split", "  sorry", "over", "  ", HAVE),
    ("code sorry above", UNFINISHED, "code", "  sorry", "above", "  ", RCASES),
    ("code section sorry", UNFINISHED_SECTION, "code", "    sorry", "over", "    ", HAVE),
    ("code lean start", LEAN, "code", "C ⊆ A ∩ B := by", "below", "  ", SHORT),
    ("code lean middle", LEAN, "code", "have hA", "below", "  ", HAVE),
    ("split lean middle", LEAN, "split", "have hA", "below", "  ", RCASES),
    ("code lean end", LEAN, "code", "exact", "below", "  ", CASES),
    ("code lean case", LEAN_CASES, "code", "| inl", "below", "    ", HAVE),
    ("code lean section", LEAN_SECTION, "code", "intro x hx", "below", "    ", HAVE),
    ("document english start", ENGLISH, "document", "proof", "below", "  ", CLAIM),
    ("document english middle", ENGLISH, "document", "x ∈ C, x ∈ A", "below", "  ", SENTENCE),
    ("document english end", ENGLISH, "document", "x ∈ A ∩ B.", "below", "  ", CLAIM),
    ("document english over", ENGLISH, "document", "x ∈ C, x ∈ A", "over", "  ", SENTENCE),
    ("document english tactic", ENGLISH, "document", "Let x ∈ C", "below", "  ", HAVE),
    ("document english case", ENGLISH_CASES, "document", "Since P, Q", "below", "    ", CLAIM),
    ("document lean start", LEAN, "document", "proof", "below", "  ", CLAIM),
    ("document lean middle", LEAN, "document", "have that x ∈ A|x ∈ A", "below", "  ", SENTENCE),
    ("document lean over", LEAN, "document", "x ∈ A ∩ B by|x ∈ A ∩ B.", "over", "  ", SENTENCE),
    ("split document lean middle", LEAN, "split-document", "x ∈ A by|x ∈ A.", "below", "  ", SENTENCE),
    # A whole sentence that checks is shown as Lean in Code view, so this one stops before the end.
    ("code sentence in lean", LEAN, "code", "have hA", "below", "  ", SENTENCE.removesuffix("|.")),
]

EDITOR = {
    "code": ".lean-editor",
    "split": ".lean-editor",
    "document": ".english-editor",
    "split-document": ".english-editor",
}
BUTTON = {"code": "Code", "split": "Split", "document": "Document", "split-document": "Split"}
PLACEHOLDERS = ("[unresolved]", "sorry --")


def wait_answer(page):
    """Wait until Lean has answered about the text as it is now, and the answer is on screen."""
    time.sleep(0.45)
    page.wait_for_function(
        "() => ['Done', 'Ready'].includes(window.__distill.getStatus()) && window.__distill.isCurrent()",
        timeout=40000,
    )
    time.sleep(0.4)


def editor_state(page, view: str) -> dict:
    """The text and the cursor of the editor itself, not of the model behind it."""
    return page.evaluate(
        """(sel) => {
            const el = document.querySelector(sel + ' .cm-content');
            const { state } = (el.cmTile ?? el.cmView).view;
            const head = state.selection.main.head;
            const line = state.doc.lineAt(head);
            return { lines: state.doc.toString().split('\\n'), line: line.number - 1, column: head - line.from };
        }""",
        EDITOR[view],
    )


def source_of(page) -> str:
    return page.evaluate("() => window.__distill.getHybridSource()")


def put_cursor(page, view: str, line: int):
    page.evaluate(
        """([sel, n]) => {
            const el = document.querySelector(sel + ' .cm-content');
            const { view } = el.cmTile ?? el.cmView;
            view.focus();
            view.dispatch({ selection: { anchor: view.state.doc.line(n + 1).to }, scrollIntoView: true });
        }""",
        [EDITOR[view], line],
    )
    time.sleep(0.05)


def type_text(page, text: str):
    for ch in text:
        if ord(ch) < 128:
            page.keyboard.type(ch)
        else:
            page.keyboard.insert_text(ch)
        time.sleep(0.03)


def set_indentation(page, view: str, indent: str):
    """Give the cursor's line, which has only indentation, the indentation `indent`."""
    state = editor_state(page, view)
    current = state["lines"][state["line"]]
    assert not current.strip(), f"expected a new line, got {current!r}"
    for _ in range(state["column"]):
        page.keyboard.press("Shift+ArrowLeft")
    if current != indent:
        if indent:
            page.keyboard.insert_text(indent)
        elif current:
            page.keyboard.press("Backspace")
    else:
        page.keyboard.press("ArrowRight")


def run_case(page, name, source, view, anchor, how, indent, text):
    page.evaluate("(src) => window.__distill.loadSource(src)", source)
    wait_answer(page)
    page.get_by_role("button", name=BUTTON[view], exact=True).click()
    time.sleep(0.2)
    base = editor_state(page, view)["lines"]
    base_source = source_of(page).split("\n")
    at = next(
        (i for i, l in enumerate(base) if i > 1 and any(a in l for a in anchor.split("|"))), None
    )
    assert at is not None, f"no line with {anchor!r} in {base}"
    kept = [l for i, l in enumerate(base) if not (how == "over" and i == at)]

    if how == "over":
        put_cursor(page, view, at)
        for _ in range(len(base[at]) - len(indent)):
            page.keyboard.press("Shift+ArrowLeft")
        row = at
    elif how == "below":
        put_cursor(page, view, at)
        page.keyboard.press("Enter")
        wait_answer(page)
        set_indentation(page, view, indent)
        row = at + 1
    else:
        put_cursor(page, view, at - 1)
        page.keyboard.press("Enter")
        set_indentation(page, view, indent)
        row = at

    typed = indent
    for part in text.split("|"):
        type_text(page, part)
        typed += part
        wait_answer(page)
        state = editor_state(page, view)
        got = state["lines"][state["line"]]
        where = f"[{name}] after typing {typed!r}"
        shown = "\n".join(state["lines"])
        assert got == typed, f"{where}: the line became {got!r}\n{shown}"
        assert state["line"] == row, f"{where}: the cursor moved from line {row} to {state['line']}\n{shown}"
        assert state["column"] == len(typed), f"{where}: the cursor is at column {state['column']}"
        # Steps elsewhere keep what they showed: none of them becomes a placeholder.
        others = [l for i, l in enumerate(state["lines"]) if i != row]
        bad = [l for l in others if any(p in l for p in PLACEHOLDERS) and l not in base]
        assert not bad, f"{where}: other steps became placeholders: {bad}\n{shown}"
        # The Lean for an English step can change with the steps before it (`hA`, or the proof itself).
        is_translated = view in ("code", "split") and "distill theorem" in source
        lost = [] if is_translated else [l for l in kept if l.strip() and l not in others and l.strip() != "sorry"]
        assert not lost, f"{where}: other lines changed: {lost}\n{shown}"
        # The source has the typed line and is otherwise the same.
        source_now = source_of(page).split("\n")
        stored = typed.replace("· ", "  ")
        rows = [i for i, l in enumerate(source_now) if l in (typed, stored)]
        assert rows, f"{where}: the source lost it:\n" + "\n".join(source_now)
        if how == "over" and base[at].strip() != "sorry":
            # Only the step that was typed over is gone, with the steps inside it.
            diff = [l for l in difflib.ndiff(base_source, source_now) if l[0] in "+-"]
            added = [l for l in diff if l[0] == "+"]
            gone = [l for l in diff if l[0] == "-"]
            assert len(added) == 1 and len(gone) <= 2, f"{where}: other steps changed:\n" + "\n".join(diff)
        else:
            rest = any(source_now[:i] + source_now[i + 1 :] == base_source for i in rows)
            diff = [l for l in difflib.ndiff(base_source, source_now) if l[0] in "+-"]
            assert rest, f"{where}: other steps changed in the source:\n" + "\n".join(diff)


def run_empty(page, view: str, lines: list[str]):
    """Write a whole theorem in an empty document, waiting for Lean inside every line."""
    page.evaluate("(src) => window.__distill.loadSource(src)", EMPTY)
    wait_answer(page)
    page.get_by_role("button", name=BUTTON[view], exact=True).click()
    time.sleep(0.2)
    first = len(EMPTY.split("\n")) - 1
    put_cursor(page, view, first)
    for n, line in enumerate(lines):
        if n > 0:
            page.keyboard.press("Enter")
            set_indentation(page, view, line[: len(line) - len(line.lstrip())])
            typed = line[: len(line) - len(line.lstrip())]
        else:
            typed = ""
        rest = line[len(typed) :]
        third = max(1, len(rest) // 3)
        for part in [rest[:third], rest[third : 2 * third], rest[2 * third :]]:
            type_text(page, part)
            typed += part
            wait_answer(page)
            state = editor_state(page, view)
            want = [*lines[:n], typed]
            got = state["lines"][first : first + n + 1]
            assert got == want, f"[{view} empty] typed {want}, shown {got}\n" + "\n".join(state["lines"])
            assert (state["line"], state["column"]) == (first + n, len(typed)), (
                f"[{view} empty] the cursor moved to {state['line']}:{state['column']} after {typed!r}"
            )
            # Text outside of a theorem is stored as a comment.
            assert "\n".join(want) in re.sub(r"/-! (.*) -/", r"\1", source_of(page)), f"[{view} empty] the source lost text:\n{source_of(page)}"
    page.wait_for_function(
        "() => window.__distill.getDiagnostics().length === 0 && window.__distill.getInspection()?.declarations?.[0]?.verification?.status === 'verified'",
        timeout=30000,
    )


EMPTY_CASES = [
    ("empty code", "code", ["theorem typed (P : Prop) (h : P) : P := by", "  have h2 : P := h", "  exact h2"]),
    (
        "empty document",
        "document",
        ["distill theorem typed", "  Let P be a proposition.", "  Suppose that P.", "  Then P.", "proof", "  Therefore, P."],
    ),
]


def take_screenshot(page, name: str):
    """For looking at the result: set SCREENSHOTS to a folder."""
    if folder := os.environ.get("SCREENSHOTS"):
        page.screenshot(path=f"{folder}/{name}.png")


INDENT_START = """import Distill
open Distill Distill.English

distill theorem indented by hand
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Let x ∈ C."""


def run_indentation(page):
    """Indent steps by hand in the Document view, as the proof of the step above them."""
    view = "document"
    page.evaluate("(code) => window.__distill.loadSource(code)", INDENT_START)
    page.get_by_role("button", name="Document", exact=True).click()
    wait_answer(page)
    put_cursor(page, view, len(editor_state(page, view)["lines"]) - 1)
    keys = [
        "Enter", "We show that x ∈ A and x ∈ B.", None,
        "Enter", "Tab", None, "Since C ⊆ A and x ∈ C, x ∈ A.", None,
        "Enter", "Since C ⊆ B and x ∈ C, x ∈ B.", None,
        "Enter", None, "Backspace", None, "Since x ∈ A and x ∈ B, x ∈ A ∩ B.", None,
    ]  # fmt: skip
    for key in keys:
        if key is None:
            wait_answer(page)
        elif key in ("Enter", "Tab", "Backspace"):
            page.keyboard.press(key)
        else:
            type_text(page, key)
    want = """  We show that x ∈ A and x ∈ B.
    Since C ⊆ A and x ∈ C, x ∈ A.
    Since C ⊆ B and x ∈ C, x ∈ B.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B."""
    source = source_of(page)
    assert want in source, f"the steps are not indented as typed:\n{source}"
    status = page.evaluate("() => window.__distill.getStatus()")
    errors = page.locator(".cm-lintRange-error").count()
    assert status == "Done" and errors == 0, f"the indented proof does not check: {status}, {errors}"
    take_screenshot(page, "indented-document")
    # Shift-Tab takes a line out, and Tab puts it back.
    put_cursor(page, view, editor_state(page, view)["line"] - 1)
    page.keyboard.press("Shift+Tab")
    assert "\n  Since C ⊆ B" in source_of(page)
    page.keyboard.press("Tab")
    wait_answer(page)
    assert source_of(page) == source, "Shift-Tab and Tab must cancel out"
    page.get_by_role("button", name="Split", exact=True).click()
    wait_answer(page)
    take_screenshot(page, "indented-split")


def run_insert_menu(page):
    """Write a theorem without typing any code: from the menu, with the keyboard and with the mouse."""
    menu = page.get_by_role("listbox", name="Insert")
    page.evaluate("(code) => window.__distill.loadSource(code)", EMPTY)
    page.get_by_role("button", name="Document", exact=True).click()
    wait_answer(page)
    line = len(EMPTY.split("\n")) - 1
    put_cursor(page, "document", line)
    page.keyboard.press("Tab")
    assert menu.get_by_role("option").all_inner_texts() == [
        "Theorem", "Lemma", "Definition of a property", "Definition of a kind of object", "Definition of an object",
        "Definition of a function", "New words for a property", "Example",
    ]
    page.keyboard.press("Escape")
    assert menu.count() == 0 and source_of(page) == EMPTY, "Escape must close the menu and change nothing"
    page.keyboard.press("Tab")
    page.keyboard.press("ArrowDown")
    page.keyboard.press("Enter")
    wait_answer(page)
    assert page.locator(".cm-distill-placeholder").all_inner_texts() == ["title", "statement", "proof"]
    shown = page.locator(".english-editor .cm-content").inner_text()
    assert "distill" not in shown.split("English", 1)[1], f"the template is shown as code:\n{shown}"
    texts = ["subsets of themselves", "Let A be a set.\nThen A ⊆ A.", "Let x be an element of A."]
    for n, text in enumerate(texts):
        if n > 0:
            page.keyboard.press("Tab")
        page.keyboard.type(text, delay=10)
    wait_answer(page)
    want = """distill lemma subsets of themselves
  Let A be a set.
  Then A ⊆ A.
proof
  Let x be an element of A."""
    assert want in source_of(page), f"the filled template is wrong:\n{source_of(page)}"
    # With the mouse, above what is there.
    put_cursor(page, "document", line)
    page.keyboard.press("Home")
    page.keyboard.press("Enter")
    page.keyboard.press("ArrowUp")
    page.get_by_role("button", name="Insert… (Tab)").click()
    menu.get_by_role("option", name="Example").click()
    assert "distill example\n  <statement>\nproof\n  <proof>\n\ndistill lemma" in source_of(page), source_of(page)


WORDS = HEAD + """@[distill_adjective "even"] def Even (n : Int) : Prop := ∃ k, n = 2 * k
@[distill_phrase "{1} and {2} are disjoint"] def Disjoint (A B : Set α) : Prop := A ∩ B = ∅
theorem from_lean (n : Int) (h : Even n) : Even n := by
  exact h

distill theorem from english
  Let n be an even integer.
  Then n is even.
proof
  Therefore, n is even.
"""


def run_hover_words(page):
    """The words of concepts are explained in statements, steps and goals, whoever wrote them."""
    page.evaluate("(code) => window.__distill.loadSource(code)", WORDS)
    page.get_by_role("button", name="Document", exact=True).click()
    wait_answer(page)
    words = page.locator(".cm-distill-hoverable", has_text="even")
    # Once in the definition, then in the theorems: two statements and two proofs.
    lines = page.locator(".cm-line:has(.cm-distill-hoverable)").all_inner_texts()
    assert words.count() == 7, f"lines with words that can be hovered: {lines}"
    for n in range(words.count()):
        page.mouse.move(4, 4)
        page.wait_for_selector(".cm-distill-hover-card", state="detached")
        box = words.nth(n).bounding_box()
        page.mouse.move(box["x"] + 8, box["y"] + box["height"] / 2)
        page.mouse.move(box["x"] + 10, box["y"] + box["height"] / 2, steps=3)
        card = page.locator(".cm-distill-hover-card", has_text="if there exists")
        card.wait_for(timeout=5000)
        assert "Even" in card.inner_text()


DEFINITIONS = HEAD + """@[distill_name even number, distill_adjective "even"]
def even_number (n : Int) : Prop := ∃ k, n = 2 * k

@[distill_operation "square of {n}"]
def square (n : Int) : Int := n * n

@[distill_name factorial]
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

@[distill_name upper bound, distill_noun "upper bound of {S}"]
def upper_bound (S : Set Nat) (m : Nat) : Prop := ∀ x, x ∈ S → x ≤ m

@[distill_name doubling]
def double (n : Nat) : Nat := n + n

def Small (n : Nat) : Prop := n ≤ 10

distill phrase "{a} and {b} are equally even" (a b : Nat) := 2 ∣ a + b

distill adjective "inhabited" (A : Set α) := ∃ x, x ∈ A
"""


def run_definitions(page):
    """Every form of definition reads as sentences, and stays so while it is edited."""
    page.evaluate("(code) => window.__distill.loadSource(code)", DEFINITIONS)
    page.get_by_role("button", name="Document", exact=True).click()
    wait_answer(page)
    lines = editor_state(page, "document")["lines"]
    assert page.locator(".cm-distill-callout-badge-def").count() == 8, "\n".join(lines)
    ends = [i for i, line in enumerate(lines) if line.startswith("  We ")]
    assert len(ends) == 8, "\n".join(lines)
    for i in ends:
        put_cursor(page, "document", i)
        for key in ["Backspace", "."]:
            page.keyboard.press(key)
            wait_answer(page)
            shown = editor_state(page, "document")["lines"]
            want = [*lines[:i], lines[i][:-1] if key == "Backspace" else lines[i], *lines[i + 1 :]]
            assert shown == want, "\n".join(difflib.ndiff(want, shown))
    assert not re.search(r":=|@\[|=>", "\n".join(lines)), "\n".join(lines)
    page.wait_for_function("() => window.__distill.getToolbarStatus() === 'Verified'", timeout=15000)
    source = source_of(page)
    assert not re.search(r"(?:^def )|@\[", source, re.M), f"not all definitions became English:\n{source}"


LATEX = r"""\begin{theorem}[Two subsets]\label{two}
Let $A$, $B$, and $C$ be sets. Suppose that $C \subseteq A$ and $C \subseteq B$. Then $C \subseteq A \cap B$.
\end{theorem}
\begin{proof} % the usual way
Let $x \in C$.
Since $C \subseteq A$ and $x \in C$, $x \in A$.
Since $C \subseteq B$ and $x \in C$, $x \in B$.
Since $x \in A$ and $x \in B$, $x \in A \cap B$. \qedhere
\end{proof}"""


def paste(page, text: str):
    page.evaluate(
        """(text) => {
            const data = new DataTransfer();
            data.setData('text/plain', text);
            const options = { clipboardData: data, bubbles: true, cancelable: true };
            document.activeElement.dispatchEvent(new ClipboardEvent('paste', options));
        }""",
        text,
    )


def run_pasted_latex(page):
    """A theorem that is copied from a LaTeX file is one here, with its proof."""
    page.evaluate("(code) => window.__distill.loadSource(code)", EMPTY)
    page.get_by_role("button", name="Document", exact=True).click()
    wait_answer(page)
    put_cursor(page, "document", len(editor_state(page, "document")["lines"]) - 1)
    paste(page, LATEX)
    wait_answer(page)
    text = "\n".join(editor_state(page, "document")["lines"])
    assert "Suppose that C ⊆ A and C ⊆ B." in text and not re.search(r"[$\\%]", text), text
    page.wait_for_function("() => window.__distill.getToolbarStatus() === 'Verified'", timeout=15000)


def run_tests(only: str):
    failures = []
    with running_servers("typing") as url:
        with sync_playwright() as p:
            browser = launch_browser(p)
            page = browser.new_page(viewport={"width": 1440, "height": 900})
            page.goto(url, wait_until="networkidle")
            wait_answer(page)
            jobs = [(c[0], lambda c=c: run_case(page, *c)) for c in CASES_TO_RUN]
            jobs += [(n, lambda v=v, ls=ls: run_empty(page, v, ls)) for n, v, ls in EMPTY_CASES]
            jobs.append(("indentation", lambda: run_indentation(page)))
            jobs.append(("insert menu", lambda: run_insert_menu(page)))
            jobs.append(("definitions", lambda: run_definitions(page)))
            jobs.append(("pasted LaTeX", lambda: run_pasted_latex(page)))
            jobs.append(("hover words", lambda: run_hover_words(page)))
            for name, job in jobs:
                if only not in name:
                    continue
                try:
                    job()
                    print(f"[PASS] {name}", flush=True)
                except Exception as error:
                    if not os.environ.get("KEEP_GOING"):
                        raise
                    failures.append(name)
                    print(f"[FAIL] {name}: {error}", flush=True)
            browser.close()
    assert not failures, f"{len(failures)} cases failed: {failures}"
    print("\nALL TYPING TESTS PASSED!")


if __name__ == "__main__":
    run_tests(sys.argv[1] if len(sys.argv) > 1 else "")
