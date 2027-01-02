#!/usr/bin/env python3
"""
What an independent review found, checked in the editor itself, with Lean behind it.

`tests/review` has the documents of the review, and more of the same kind:
  - `unverified`: something in each of these is not checked, shown or not, so no view may say Verified;
  - `refused`: each of these has an error, whatever else in it is right;
  - `verified`: each of these is checked, and every view has to say so;
  - `consumers`: a declaration in Lean and something that uses it. After an edit of its English that changes nothing,
    what uses it still works, with the file as it is and with the Lean that Code view shows;
  - `prose`: an edit in a comment changes the comment and nothing else.
  - `comments`: text that is typed outside of a declaration becomes a comment, and the document shows comments as rich text.

The rest is about the proof context, which belongs to the cursor as it is now, and about what the author
wrote, which survives a reload and another document. Pass part of a check's name to run only that.
"""

import re
import importlib.util
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from servers import running_servers, url_of  # noqa: E402

spec = importlib.util.spec_from_file_location("typing_browser", ROOT / "scripts/test-typing-browser.py")
ty = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ty)

CASES = ROOT / "tests/review"
URL = url_of("review")
VIEWS = ["document", "split", "code"]


def load(page, source: str):
    page.evaluate("(src) => window.__distill.loadSource(src)", source)
    settle(page)


def settle(page):
    """Wait for Lean's answer about the document, and about the Lean that Code view shows."""
    ty.wait_answer(page)
    page.wait_for_function("() => window.__distill.getLeanViewStatus() !== 'checking'", timeout=60000)
    time.sleep(0.5)
    page.wait_for_function("() => window.__distill.getLeanViewStatus() !== 'checking'", timeout=60000)


def show(page, view: str):
    page.get_by_role("button", name=ty.BUTTON[view], exact=True).click()
    time.sleep(0.15)


def badge(page) -> str:
    return page.locator(".toolbar-status").inner_text().strip()


def title(page) -> str:
    return page.locator(".toolbar-status").get_attribute("title") or ""


def type_at(page, view: str, line: int, column: int, text: str):
    ty.put_cursor(page, view, line)
    page.keyboard.press("Home")
    for _ in range(column):
        page.keyboard.press("ArrowRight")
    ty.type_text(page, text)


def check_unverified(page):
    for path in sorted((CASES / "unverified").glob("*.lean")):
        load(page, path.read_text())
        for view in VIEWS:
            show(page, view)
            assert "Verified" not in badge(page), f"{path.name} in {view}: {badge(page)}"
            assert ":" in title(page), f"{path.name} in {view}: nothing says why: {title(page)!r}"
        print(f"[PASS] not verified: {path.stem}: {title(page).splitlines()[1]}")


def check_refused(page):
    for path in sorted((CASES / "refused").glob("*.lean")):
        load(page, path.read_text())
        for view in VIEWS:
            show(page, view)
            assert badge(page).startswith("✕"), f"{path.name} in {view}: {badge(page)}"
        print(f"[PASS] refused: {path.stem}")


def check_verified(page):
    for path in sorted((CASES / "verified").glob("*.lean")):
        load(page, path.read_text())
        for view in VIEWS:
            show(page, view)
            assert badge(page) == "✓ Verified", f"{path.name} in {view}: {badge(page)} {title(page)}"
        print(f"[PASS] verified in every view: {path.stem}")


def lean_accepts(source: str) -> str:
    """What Lean says about a file, without Distill's page: nothing if it accepts it."""
    path = ROOT / "lean/.lake/consumer.lean"
    path.write_text(source)
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT / "lean", capture_output=True, text=True)
    path.unlink()
    return "" if run.returncode == 0 else run.stdout


def check_consumers(page):
    for path in sorted((CASES / "consumers").glob("*.lean")):
        original = path.read_text()
        assert not lean_accepts(original), path.name
        load(page, original)
        show(page, "document")
        assert badge(page) == "✓ Verified", f"{path.name}: {badge(page)}"
        lines = ty.editor_state(page, "document")["lines"]
        at = next(i for i, l in enumerate(lines) if l.startswith("  Then "))
        ty.put_cursor(page, "document", at)
        page.keyboard.press("Home")
        for _ in range(len("Then ")):
            page.keyboard.press("Delete")
        settle(page)
        source = ty.source_of(page)
        assert "distill theorem" in source, f"{path.name} is still in Lean:\n{source}"
        assert badge(page) == "✓ Verified", f"{path.name}: {badge(page)} {title(page)}\n{source}"
        assert not (said := lean_accepts(source)), f"{path.name}:\n{source}\n{said}"
        show(page, "code")
        lean = "\n".join(ty.editor_state(page, "code")["lines"])
        assert "distill theorem" not in lean, lean
        assert not (said := lean_accepts(lean)), f"{path.name}:\n{lean}\n{said}"
        print(f"[PASS] what uses it still works: {path.stem}")


def check_spaces(page):
    source = 'import Distill\nopen Distill Distill.English\n\ntheorem aa : "a b" = "a b" := by\n  rfl\n'
    load(page, source)
    show(page, "document")
    at = next(i for i, l in enumerate(ty.editor_state(page, "document")["lines"]) if '"a b" =' in l)
    type_at(page, "document", at, ty.editor_state(page, "document")["lines"][at].index(" b") - 2, " ")
    settle(page)
    assert '"a  b" = "a b"' in ty.source_of(page), ty.source_of(page)
    assert "Verified" not in badge(page), "another theorem is verified by the old proof"
    show(page, "code")
    show(page, "document")
    assert '"a  b"' in ty.editor_state(page, "document")["lines"][at], "the edit is lost"
    print("[PASS] a space in a text is an edit")


def check_there_and_back(page):
    """A proof that is given up and written again, in a private theorem that Distill leaves alone."""
    good = "import Distill\n\ntheorem good : True := by\n  trivial\n\nprivate theorem other : True := trivial\n"
    load(page, good)
    show(page, "code")
    assert badge(page) == "✓ Verified", badge(page)
    line = 5
    end = len(good.split("\n")[line])
    ty.put_cursor(page, "code", line)
    for _ in range(len("trivial")):
        page.keyboard.press("Backspace")
    # Until Lean has seen the change, nothing is known about it.
    assert "Verified" not in badge(page), "Verified before Lean has answered"
    ty.type_text(page, "sorry")
    settle(page)
    assert badge(page) == "Incomplete", badge(page)
    for _ in range(len("sorry")):
        page.keyboard.press("Backspace")
    ty.type_text(page, "trivial")
    settle(page)
    assert badge(page) == "✓ Verified", badge(page)
    assert ty.source_of(page) == good and end
    print("[PASS] from a proof to sorry and back")


def check_stale_details(page):
    """An explanation is only for the text that Lean has given it for. It stays on the page after an edit, and nobody can add it until it is confirmed."""
    load(page, """import Distill
open Distill Distill.Set Distill.English

distill theorem t
  Let A, B, and C be sets. Suppose A ⊆ B and B ⊆ C. Then A ⊆ C.
proof
  Let x ∈ A. We know that A ⊆ A.

  So x ∈ C.
""")
    show(page, "document")
    page.locator(".cm-line:has(.cm-distill-all)").first.hover()
    page.locator(".cm-distill-all-btn", has_text="Open all").first.click()
    add = page.locator(".english-editor .cm-distill-write")
    add.last.wait_for(state="attached", timeout=10000)
    time.sleep(1)
    counts = "() => ['.cm-distill-write', '.cm-distill-passage'].map((c) => document.querySelectorAll('.english-editor ' + c).length)"
    before = page.evaluate(counts)
    ty.put_cursor(page, "document", 6)
    page.keyboard.press("End")
    # In the page itself, since Lean can answer before a second question would get there
    page.evaluate("""(read) => {
      const counts = eval(read);
      window.__seen = [];
      const look = () => { if (!window.__distill.isCurrent()) window.__seen.push(counts()); requestAnimationFrame(look); };
      requestAnimationFrame(look);
    }""", counts)
    ty.type_text(page, " We know that B ⊆ B.")
    settle(page)
    page.wait_for_function("([read, n]) => eval(read)()[0] === n", arg=[counts, before[0]], timeout=10000)
    seen = page.evaluate("() => window.__seen")
    assert seen and all(n == 0 for n, _ in seen), f"an explanation of an older text can be added: {seen}"
    assert all(n == before[1] for _, n in seen), f"an explanation leaves the page while Lean is working: {before}, {seen}"
    print("[PASS] only what Lean has said about this text can be added to it")


def check_level(page):
    """A level shows the same explanations as the editor. They come from Lean when they are opened."""
    page.goto(f"{URL}?level", wait_until="networkidle")
    passage = page.locator(".english-editor .cm-distill-passage .cm-distill-generated")
    mark = page.locator('.english-editor .cm-distill-mark[aria-expanded="false"]:not([aria-label$="the Lean"])').last
    mark.wait_for(timeout=60000)
    because = page.locator(".english-editor .cm-distill-passage", has_text="Because").first

    def is_explained():
        if not because.is_visible():
            mark.click()
        because.wait_for(timeout=10000)
        assert "…" not in passage.all_inner_texts(), passage.all_inner_texts()
        # The English of a level follows its Lean, and nobody can write in it.
        assert page.get_by_text("Add to proof").count() == 0

    is_explained()
    # An edit takes it away. If it is undone before Lean has seen it, Lean has nothing new to say.
    lean = page.locator(".cm-editor:not(.english-editor .cm-editor) .cm-line", has_text="So").last
    written = lean.inner_text()
    lean.click()
    page.keyboard.press("End")
    page.keyboard.type("x")
    assert lean.inner_text() != written, "the Lean of a level cannot be edited"
    page.keyboard.press("Backspace")
    assert lean.inner_text() == written
    time.sleep(3)
    is_explained()
    print("[PASS] a level explains its steps")


def check_prose(page):
    before, expected = [(CASES / "prose" / f"{n}.lean").read_text() for n in ("before", "expected")]
    at = before.split("\n").index("/-! First draft -/")
    for view in ("code", "split"):
        load(page, before)
        show(page, view)
        type_at(page, view, at, len("/-! First draft"), " revised")
        settle(page)
        assert ty.source_of(page) == expected, f"{view}:\n{ty.source_of(page)}"
        assert badge(page) == "✓ Verified", badge(page)
        for _ in range(10):
            if ty.source_of(page) == before:
                break
            page.get_by_title("Undo (Ctrl+Z)").click()
        assert ty.source_of(page) == before, "undo gives something else back"
    print("[PASS] an edit of a comment in Code view keeps the English theorem")

    # In Document view the comment has no signs around it, and they have to stay.
    load(page, before)
    show(page, "document")
    lines = ty.editor_state(page, "document")["lines"]
    type_at(page, "document", lines.index("First draft"), len("First draft"), " revised")
    settle(page)
    assert ty.source_of(page) == expected, ty.source_of(page)
    print("[PASS] an edit of a comment in Document view keeps the English theorem")

    # A comment that is taken apart and closed again, with an answer from Lean at every stage.
    load(page, before)
    show(page, "code")
    ty.put_cursor(page, "code", at)
    page.keyboard.press("Backspace")
    settle(page)
    broken = before.replace("First draft -/", "First draft -")
    assert ty.source_of(page) == broken, f"an open comment:\n{ty.source_of(page)}"
    assert "Verified" not in badge(page)
    ty.put_cursor(page, "code", at)
    ty.type_text(page, "/")
    settle(page)
    assert ty.source_of(page) == before, ty.source_of(page)
    assert badge(page) == "✓ Verified", badge(page)
    print("[PASS] a comment that is open for a while")


def check_comments(page):
    """Text between the declarations, typed by hand: Markdown in the document, and comments in the source."""
    top = "import Distill\nopen Distill Distill.English\n\n"
    syntax = 'syntax "conjecture " str : command\nmacro_rules | `(conjecture $_) => `(#eval 1)\n'
    end = "\ntheorem last : True := trivial\n"
    typed = {
        "We show that $\\inf A \\in B$ is *small*.": "-- We show that $\\inf A \\in B$ is *small*.",
        "defining things takes time": "-- defining things takes time",
        "# Sets": "/- # Sets -/",
        # Enter goes on with the list, and ends it when an item is empty.
        "- one\ntwo\n\nEnd.": "/-\n- one\n- two\n-/\n\n-- End.",
        "```\ntheorem x : False\n```": "/-\n```\ntheorem x : False\n```\n-/",
        "-- by hand": "-- by hand",
        # Code goes on, and is no text.
        "def one : Nat :=\n1": "def one : Nat :=\n1",
        "| a | b |\n---|---|\n1 | 2 |": "/-\n| a | b |\n| ---|---|\n| 1 | 2 |\n-/",
        "/- by hand -/": "/- by hand -/",
        "-- by hand\n\nNext one": "-- by hand\n\n-- Next one",
        # A comment changes nothing for the code around it.
        "def two : Nat → Nat\n| 0 => 1\n-- the rest\n| _ => 2": "def two : Nat → Nat\n| 0 => 1\n-- the rest\n| _ => 2",
        'conjecture "it holds"': 'conjecture "it holds"',
        "Words.\ntheorem x : True := trivial": "-- Words.\ntheorem x : True := trivial",
    }
    for text, comment in typed.items():
        for pause in (False, True):
            load(page, f"{top}{syntax}\n\n{end}")
            show(page, "document")
            lines = ty.editor_state(page, "document")["lines"]
            at = next(i for i, l in enumerate(lines) if "macro_rules" in l) + 2
            ty.put_cursor(page, "document", at)
            half = len(text) // 2 if pause else 0
            ty.type_text(page, text[:half])
            if pause:
                # Lean answers in the middle of a word.
                settle(page)
                page.wait_for_timeout(1300)
            ty.type_text(page, text[half:])
            settle(page)
            source = ty.source_of(page)
            assert f"\n{comment}\n{end}" in source, f"{text!r}, {'with' if pause else 'without'} a pause:\n{source}"
            assert source.startswith(top + syntax) and source.endswith(end), source
            if comment.startswith(("--", "/-", "def")):
                assert badge(page) == "✓ Verified", f"{text!r}: {badge(page)} {title(page)}"
        print(f"[PASS] typed outside of a declaration: {text.splitlines()[0]}")

    # A title can stand above the imports, and an old piece of code in a comment stays one.
    load(page, f"import Distill\n{end}")
    show(page, "document")
    ty.put_cursor(page, "document", 0)
    page.keyboard.press("Home")
    page.keyboard.press("Enter")
    page.keyboard.press("ArrowUp")
    ty.type_text(page, "# My homework")
    settle(page)
    assert ty.source_of(page).startswith("/- # My homework -/\nimport Distill\n"), ty.source_of(page)
    assert badge(page) == "✓ Verified", badge(page)
    load(page, f"{top}-- def old := 1\n{end}")
    show(page, "document")
    ty.put_cursor(page, "document", 3)
    ty.type_text(page, "2")
    settle(page)
    assert "-- def old := 12\n" in ty.source_of(page), ty.source_of(page)
    print("[PASS] a title above the imports, and code in a comment")

    load(page, f"{top}\n{end}")
    show(page, "document")
    ty.put_cursor(page, "document", 3)
    ty.type_text(page, "/")
    page.get_by_role("option", name="Theorem").wait_for(timeout=5000)
    page.keyboard.press("Enter")
    settle(page)
    assert "distill theorem" in ty.source_of(page) and "-- /" not in ty.source_of(page), ty.source_of(page)
    print("[PASS] / opens the menu")

    comment = "-- **Bold**, $x \\in A$ and `code`"
    load(page, f"{top}{comment}\n{end}")
    show(page, "document")
    page.evaluate("() => document.activeElement.blur()")
    editor = page.locator(".english-editor .cm-content")
    shown = editor.inner_text()
    assert not any(sign in shown for sign in ["**", "`", "$", "-- "]), shown
    assert editor.locator(".cm-distill-prose .katex").count() == 1
    show(page, "code")
    assert comment in ty.editor_state(page, "code")["lines"]
    code = page.locator(".cm-editor:has(.cm-lineNumbers) .cm-content")
    assert comment in code.inner_text() and code.locator(".cm-distill-prose, .katex").count() == 0
    print("[PASS] comments are rich text in the document, and as they are written in Code view")


def check_unknown_command(page):
    source = (
        'import Distill\nopen Distill Distill.English\n\nmacro "claim" : command => `(theorem c : True := trivial)\n'
        "claim\n\ndistill theorem p\n  Let P be a proposition.\n  Suppose that P.\n  Then P.\nproof\n  Therefore, P.\n"
    )
    load(page, source)
    for view in VIEWS:
        show(page, view)
        assert ty.source_of(page) == source, f"opening it in {view} changes it:\n{ty.source_of(page)}"
    assert badge(page) == "✓ Verified", f"{badge(page)} {title(page)}"
    show(page, "document")
    lines = ty.editor_state(page, "document")["lines"]
    # The theorem that it stands for is shown, with the name that the macro gives it.
    assert "distill theorem c" in lines, lines
    ty.put_cursor(page, "document", lines.index("distill theorem p") - 1)
    page.keyboard.press("Enter")
    settle(page)
    assert ty.source_of(page) == source.replace("claim\n\n", "claim\n\n\n"), ty.source_of(page)
    print("[PASS] a command that Distill does not know stays a command")


def check_context(page):
    source = (CASES / "context.lean").read_text()
    lines = source.split("\n")
    load(page, source)
    show(page, "code")
    page.locator(".cm-distill-hover, .toolbar-status").first.wait_for()
    if page.get_by_role("button", name="Hide Context").count() == 0:
        page.locator(".context-hairline, [title*='ontext']").last.click()
    panel = page.locator(".context-slot")
    panel.wait_for()

    def text_at(line: str) -> str:
        ty.put_cursor(page, "code", lines.index(line))
        time.sleep(0.9)
        return panel.inner_text()

    nothing = "Place the cursor inside a proof"
    for line, wanted in [
        ("  intro h", "h : P"),
        ("-- separate section", nothing),
        ("  intro h", "h : P"),
        ("import Distill", nothing),
        ("  trivial", "Goals accomplished"),
        ("-- separate section", nothing),
    ]:
        got = text_at(line)
        assert wanted in got, f"at {line!r} the context is:\n{got}"
        if wanted == nothing:
            assert "⊢" not in got and "accomplished" not in got, got
    # An edit: what Lean said about the text before does not stay.
    ty.put_cursor(page, "code", lines.index("  intro h"))
    time.sleep(0.9)
    ty.type_text(page, "x")
    assert "h : P" not in panel.inner_text(), "the context of the old text is still there"
    settle(page)
    time.sleep(0.5)
    assert "hx : P" in panel.inner_text(), panel.inner_text()
    print("[PASS] the proof context belongs to the cursor and the text as they are now")


def check_context_of_tactics(page):
    """In Code view the context belongs to the tactic, and in Document view it is a shorter one, of the sentence."""
    load(page, (CASES / "context-of-tactics.lean").read_text())
    show(page, "code")
    lines = ty.editor_state(page, "code")["lines"]
    text = "\n".join(lines)
    # A definition is Lean, even below a proof that Lean checks at the same time.
    assert "def pythagorean_triple" in text and "distill def" not in text, text
    if page.get_by_role("button", name="Hide Context").count() == 0:
        page.locator(".context-hairline, [title*='ontext']").last.click()
    panel = page.locator(".context-slot")
    panel.wait_for()

    def shown_at(view: str, line: int, wanted: list[str], unwanted: list[str]):
        ty.put_cursor(page, view, line)
        shown_at_cursor(view, line, wanted, unwanted)

    def shown_at_cursor(view: str, line: int, wanted: list[str], unwanted: list[str]):
        got = ""
        for _ in range(40):
            time.sleep(0.25)
            # Above the facts is the line that the cursor is in.
            got = panel.inner_text().split("CONTEXT")[-1]
            if all(w in got for w in wanted) and not any(u in got for u in unwanted):
                return
        raise AssertionError(f"{view}, line {line}: wanted {wanted} without {unwanted}, but the context is:\n{got}")

    at = next(i for i, line in enumerate(lines) if "obtain ⟨" in line)
    # One sentence became several tactics: in the middle of them, one fact is taken apart and the claim is not proved.
    shown_at("code", at, ["a = 2 * k", "⊢ Even (a ^ 2) ∧ Even (b ^ 2)"], [])
    first = next(i for i, line in enumerate(lines) if "have" in line and i < at and lines[i + 1].strip().startswith("obtain"))
    name = lines[first].split("have", 1)[1].split(":")[0].strip()
    shown_at("code", first, ["h1 : Even a", "⊢ Even (a ^ 2) ∧ Even (b ^ 2)"], [f"{name} :"])
    ty.put_cursor(page, "code", at)
    time.sleep(1)
    # Without the Lean, the same place is one of the author's sentence, whose goal is another one.
    show(page, "document")
    shown_at_cursor("document", at, ["are even", "+b\n"], ["=2k\n"])
    source = ty.source_of(page).split("\n")
    claim = next(i for i, line in enumerate(source) if line.startswith("  Then a, b, and c form"))
    # Whoever knows that this is a triple knows the equation. Next to Lean every fact stays, since a tactic can name it.
    shown_at("document", claim, ["form a Pythagorean triple", "is odd"], ["=c\n"])
    show(page, "split")
    shown_at("split-document", claim, ["form a Pythagorean triple", "=c\n"], [])
    show(page, "code")
    # After an edit Lean checks this text again, and then the panel is right without another move of the cursor.
    ty.put_cursor(page, "code", at)
    ty.type_text(page, " ")
    shown_at_cursor("code", at, ["a = 2 * k", "⊢ Even (a ^ 2) ∧ Even (b ^ 2)"], [])
    # The button takes the focus, and the cursor is where it was.
    page.locator("button[title^=\"Undo\"]").first.click()
    settle(page)
    shown_at_cursor("code", at, ["a = 2 * k", "⊢ Even (a ^ 2) ∧ Even (b ^ 2)"], [])
    load(page, (CASES / "only-claimed.lean").read_text())
    show(page, "document")
    source = ty.source_of(page).split("\n")
    claim = next(i for i, line in enumerate(source) if line.startswith("  Then n is odd."))
    # Lean refuses the claim, so it takes the place of nothing that is known.
    shown_at("document", claim, ["or", "(not shown yet)"], [])
    print("[PASS] the context belongs to each tactic in Code view, and is short in Document view")


def check_details(page):
    """Details come one level at a time, and are typeset as Lean says, however their source is written."""
    load(page, (CASES / "details.lean").read_text())
    show(page, "document")
    details = page.locator(".english-editor .cm-distill-passage .cm-distill-generated")
    closed = page.locator('.english-editor .cm-distill-mark[aria-expanded="false"]:not([aria-label$="the Lean"])')
    assert details.count() == 0, details.all_inner_texts()
    closed.last.click()
    time.sleep(0.5)
    first = details.count()
    inner = page.locator('.english-editor .cm-distill-passage .cm-distill-mark:not([aria-label$="the Lean"])')
    assert first and inner.count(), "the step has no levels"
    assert all(b.get_attribute("aria-expanded") == "false" for b in inner.all()), "inner levels are open at once"
    inner.first.click()
    time.sleep(0.5)
    assert details.count() > first, "the next level does not open"
    for _ in range(40):
        if closed.count() == 0:
            break
        closed.first.click()
        time.sleep(0.15)
    # What is left when the formulas are taken away has no sign of a formula in it.
    words = page.evaluate("""() => [...document.querySelectorAll('.english-editor .cm-distill-passage .cm-distill-generated')].map((line) => {
      const copy = line.cloneNode(true);
      copy.querySelectorAll('.cm-distill-katex, button').forEach((e) => e.remove());
      return copy.textContent;
    })""")
    assert len(words) > 6, words
    for line in words:
        assert not re.search(r"[\^=∣<>+]|\b[a-z]\d", line), f"a formula that is not typeset: {line!r}"
    # While somebody types above, no line shows the words of another one. The details below a changed sentence go away at once.
    source = page.locator(".english-editor .cm-line", has_text="By the definition of").first
    source.click()
    page.keyboard.press("Home")
    READ = """() => { const { view } = (el => el.cmTile ?? el.cmView)(document.querySelector('.english-editor .cm-content'));
      const words = (s) => s.toLowerCase().replace(/definition|theorem|lemma/g, ' $& ').replace(/[^a-z ]/g, '').split(' ').filter((w) => w.length > 3).join(' ');
      return [...document.querySelectorAll('.english-editor .cm-line')].map((line) => {
        const copy = line.cloneNode(true);
        // The words of Distill, and the lines of one paragraph
        copy.querySelectorAll('.cm-distill-katex, button, .cm-distill-generated, .cm-distill-passage').forEach((e) => e.remove());
        const [from, to] = [0, line.childNodes.length].map((i) => view.state.doc.lineAt(view.posAtDOM(line, i)));
        return [words(copy.textContent), words(view.state.sliceDoc(from.from, to.to))];
      }).filter(([shown]) => shown); }"""
    for key in "So ":
        page.keyboard.type(key)
        for _ in range(12):
            for shown, text in page.evaluate(READ):
                # A title bar says "Definition" for `distill def`.
                said = set(text.split()) | ({"definition"} if "distill" in text else set())
                assert set(shown.split()) <= said, f"{shown!r} in place of {text!r}"
            time.sleep(0.02)
    load(page, (CASES / "details.lean").read_text())
    closed.last.click()
    time.sleep(0.5)
    # An explained word in a detail has its card.
    details.locator(".cm-distill-hoverable", has_text="form a primitive").first.hover()
    page.locator(".cm-tooltip").first.wait_for(timeout=5000)
    print("[PASS] details come one level at a time, typeset, with cards")


def forget_drafts(page):
    page.goto(URL.rsplit("/", 1)[0] + "/robots.txt")
    page.evaluate("() => { localStorage.clear(); sessionStorage.clear(); }")
    page.goto(URL, wait_until="networkidle")
    settle(page)


def drafts_kept(page) -> list[str]:
    """The sources of all drafts in this browser."""
    return page.evaluate(
        """() => Object.keys(localStorage).filter((k) => k.startsWith('distill:draft:'))
            .map((k) => JSON.parse(localStorage.getItem(k)).source).sort()"""
    )


def wait_draft(page, words: str, count: int = 1):
    """Wait until `count` drafts are kept, and one of them has these words."""
    page.wait_for_function(
        """([words, count]) => {
            const kept = Object.keys(localStorage).filter((k) => k.startsWith('distill:draft:'));
            return kept.length === count && (!count || kept.some((k) => JSON.parse(localStorage.getItem(k)).source.includes(words)));
        }""",
        arg=[words, count],
        timeout=5000,
    )


def edit_title(page, words: str):
    """Type at the end of the title of the theorem that is there from the start."""
    lines = ty.editor_state(page, "document")["lines"]
    ty.put_cursor(page, "document", next(i for i, l in enumerate(lines) if l.startswith("distill theorem")))
    page.keyboard.press("End")
    ty.type_text(page, words)


def check_undone_edit(page):
    """An edit that was kept and then taken back does not return."""
    forget_drafts(page)
    original = ty.source_of(page)
    edit_title(page, " edited")
    wait_draft(page, " edited")
    for _ in range(12):
        if ty.source_of(page) == original:
            break
        page.keyboard.press("Control+z")
    assert ty.source_of(page) == original
    # Also if the page is left at once.
    page.reload(wait_until="networkidle")
    settle(page)
    assert ty.source_of(page) == original, "a reload brings back what was undone"
    assert page.locator(".notice").count() == 0 and drafts_kept(page) == []
    print("[PASS] an edit that was undone does not return with a reload")


def check_two_tabs(page):
    """The same draft in two tabs: nothing is lost, and the author knows."""
    context = page.context.browser.new_context(viewport={"width": 1360, "height": 860})
    page = context.new_page()
    forget_drafts(page)
    edit_title(page, " one")
    wait_draft(page, " one")
    # A duplicated tab has a copy of what the first one remembers.
    session = page.evaluate("() => ({ ...sessionStorage })")
    other = context.new_page()
    other.goto(URL.rsplit("/", 1)[0] + "/robots.txt")
    other.evaluate("(items) => Object.entries(items).forEach(([k, v]) => sessionStorage.setItem(k, v))", session)
    other.goto(URL, wait_until="networkidle")
    settle(other)
    assert " one" in ty.source_of(other)
    edit_title(other, " two")
    wait_draft(other, " one two")
    newer = ty.source_of(other)

    page.get_by_text("There is a newer version of this document from another tab").wait_for(timeout=5000)
    page.reload(wait_until="networkidle")
    settle(page)
    assert ty.source_of(page) == newer, "the tab that was behind wins"
    assert drafts_kept(page) == [newer]
    print("[PASS] a tab that is behind does not overwrite newer work")

    # The other version is shown, and that is no change: the draft stays one.
    edit_title(other, "!")
    wait_draft(other, " one two!")
    page.get_by_role("button", name="Show the other version").click()
    page.wait_for_function("(text) => window.__distill.getHybridSource() === text", arg=ty.source_of(other), timeout=5000)
    other.keyboard.press("Backspace")
    page.get_by_text("There is a newer version").wait_for(timeout=5000)
    page.wait_for_timeout(1500)
    assert drafts_kept(page) == [ty.source_of(other)], "showing the other version makes two of them"
    # Also when it is deleted in the other tab, and is only known here.
    known = ty.source_of(other)
    other.evaluate("() => localStorage.clear()")
    page.get_by_role("button", name="Show the other version").click()
    page.wait_for_function("(text) => window.__distill.getHybridSource() === text", arg=known, timeout=5000)
    wait_draft(page, " one two")
    print("[PASS] the other version can be shown, and is the same draft")
    page.reload(wait_until="networkidle")
    other.reload(wait_until="networkidle")
    settle(page)
    settle(other)
    assert ty.source_of(page) == newer
    other.goto(URL.rsplit("/", 1)[0] + "/robots.txt")
    other.evaluate("(items) => Object.entries(items).forEach(([k, v]) => sessionStorage.setItem(k, v))", page.evaluate("() => ({ ...sessionStorage })"))
    other.goto(URL, wait_until="networkidle")
    settle(other)

    edit_title(other, " there")
    wait_draft(other, " one two there")
    there = ty.source_of(other)
    page.get_by_text("There is a newer version").wait_for(timeout=5000)
    edit_title(page, " here")
    wait_draft(page, " one two here", 2)
    here = ty.source_of(page)
    page.get_by_text("Both versions are kept").wait_for(timeout=5000)
    assert drafts_kept(page) == sorted([there, here])
    page.reload(wait_until="networkidle")
    settle(page)
    assert ty.source_of(page) == here
    ty.take_screenshot(page, "review-two-versions")
    page.get_by_role("button", name="Show the other version").click()
    settle(page)
    assert ty.source_of(page) == there
    assert ty.source_of(other) == there and drafts_kept(page) == sorted([there, here])
    context.close()
    print("[PASS] two tabs that both go on keep both versions, and each can be opened")


def check_tabs_at_once(page):
    """Two tabs write versions of the same drafts at the same moments, into the real storage of the browser."""
    def as_javascript(path: str) -> str:
        script = f"console.log(require('node:module').stripTypeScriptTypes(require('fs').readFileSync('src/lib/{path}','utf8')))"
        return subprocess.check_output(["node", "-e", script], cwd=ROOT, text=True, stderr=subprocess.DEVNULL)

    def serve(path: str):
        return lambda r: r.fulfill(content_type="text/javascript", body=as_javascript(path))

    context = page.context.browser.new_context()
    context.route("**/under-test/editor/drafts.js", serve("editor/drafts.ts"))
    # What it needs itself
    context.route("**/under-test/document/comments.ts", serve("document/comments.ts"))
    tabs = [context.new_page() for _ in range(2)]
    for tab in tabs:
        tab.goto(URL.rsplit("/", 1)[0] + "/robots.txt")
        tab.evaluate("""async () => {
            const m = await import('/under-test/editor/drafts.js');
            window.store = m.createDrafts(() => localStorage, () => sessionStorage, 'two');
            window.keep = m.keepDraft;
        }""")
    count = 40
    known = tabs[0].evaluate(
        """(n) => { localStorage.clear(); return Array.from({ length: n }, (_, i) =>
            keep(store, { draftId: 'draft' + i, saved: '' }, 'original ' + i).document); }""", count)
    start = int(time.time() * 1000) + 700
    for tab, name in zip(tabs, "AB"):
        tab.evaluate("""([known, name, start]) => { window.done = Promise.all(known.map((d, i) => new Promise((resolve) =>
            setTimeout(() => resolve(keep(store, d, name + ' ' + i).problem ?? null), Math.max(0, start + i * 30 - Date.now()))))); }""",
            [known, name, start])
    problems = [p for tab in tabs for p in tab.evaluate("done") if p]
    assert not problems, problems
    kept = set(tabs[0].evaluate("() => store.all().map((d) => d.source)"))
    lost = [f"{name} {i}" for name in "AB" for i in range(count) if f"{name} {i}" not in kept]
    assert not lost, f"{len(lost)} of {2 * count} versions are lost: {lost[:5]}"
    for tab in tabs:
        tab.reload()
    after = tabs[1].evaluate("() => Object.values(localStorage).map((v) => JSON.parse(v).source)")
    assert kept <= set(after), "a version is gone after both tabs were loaded again"
    context.close()
    print(f"[PASS] two tabs wrote {2 * count} versions at the same moments, and all of them are there")


def check_accounts_and_room(page):
    """Drafts belong to an account, and only the author deletes them."""
    forget_drafts(page)
    page.goto(URL + "?account=a", wait_until="networkidle")
    settle(page)
    edit_title(page, " of a")
    wait_draft(page, " of a")
    page.goto(URL + "?account=b", wait_until="networkidle")
    settle(page)
    assert " of a" not in ty.source_of(page)
    page.get_by_role("button", name="File ▾").click()
    assert page.locator(".drafts").count() == 0, "another account sees the draft"
    page.keyboard.press("Escape")

    # Fill the storage, so that there is room for this draft only when another one goes.
    page.evaluate(
        """() => {
            const big = (n) => JSON.stringify({ id: 'big', revision: '1', title: 'big one', source: 'x'.repeat(n), savedAt: 1 });
            let [low, high] = [0, 2 ** 24];
            while (high - low > 50) {
                const middle = (low + high) >> 1;
                try { localStorage.setItem('distill:draft:b:big', big(middle)); low = middle; } catch { high = middle; }
            }
            localStorage.setItem('distill:draft:b:big', big(low));
        }"""
    )
    edit_title(page, " of b")
    page.get_by_text("no more room for drafts").wait_for(timeout=5000)
    assert len(drafts_kept(page)) == 2, "a draft was deleted that nobody asked to delete"
    page.get_by_role("button", name="File ▾").click()
    ty.take_screenshot(page, "review-no-room")
    page.get_by_role("button", name="Delete the draft big one").click()
    assert len(drafts_kept(page)) == 2, "one click deletes a draft"
    page.get_by_text("Really delete?").click()
    wait_draft(page, " of b", 2)
    page.locator(".notice").wait_for(state="detached", timeout=5000)
    page.reload(wait_until="networkidle")
    settle(page)
    assert " of b" in ty.source_of(page)
    page.goto(URL + "?account=a", wait_until="networkidle")
    settle(page)
    assert " of a" in ty.source_of(page), "a draft of another account is gone"
    forget_drafts(page)
    print("[PASS] drafts belong to an account, and only the author deletes them")


def check_drafts(page):
    def pick(sample):
        page.locator("select.sample-select").select_option(sample)
        settle(page)

    def menu(name):
        page.get_by_role("button", name="File ▾").click()
        return page.get_by_role("group", name="File").get_by_role("button", name=name)

    forget_drafts(page)
    mine = (CASES / "prose/before.lean").read_text()
    with page.expect_file_chooser() as chooser:
        menu("Open…").click()
    windows = mine.replace("\n", "\r\n").encode()
    chooser.value.set_files({"name": "homework.lean", "mimeType": "text/plain", "buffer": windows})
    settle(page)
    assert ty.source_of(page) == mine
    show(page, "code")
    at = mine.split("\n").index("/-! First draft -/")
    type_at(page, "code", at, len("/-! First draft"), " revised")
    settle(page)
    edited = ty.source_of(page)

    page.reload(wait_until="networkidle")
    settle(page)
    assert ty.source_of(page) == edited, "a reload loses the draft"
    assert "This is your draft" in page.locator(".notice").inner_text()
    print("[PASS] a reload keeps the draft")

    pick("term-proof")
    page.get_by_title("Undo (Ctrl+Z)").click()
    settle(page)
    assert ty.source_of(page) == edited, "undo does not bring the document back"
    page.get_by_role("button", name="Guide", exact=True).click()
    page.get_by_role("button", name="Cancel").click()
    assert ty.source_of(page) == edited, "the guide opens although the author said no"
    page.get_by_role("button", name="Guide", exact=True).click()
    page.get_by_role("button", name="Open the guide").click()
    settle(page)
    assert "sum of evens" in ty.source_of(page)
    assert ty.source_of(page) != edited
    menu("subset property of intersection").first.click()
    settle(page)
    assert ty.source_of(page) == edited, "the list of drafts gives something else"
    print("[PASS] another document does not take the draft away")

    with page.expect_download() as saved:
        menu("Save").click()
    text = Path(saved.value.path()).read_bytes().decode()
    assert text.replace("\r\n", "\n") == edited and "\r\n" in text, text
    assert saved.value.suggested_filename == "homework.lean", saved.value.suggested_filename
    with page.expect_download() as exported:
        menu("Export as Lean").click()
    lean = Path(exported.value.path()).read_text()
    assert "distill theorem" not in lean and "theorem subset_property_of_intersection" in lean, lean
    assert exported.value.suggested_filename == "homework-exported.lean"
    assert ty.source_of(page) == edited, "an export changes the document"
    print("[PASS] the document and its Lean are saved apart, and a file keeps its line ends")

    # Lean has nothing to say about a file that does not import Distill, and it is shown anyway.
    with page.expect_file_chooser() as chooser:
        menu("Open…").click()
    chooser.value.set_files({"name": "plain.lean", "mimeType": "text/plain", "buffer": b"theorem t : 1 = 1 := rfl\n"})
    page.wait_for_function("() => window.__distill.getHybridSource().startsWith('theorem t')")
    page.locator(".doc-loading-overlay").wait_for(state="detached", timeout=20000)
    show(page, "document")
    page.locator(".english-editor .cm-content").wait_for(state="visible", timeout=5000)
    print("[PASS] a file without Distill is shown")

    # Without a pause the draft is written, too.
    pick("blank")
    page.locator(".english-editor .cm-content").click()
    page.keyboard.press("Control+End")
    end = time.monotonic() + 3
    while time.monotonic() < end:
        page.keyboard.type("lorem ", delay=60)
    assert any("lorem lorem" in text for text in drafts_kept(page)), "who types without a pause has no draft"
    print("[PASS] typing without a pause is kept, too")


def check_files_in_a_row(page):
    """Reading a file takes time, and in the meantime the author can look for another one."""
    forget_drafts(page)
    page.evaluate(
        """() => {
            const read = File.prototype.text;
            File.prototype.text = async function () {
                if (this.name.startsWith('slow')) await new Promise((r) => setTimeout(r, 1500));
                return read.call(this);
            };
        }"""
    )

    def choose(*file):
        page.get_by_role("button", name="File ▾").click()
        with page.expect_file_chooser() as chooser:
            page.get_by_role("group", name="File").get_by_role("button", name="Open…").click()
        page.keyboard.press("Escape")
        if file:
            name, text = file
            chooser.value.set_files({"name": name, "mimeType": "text/plain", "buffer": text.encode()})

    first, second = "import Distill\n\n-- the first\n", "import Distill\n\n-- the second\n"
    choose("slow-1.lean", first)
    choose()  # and nothing is chosen
    page.wait_for_function("(text) => window.__distill.getHybridSource() === text", arg=first, timeout=5000)
    choose("slow-2.lean", first)
    choose("quick.lean", second)
    page.wait_for_function("(text) => window.__distill.getHybridSource() === text", arg=second, timeout=5000)
    page.wait_for_timeout(2000)
    assert ty.source_of(page) == second, "a file that was chosen earlier comes later"
    page.reload(wait_until="networkidle")
    settle(page)
    print("[PASS] the file that was chosen last is the one that opens")


THEOREM = "distill theorem demo\n  Let n be an integer.\n  Then n = n.\nproof\n  "

# What the badge says about a document, in every view, and whether the Lean in Code view checks by itself.
BADGES = [
    ("a reason that is not one", THEOREM + "By the definition of subset, n = n.", "Incomplete", True),
    ("a proof that is right", THEOREM + "Therefore, n = n.", "✓ Verified", True),
    ("a proof that gives up", THEOREM + "Proof omitted.", "Incomplete", False),
    ("a sentence that is wrong", THEOREM + "Therefore, n = n + 1.", "✕ 1 error", False),
    ("a number of no kind", "distill theorem demo\n  Let n be a natural number.\n  Then x ≥ 0.\nproof\n  By arithmetic, x ≥ 0.",
     "Incomplete", True),
    ("arithmetic that rounds", THEOREM.replace("n = n.", "n = n and 1 - 2 = 0.") + "exact ⟨rfl, rfl⟩", "Incomplete", True),
    ("arithmetic that says what it is about", THEOREM.replace("n = n.", "n = n and (1 : Int) - 2 = -1.") + "exact ⟨rfl, rfl⟩", "✓ Verified", True),
    ("a type that only one part says", THEOREM.replace("n = n.", "n = n and (0 : Int) = 0.") + "Clearly, n = n and (0 : Int) = 0.", "✓ Verified", True),
    ("Lean", "theorem demo (n : Int) : n = n := rfl", "✓ Verified", True),
    ("Lean that gives up", "theorem demo (n : Int) : n = n := by sorry", "Incomplete", False),
]


def check_badge(page):
    """The badge is about what the author wrote. The Lean that is generated from it is judged beside it."""
    for what, source, expected, lean_checks in BADGES:
        load(page, HEADER + source + "\n")
        for view in ["document", "split", "code", "document"]:
            show(page, view)
            settle(page)
            seen = badge(page)
            assert seen == expected, f"{what}, {view} view: {seen!r} and not {expected!r}"
            if view != "document":
                label = page.locator(".lean-editor .title-left").inner_text()
                assert ("Lean checks" in label) == lean_checks or "warning" in label, f"{what}, {view} view: {label!r}"
                assert "Verified" not in label, f"{what}: the generated Lean is called verified"
        if lean_checks:
            assert page.evaluate("() => window.__distill.getDisagreements()") == {"different": [], "unknown": []}, what
    print(f"[PASS] the badge says the same in every view, for {len(BADGES)} kinds of documents")


def check_meaning(page):
    """What the author has to be asked."""
    load(page, HEADER + "distill theorem demo\n  Let x be an integer.\n  Then x is positive.\n  Suppose that x is positive.\nproof\n  Therefore, x is positive.\n")
    messages = page.evaluate("() => window.__distill.getDiagnostics().map((d) => d.message)")
    assert badge(page).startswith("✕") and any("after the conclusion" in m for m in messages), messages
    load(page, HEADER + "distill theorem demo\n  Let n be a natural number.\n  Then x * x ≥ 0.\nproof\n  Proof omitted.\n")
    messages = page.evaluate("() => window.__distill.getDiagnostics().map((d) => d.message)")
    assert any("what kind of number x is" in m for m in messages), messages
    print("[PASS] numbers of no kind and assumptions after the conclusion are asked about")


def check_new_line_at_end(page):
    """Enter at the end, its indentation deleted, a pause, and then more text."""
    prefix = "import Distill\nopen Distill Distill.English\n\ntheorem t : True := by\n  trivial"
    for view, editor in [("document", ".english-editor"), ("code", ".lean-editor")]:
        load(page, prefix)
        show(page, view)
        page.locator(f"{editor} .cm-content").click()
        page.keyboard.press("Control+End")
        page.keyboard.press("Enter")
        if ty.editor_state(page, view)["lines"][-1]:
            page.keyboard.press("Shift+Home")
            page.keyboard.press("Backspace")
        page.wait_for_timeout(1800)
        page.keyboard.type("#check Nat")
        settle(page)
        source = ty.source_of(page)
        assert source.rstrip().endswith("\n#check Nat"), f"{view}: the new line is gone: {source!r}"
        print(f"[PASS] a new line at the end stays while the author pauses, {view} view")


HEADER = "import Distill\nopen Distill Distill.English\n\n"

# Compact ways to write Lean, each with the name of a theorem in it and what an edit of that keeps.
COMPACT = [
    ("theorem aa : True := trivial -- UNIQUE COMMENT", "aa"),
    ("theorem aa : True := by trivial -- UNIQUE COMMENT", "aa"),
    ("theorem aa : True := trivial theorem bb : True := trivial", "aa"),
    ("theorem aa : True := trivial theorem bb : True := by trivial", "bb"),
    ("theorem aa : True := trivial /- one -/ theorem bb : True := trivial -- two", "bb"),
    ("theorem step (P : Prop) : P → P := by intro h; exact h", "step"),
    ("theorem step (P : Prop) : P → P :=by intro h;exact h", "step"),
    ("theorem step (P : Prop) : P → P ∧ P := by intro h\n                                          exact ⟨h, h⟩", "step"),
    ("theorem both (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q :=\n  ⟨hp,\n    hq⟩ -- the pair", "both"),
    ("theorem swap (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by cases h with | inl p => exact Or.inr p | inr q => exact Or.inl q", "swap"),
    ("theorem cases' (n : Nat) : n = n := by\n  cases n with\n  | zero => rfl -- first\n  | succ k => have h : k + 1 = k + 1 := by rfl\n              exact h", "cases'"),
    ("theorem eqs : ∀ n : Nat, n = n\n  | 0 => rfl\n  | n + 1 => rfl", "eqs"),
    ("open Nat in theorem inn : 1 = 1 := rfl -- after", "inn"),
    ("theorem five : ∃ n : Nat, 4 < n ∧ n = n := ⟨5, by decide, rfl⟩ -- the least", "five"),
    ("@[simp] theorem sim (n : Nat) : n + 0 = n := by simp", "sim"),
    ("section\nvariable (P : Prop)\ntheorem demo (h : P) : P := h\nend", "demo"),
    ("example : True := trivial theorem bb : True := trivial", "bb"),
    ("theorem script (𝒜 : Nat) : 𝒜 = 𝒜 := by rfl -- keep 🌻", "script"),
    ("/- 🌻 -/ theorem aa (𝒜 : Nat) : 𝒜 = 𝒜 := rfl theorem bb (𝔅 : Nat) : 𝔅 = 𝔅 := by rfl", "bb"),
    ("theorem used : True := trivial\ntheorem uses : True := used", "used"),
]


# A sentence of the proof of the first theorem is written anew: which one, how, and the source after it.
COMPACT_PROOFS = [
    ("theorem aa : True := trivial -- UNIQUE COMMENT", 0, "Clearly, True.",
     "theorem aa : True := by\n  Clearly, True.\n-- UNIQUE COMMENT"),
    ("theorem aa : True := trivial theorem bb : True := trivial", 0, "Clearly, True.",
     "theorem aa : True := by\n  Clearly, True.\ntheorem bb : True := trivial"),
    ("theorem step (P : Prop) : P → P := by intro h; assumption", 0, "Assume P.",
     "theorem step (P : Prop) : P → P := by \n  Assume P.\n  assumption"),
    ("theorem step (P : Prop) : P → P := by intro h; exact h -- so", 1, "Hence P.",
     "theorem step (P : Prop) : P → P := by \n  intro h; \n  Hence P.\n-- so"),
    ("theorem step (P : Prop) : P → P ∧ P := by intro h\n                                          constructor <;> assumption", 0, "Assume P.",
     "theorem step (P : Prop) : P → P ∧ P := by \n  Assume P.\n  constructor <;> assumption"),
    ("theorem aa (𝒜 : Nat) : 𝒜 = 𝒜 := by rfl -- keep", 0, "Clearly, 𝒜 = 𝒜.",
     "theorem aa (𝒜 : Nat) : 𝒜 = 𝒜 := by \n  Clearly, 𝒜 = 𝒜.\n-- keep"),
    ("/- 🌻 -/ theorem aa : True := trivial", 0, "Clearly, True.", "/- 🌻 -/ theorem aa : True := by\n  Clearly, True."),
    ("/- 🌻 -/ theorem aa (𝒜 : Nat) : 𝒜 = 𝒜 := by rfl theorem bb : True := trivial", 0, "Clearly, 𝒜 = 𝒜.",
     "/- 🌻 -/ theorem aa (𝒜 : Nat) : 𝒜 = 𝒜 := by \n  Clearly, 𝒜 = 𝒜.\ntheorem bb : True := trivial"),
    ("theorem aa : True := by /- first -/ trivial -- keep", 0, "Clearly, True.",
     "theorem aa : True := by \n  Clearly, True.\n  trivial -- keep"),
    ("example : True := by trivial -- so", 0, "Clearly, True.", "example : True := by \n  Clearly, True.\n-- so"),
    ("example (P : Prop) (h : P) : P := h example : True := trivial", 0, "Clearly, P.",
     "example (P : Prop) (h : P) : P := by\n  Clearly, P.\nexample : True := trivial"),
    ("theorem aa : True := trivial\n/-- Words. -/ example (P : Prop) (h : P) : P := h", 0, "Clearly, P.",
     "theorem aa : True := trivial\n/-- Words. -/ example (P : Prop) (h : P) : P := by\n  Clearly, P."),
    ("theorem cases' (n : Nat) : n = n := by\n  cases n with\n  | zero => rfl -- first\n  | succ k => rfl", 2, "Clearly, 0 = 0.",
     "theorem cases' (n : Nat) : n = n := by\n  cases n with\n  | zero => \n    Clearly, 0 = 0.\n  -- first\n  | succ k => rfl"),
]


# Another claim of an example, and the source after it.
EXAMPLES = [
    ("example : 1 + 1 = 2 := by rfl", "1 + 1 = 2.", "2 + 2 = 4.", "distill example\n  2 + 2 = 4.\nproof\n  rfl"),
    ("example : 1 + 1 = 2 := rfl -- so\nexample : True := trivial", "1 + 1 = 2.", "2 + 2 = 4.",
     "distill example\n  2 + 2 = 4.\nproof\n  exact rfl -- so\nexample : True := trivial"),
]


def replace_line(page, view: str, line: int, text: str):
    """Select a line of a view as it is, and type over it. A row of the page can have more than this line, since paragraphs run on."""
    indent = text[: len(text) - len(text.lstrip())]
    is_same = page.evaluate(
        """([sel, n, indent]) => {
            const el = document.querySelector(sel + ' .cm-content');
            const { view } = el.cmTile ?? el.cmView;
            const { from, to, text } = view.state.doc.line(n + 1);
            const isSame = text.slice(0, text.search(/\\S|$/)) === indent;
            view.focus();
            view.dispatch({ selection: { anchor: isSame ? from + indent.length : from, head: to }, scrollIntoView: true });
            return isSame;
        }""",
        [ty.EDITOR[view], line, indent],
    )
    time.sleep(0.05)
    page.keyboard.insert_text(text.lstrip() if is_same else text)


def check_compact_theorem(page, lean, name):
    source = HEADER + lean + "\n"
    load(page, source)
    assert badge(page) == "✓ Verified", f"it does not check: {ty.state(page) if hasattr(ty, 'state') else badge(page)}"
    for view in ["document", "split", "code"]:
        show(page, view)
        assert ty.source_of(page) == source, "looking at it changes it"
    show(page, "code")
    assert "\n".join(ty.editor_state(page, "code")["lines"]) == source, "Code view does not show it as it is"
    show(page, "document")
    lines = ty.editor_state(page, "document")["lines"]
    # Every proof is shown.
    for i, line in enumerate(lines):
        if line.strip() == "proof":
            assert i + 1 < len(lines) and lines[i + 1].strip(), f"an empty proof: {lines}"

    shown = name.replace("_", " ")
    at = next(i for i, l in enumerate(lines) if l.startswith(f"distill theorem {shown}"))
    ty.put_cursor(page, "document", at)
    page.keyboard.press("End")
    page.keyboard.type("x")
    settle(page)
    after = ty.source_of(page)
    wanted = source.replace(f"theorem {name} ", f"theorem {name}x ")
    if name == "used":
        wanted = source.replace("theorem used ", "@[distill_name usedx] theorem used ")
    # Lines that are aligned with the start of the proof move with it.
    assert [l.lstrip() for l in after.split("\n")] == [l.lstrip() for l in wanted.split("\n")], (
        f"another title gives\n{after}"
    )
    assert badge(page) == "✓ Verified", f"another title gives {badge(page)}"
    page.keyboard.press("Control+z")
    settle(page)
    assert ty.source_of(page) == source, "undo does not give it back"


def check_compact_proof(page, lean, which, sentence, wanted):
    load(page, HEADER + lean + "\n")
    show(page, "document")
    lines = ty.editor_state(page, "document")["lines"]
    starts = [i for i, line in enumerate(lines) if line.strip() == "proof"]
    if lean.count("\n") == 1 and "example" in lean:
        # The proof of the second one: what comes before it is another theorem.
        starts, which = starts[1:], 0
    proof = [i for i in range(starts[0] + 1, len(lines)) if lines[i].strip()]
    at = proof[which]
    indent = lines[at][: len(lines[at]) - len(lines[at].lstrip())]
    replace_line(page, "document", at, indent + sentence)
    settle(page)
    after = ty.source_of(page)
    assert after == HEADER + wanted + "\n", f"{sentence!r} over {lines[at]!r} gives\n{after}"
    # A sentence inside a block of Lean is kept, but it cannot be read there yet: see ARCHITECTURE.md.
    # And a proof can be over before the Lean that was there.
    is_nested = "cases n with" in lean or "/- first -/" in lean
    assert is_nested or badge(page) == "✓ Verified", f"{sentence!r} gives {badge(page)}:\n{after}"


def check_example(page, lean, claim, other, wanted):
    load(page, HEADER + lean + "\n")
    show(page, "document")
    lines = ty.editor_state(page, "document")["lines"]
    at = next((i for i, line in enumerate(lines) if line.strip() == claim), None)
    assert at is not None, f"the claim is not shown: {lines}"
    replace_line(page, "document", at, "  " + other)
    settle(page)
    after = ty.source_of(page)
    assert after == HEADER + wanted + "\n", f"{other!r} gives\n{after}"
    assert badge(page) == "✓ Verified", f"{other!r} gives {badge(page)}:\n{after}"


def check_compact(page):
    """A header, a proof, a comment and another theorem on one line: an edit of one keeps the others."""
    failed = []
    for lean, name in COMPACT:
        try:
            check_compact_theorem(page, lean, name)
        except AssertionError as e:
            failed.append(f"{lean!r}: {e}")
    for lean, which, sentence, wanted in COMPACT_PROOFS:
        try:
            check_compact_proof(page, lean, which, sentence, wanted)
        except AssertionError as e:
            failed.append(f"{lean!r}: {e}")
    for lean, claim, other, wanted in EXAMPLES:
        try:
            check_example(page, lean, claim, other, wanted)
        except AssertionError as e:
            failed.append(f"{lean!r}: {e}")
    assert not failed, "\n".join(failed)
    print(f"[PASS] {len(COMPACT)} compact proofs are shown, and another title changes only the name")


DETAILS = [
    "@[simp] theorem aa (n : Nat) : n + 0 = n := by simp",
    "theorem aa {n : Nat} : n = n := rfl\nexample : 1 = 1 := aa",
    "theorem aa (P : Prop) (myProof : P) : P := by exact myProof",
    "/-- Author documentation. -/\n@[simp] theorem aa (n : Nat) : n + 0 = n := by simp",
    "open Nat in\n/-- 𝒜 -/ @[simp] theorem aa {n : Nat} (hyp : n = 0) : n + 0 = 0 := by simpa using hyp\nexample : 0 + 0 = 0 := aa rfl",
]


def check_details_of(page, lean):
    source = HEADER + lean + "\n"
    load(page, source)
    show(page, "document")
    lines = ty.editor_state(page, "document")["lines"]
    at = lines.index("proof") - 1
    # Spaces say nothing, wherever they are, so nothing changes.
    for place, key in [("End", "Space"), ("Home", "Space")]:
        ty.put_cursor(page, "document", at)
        page.keyboard.press(place)
        page.keyboard.press(key)
        settle(page)
        assert ty.source_of(page) == source, f"a space makes it\n{ty.source_of(page)}"
    page.keyboard.press("Backspace")
    settle(page)
    # The same claim in other words is English now, and the rest stays.
    claim = lines[at].strip()
    replace_line(page, "document", at, "  " + claim.removeprefix("Then ") if claim.startswith("Then ") else "  Then " + claim)
    settle(page)
    after = ty.source_of(page)
    assert "distill theorem" in after and badge(page) == "✓ Verified", f"{badge(page)}:\n{after}"
    for part in ["simp", "/-- Author documentation. -/", "/-- 𝒜 -/", "{n : Nat}", "(myProof : P)", "(hyp : n = 0)", "open Nat in"]:
        if part in lean:
            assert part in after, f"'{part}' is gone:\n{after}"
    assert not any("distill_signature" in l or "/--" in l for l in ty.editor_state(page, "document")["lines"]), "Document view shows it"
    # Again, now that it is in English, and with another title.
    ty.put_cursor(page, "document", next(i for i, l in enumerate(ty.editor_state(page, "document")["lines"]) if l.startswith("distill theorem")))
    page.keyboard.press("End")
    page.keyboard.type(" too")
    settle(page)
    assert badge(page) == "✓ Verified", f"another title gives {badge(page)}:\n{ty.source_of(page)}"


def check_lean_details(page):
    """English does not say what is implicit or documented. An edit of it does not take that away."""
    failed = []
    for lean in DETAILS:
        try:
            check_details_of(page, lean)
        except AssertionError as e:
            failed.append(f"{lean!r}: {e}")
    assert not failed, "\n".join(failed)
    print(f"[PASS] {len(DETAILS)} theorems keep what English does not say, and a space changes nothing")


# A formula, and what the reader has to see of it, without spaces.
PICTURES = [
    ("(a b : Nat) (h : a < b) : ((a - b : Nat) : Int) > (a : Int) - (b : Int) := by omega", "a-Nb>a-Zb"),
    ("(a b : Nat) (h : a < b) : ((a - b : Nat) : Int) ≠ (a : Int) - (b : Int) := by omega", "a-Nb"),
    (": ((1 / 2 : Nat) : Rat) ≠ (1 : Rat) / 2 := by decide +kernel", "⌊1/2⌋"),
    (": (1 : Nat) - 2 = 0 ∧ (1 : Int) - 2 ≠ 0 := ⟨rfl, by decide⟩", "1-N2=0"),
    ("(a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by omega", "a+b=a+b"),
    # The page once said "5 = 0 and 5 ≠ 0" here.
    (": (5 : Fin 5).val = 0 ∧ (5 : Fin 6).val ≠ 0 := by decide", "5Fin(5)=0"),
    (": (5 : Fin 5).val = 0 ∧ (5 : Fin 6).val ≠ 0 := by decide", "5Fin(6)"),
    (": ((255 : UInt8) + 1).toNat = 0 ∧ ((255 : UInt16) + 1).toNat ≠ 0 := by decide +kernel", "255+UInt81"),
    (": ((255 : UInt8) + 1).toNat = 0 ∧ ((255 : UInt16) + 1).toNat ≠ 0 := by decide +kernel", "255+UInt161"),
    (": @HDiv.hDiv Nat Nat Nat ⟨fun _ _ => 7⟩ 1 2 = 7 := rfl", "/N,own"),
]


def check_pictures(page):
    """Formulas that are different do not look alike, and the others say nothing that a reader does not need."""
    for statement, expected in PICTURES:
        load(page, HEADER + f"theorem different {statement}\n")
        show(page, "document")
        seen = "".join(page.evaluate(
            "() => Array.from(document.querySelectorAll('.katex-mathml mrow, .katex-html')).map((e) => e.textContent).join(' | ')").split()).replace("−", "-")
        assert expected in seen, f"{expected} is not in {seen}"
        if "N" not in expected and "⌊" not in expected:
            assert "Z" not in seen, f"a type that nobody needs is in {seen}"
    print(f"[PASS] {len(PICTURES)} formulas with several kinds of numbers have one reading each")


def check_explanations(page):
    """The minus sign says which subtraction it is, and its subscript what becomes of the result."""
    load(page, HEADER + "theorem different (a b : Nat) (h : a < b) : ((a - b : Nat) : Int) > (a : Int) - (b : Int) := by omega\n")
    show(page, "document")
    for key, words in [("minusNat", "never negative"), ("asNatInt", "taken as an element of"), ("minusInt", "can be negative")]:
        page.mouse.move(5, 5)
        time.sleep(0.4)
        page.locator(f".katex-html [data-says='{key}']").first.hover()
        page.wait_for_function("(w) => document.body.innerText.replace(/\\s+/g, ' ').includes(w)", arg=words, timeout=8000)
    print("[PASS] an operation explains which one it is")


def check_still_to_show(page):
    """What is left to show comes up when the author pauses, goes with the next letter, and can be folded and opened again."""
    card = page.locator(".still-to-show")
    load(page, HEADER + "distill theorem demo\n  Let A, B, and C be sets.\n  Suppose that A ⊆ B and B ⊆ C.\n  Then A ⊆ C.\nproof\n  Let x ∈ A.\n")
    show(page, "document")
    time.sleep(3)
    assert card.count() == 0, "nobody has written anything, and the card is there"
    line = page.evaluate("() => window.__distill.getHybridSource().split('\\n').findIndex((l) => l.includes('Let x ∈ A'))")
    ty.put_cursor(page, "document", line)
    page.keyboard.press("End")
    page.keyboard.press("Enter")
    ty.type_text(page, "Then x ∈ B.")
    assert card.count() == 0, "the card is there while the author types"
    card.wait_for(timeout=15000)
    said = " ".join(card.inner_text().split())
    assert "You know" in said and "Still to show" in said, said
    assert "⊢" not in said and ":=" not in said, said
    page.keyboard.press("Backspace")
    page.wait_for_function("() => !document.querySelector('.still-to-show')", timeout=1000)
    card.wait_for(timeout=15000)
    card.get_by_role("button", name="Fold").click()
    ty.type_text(page, ".")
    card.wait_for(timeout=15000)
    assert "You know" not in card.inner_text(), "the card was folded and is open again"
    card.click()
    assert "You know" in card.inner_text(), "the card does not open again"
    print("[PASS] what is left to show comes up in a pause")


FIRST_COURSE = """import Distill
open Distill Distill.Set Distill.English

distill theorem subsets
  Let A, B, and C be sets.
  Suppose that A ⊆ B and C ⊆ A.
  Then C ⊆ B.
proof
  Let x ∈ C.
  Since C ⊆ A, x ∈ A.
  Then x ∈ A or x ∈ C.
  Therefore, x ∈ B.
"""


def check_first_course(page):
    """The setting for a first course points out what a step leaves out. It is part of the document, and undo takes it back."""
    load(page, FIRST_COURSE)

    def said() -> list[str]:
        return [d["message"] for d in page.evaluate("() => window.__distill.getDiagnostics()") if d["severity"] == 2]

    def choose(name: str):
        page.get_by_role("button", name="File ▾").click()
        page.get_by_role("button", name=name).click()
        settle(page)

    assert badge(page) == "✓ Verified" and said() == [], said()
    choose("explain every step")
    assert 'set_option distill.stepSize "small"' in ty.source_of(page)
    assert len(said()) == 1 and "further above" in said()[0], said()
    assert "Verified" in badge(page), f"a step that says less is still right: {badge(page)}"
    ty.take_screenshot(page, "review-first-course-on")
    choose("routine steps")
    assert ty.source_of(page) == FIRST_COURSE and said() == []
    choose("explain every step")
    page.get_by_title("Undo (Ctrl+Z)").click()
    page.wait_for_function("(s) => window.__distill.getHybridSource() === s", arg=FIRST_COURSE, timeout=5000)
    print("[PASS] the setting for a first course points out what a step leaves out, and can be undone")


def check_declarations(page):
    """A structure, an inductive type and an instance read like a textbook, also if they were written in Lean, and can be edited."""
    load(page, HEADER + "structure Interval where\n  lo : Int\n  hi : Int\n  ordered : lo ≤ hi\n\ninductive Tree where\n  | leaf\n  | node (l : Tree) (n : Nat) (r : Tree)\n")
    show(page, "document")
    lines = [line.strip() for line in ty.editor_state(page, "document")["lines"]]
    for line in ["An interval consists of integers lo and hi such that lo ≤ hi.", "- Leaf is a tree.", "These are the only trees."]:
        assert line in lines, f"'{line}' is not in {lines}"
    replace_line(page, "document", lines.index("An interval consists of integers lo and hi such that lo ≤ hi."),
                 "  An interval consists of integers lo and hi such that lo < hi.")
    settle(page)
    assert badge(page) == "✓ Verified", f"{badge(page)}:\n{ty.source_of(page)}"
    show(page, "code")
    code = "\n".join(ty.editor_state(page, "code")["lines"])
    assert "ordered : lo < hi" in code, code
    refused = lean_accepts(ty.source_of(page) + "\nexample (I : Interval) : I.lo < I.hi := I.ordered\n")
    assert not refused, refused
    load(page, HEADER + "structure Point where\n  x : Int\n\ninstance : Add Point := ⟨fun p q => ⟨p.x + q.x⟩⟩\n")
    show(page, "document")
    lines = [line.strip() for line in ty.editor_state(page, "document")["lines"]]
    at = next((i for i, line in enumerate(lines) if line.startswith("We define p + q to be")), None)
    assert at is not None, lines
    replace_line(page, "document", at, "  We define p + q to be ⟨p.x + q.x + 1⟩.")
    settle(page)
    assert badge(page) == "✓ Verified", f"{badge(page)}:\n{ty.source_of(page)}"
    refused = lean_accepts(ty.source_of(page) + "\nexample (p q : Point) : (p + q).x = p.x + q.x + 1 := rfl\n")
    assert not refused, refused
    # What the page shows is what the author wrote. A law is called `distinct` in Lean, and that word is in the sentence.
    load(page, HEADER + "distill def pointed set\n  A pointed set is a set K with distinct elements 0 and 1 such that for all a ∈ K:\n  - a = a.\n")
    show(page, "document")
    seen = " ".join(page.locator(".english-editor .cm-content").inner_text().split())
    assert "with distinct elements 0 and 1" in seen, seen
    # Several declarations are one definition. An edit of it takes the place of all of them.
    load(page, HEADER + """class RingOps (R : Type u) where
  add : R → R → R
  zero : R

instance [RingOps R] : Add R := ⟨RingOps.add⟩
instance [RingOps R] : Zero R := ⟨RingOps.zero⟩

class MyRing (R : Type u) extends RingOps R where
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a

theorem zero_add' [MyRing R] (a : R) : 0 + a = a := by
  rw [MyRing.add_comm]
  exact MyRing.add_zero a
""")
    show(page, "document")
    lines = [line.strip() for line in ty.editor_state(page, "document")["lines"]]
    whole = "A my ring is a set R with a binary operation + and an element 0 such that for all a, b ∈ R:"
    assert whole in lines and not any("RingOps" in line for line in lines), lines
    replace_line(page, "document", lines.index("- a + 0 = a."), "  - a + 0 = a and 0 + a = a.")
    settle(page)
    show(page, "code")
    code = "\n".join(ty.editor_state(page, "code")["lines"])
    for part in ["class RingOps", ": Add R := ⟨RingOps.add⟩", ": Zero R := ⟨RingOps.zero⟩", "add_zero : ∀ (a : R), a + 0 = a ∧ 0 + a = a"]:
        assert code.count(part) == 1, f"'{part}' is not once in\n{code}"
    # The theorem below used the old law.
    assert badge(page) != "✓ Verified", badge(page)
    edited = ty.source_of(page)
    load(page, edited.replace("exact MyRing.add_zero a", "exact (MyRing.add_zero a).1"))
    assert badge(page) == "✓ Verified", f"{badge(page)}:\n{ty.source_of(page)}"
    print("[PASS] definitions read like a textbook, and an edit of one reaches the Lean")


HALF_TYPED = ["Then n + 0 = n", "Then n + 0 =", "Then", "Then n * n = 2e.", "Then n + 0 = n foo.", "Suppose that n is nice.\n  Then n + 0 = n"]


def check_half_typed(page):
    """While a sentence is not finished, the page has what the author wrote and nothing else, and typing on changes only that line."""
    for said in HALF_TYPED:
        source = "import Distill\nopen Distill Distill.English\n\ndistill theorem first\n  Let n be an integer.\n  " + said
        source += "\nproof\n  We have n + 0 = n.\n\ndistill theorem second\n  Let m be an integer.\n  Then m = m.\nproof\n  Hence m = m.\n"
        load(page, source)
        show(page, "document")
        lines = ty.editor_state(page, "document")["lines"]
        shown = [line.strip() for line in lines if line.strip()]
        written = [line.strip() for line in source.splitlines() if line.strip()]
        assert shown == written, f"{said!r}: the page has {shown}"
        at = next(i for i, line in enumerate(lines) if line.strip() == said.splitlines()[-1].strip())
        ty.put_cursor(page, "document", at)
        page.keyboard.press("End")
        page.keyboard.type(" x")
        settle(page)
        now, want = ty.source_of(page).rstrip(), source.replace(said + "\nproof", said + " x\nproof").rstrip()
        assert now == want, f"{said!r}: typing on made {now!r}"
        print(f"[PASS] half typed: {said!r}")


CHECKS = {
    "half typed": check_half_typed,
    "declarations": check_declarations,
    "consumers": check_consumers,
    "spaces in a text": check_spaces,
    "explanations": check_explanations,
    "still to show": check_still_to_show,
    "pictures": check_pictures,
    "lean details": check_lean_details,
    "compact": check_compact,
    "badge": check_badge,
    "meaning": check_meaning,
    "new line at the end": check_new_line_at_end,
    "context": check_context,
    "context of tactics": check_context_of_tactics,
    "details": check_details,
    "level": check_level,
    "stale details": check_stale_details,
    "prose": check_prose,
    "comments": check_comments,
    "unknown command": check_unknown_command,
    "there and back": check_there_and_back,
    "drafts": check_drafts,
    "files": check_files_in_a_row,
    "undone edit": check_undone_edit,
    "two tabs": check_two_tabs,
    "tabs at once": check_tabs_at_once,
    "accounts and room": check_accounts_and_room,
    "first course": check_first_course,
    "unverified": check_unverified,
    "refused": check_refused,
    "verified": check_verified,
}


def main() -> int:
    wanted = sys.argv[1:]
    failed = []
    with running_servers("review"):
        with ty.sync_playwright() as p:
            browser = ty.launch_browser(p)
            for name, check in CHECKS.items():
                if wanted and not any(w in name for w in wanted):
                    continue
                page = browser.new_page(viewport={"width": 1360, "height": 860})
                page.goto(URL, wait_until="networkidle")
                settle(page)
                try:
                    check(page)
                    ty.take_screenshot(page, f"review-{name.replace(' ', '-')}")
                except Exception as e:  # noqa: BLE001 - each check is reported by itself
                    failed.append(name)
                    print(f"[FAIL] {name}: {e}")
                    ty.take_screenshot(page, f"review-{name.replace(' ', '-')}-failed")
                page.close()
            browser.close()
    print("\nTHE FINDINGS OF THE REVIEW ARE FIXED" if not failed else f"\nFAILED: {', '.join(failed)}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
