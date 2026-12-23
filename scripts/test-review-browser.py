#!/usr/bin/env python3
"""
What an independent review found, checked in the editor itself, with Lean behind it.

`tests/review` has the documents of the review, and more of the same kind:
  - `unverified`: something in each of these is not checked, shown or not, so no view may say Verified;
  - `verified`: each of these is checked, and every view has to say so;
  - `prose`: an edit in a comment changes the comment and nothing else.

The rest is about the proof context, which belongs to the cursor as it is now, and about what the author
wrote, which survives a reload and another document. Pass part of a check's name to run only that.
"""

import importlib.util
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
spec = importlib.util.spec_from_file_location("typing_browser", ROOT / "scripts/test-typing-browser.py")
ty = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ty)

CASES = ROOT / "tests/review"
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


def check_verified(page):
    for path in sorted((CASES / "verified").glob("*.lean")):
        load(page, path.read_text())
        for view in VIEWS:
            show(page, view)
            assert badge(page) == "✓ Verified", f"{path.name} in {view}: {badge(page)} {title(page)}"
        print(f"[PASS] verified in every view: {path.stem}")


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


def check_drafts(page):
    def pick(sample):
        page.locator("select.sample-select").select_option(sample)
        settle(page)

    def menu(name):
        page.get_by_role("button", name="File ▾").click()
        return page.get_by_role("group", name="File").get_by_role("button", name=name)

    page.evaluate("() => { localStorage.removeItem('distill:drafts'); sessionStorage.clear(); }")
    page.goto(ty.URL, wait_until="networkidle")
    settle(page)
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
    page.get_by_role("button", name="? Guide").click()
    page.get_by_role("button", name="Open live examples").click()
    settle(page)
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


CHECKS = {
    "new line at the end": check_new_line_at_end,
    "context": check_context,
    "prose": check_prose,
    "unknown command": check_unknown_command,
    "there and back": check_there_and_back,
    "drafts": check_drafts,
    "unverified": check_unverified,
    "verified": check_verified,
}


def main() -> int:
    ty.require_free_ports(8081, 4194)
    wanted = sys.argv[1:]
    quiet = dict(stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, cwd=ROOT, env=ty.ENV)
    servers = [
        subprocess.Popen(["node", "--experimental-strip-types", "relay/server.ts"], **quiet),
        subprocess.Popen(
            ["node", "./node_modules/vite/bin/vite.js", "preview", "--host", "127.0.0.1", "--port", "4194", "--strictPort"],
            **quiet,
        ),
    ]
    failed = []
    try:
        ty.wait_port(ty.URL)
        with ty.sync_playwright() as p:
            browser = ty.launch_browser(p)
            for name, check in CHECKS.items():
                if wanted and not any(w in name for w in wanted):
                    continue
                page = browser.new_page(viewport={"width": 1360, "height": 860})
                page.goto(ty.URL, wait_until="networkidle")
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
    finally:
        for server in servers:
            server.terminate()
    print("\nTHE FINDINGS OF THE REVIEW ARE FIXED" if not failed else f"\nFAILED: {', '.join(failed)}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
