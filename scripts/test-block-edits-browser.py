#!/usr/bin/env python3
"""
Realistic-typing (50-150 ms/key) browser tests for Distill's typed block model.

Covers editing each block kind in each view:
  1. Prose block (Document view)
  2. Theorem header (Document view & Code view)
  3. English proof step (Document view)
  4. Lean proof step (Code view)
  5. Explicit Remark inside a proof (Document view)
  6. Promoting a generated detail to authored steps (Document view)

For every edit:
  - Uses realistic randomized per-keystroke delays (50-150 ms).
  - Verifies untouched blocks stay byte-for-byte identical in `getHybridSource()`.
  - Verifies Undo (`Control+z`) and Redo (`Control+y`) restore the exact byte-identical state.
"""

import random
import time
from pathlib import Path
from PIL import Image, ImageChops
from playwright.sync_api import sync_playwright

from servers import running_servers

from test_browser import launch_browser, press_to_change, press_until, show_view, wait_settled

ROOT = Path(__file__).resolve().parent.parent
RNG = random.Random(20261220)

MULTI_BLOCK_DOC = """import Distill
open Distill Distill.Set Distill.English

/-! # Chapter 1: Set Basics -/

distill theorem first demo
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Remark: keep this hypothesis in mind.
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.

theorem second_demo {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  have hA : x ∈ A := hx.left
  have hB : x ∈ B := hx.right
  exact ⟨hB, hA⟩
"""

UNTOUCHED_PROSE = "/-! # Chapter 1: Set Basics -/"
UNTOUCHED_DECL_1 = """distill theorem first demo
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Remark: keep this hypothesis in mind.
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection."""
UNTOUCHED_DECL_2 = """theorem second_demo {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  have hA : x ∈ A := hx.left
  have hB : x ∈ B := hx.right
  exact ⟨hB, hA⟩"""


def wait_incomplete(page):
    """Wait for `Incomplete`, failing if an unfinished document is ever called `Verified`."""
    status = page.wait_for_function(
        """() => {
            const s = window.__distill.getToolbarStatus();
            return s === 'Incomplete' || s === 'Verified' ? s : false;
        }""",
        timeout=30000,
    ).json_value()
    assert status == "Incomplete", f"Unfinished document reported as {status}"


def compare_with_baseline(page, name: str, clip: dict, max_diff_pct: float = 2.0):
    approved = ROOT / "tests" / "visual-baselines" / f"{name}.png"
    actual = approved.with_suffix(".actual.png")
    page.screenshot(path=str(actual), clip=clip)
    old, new = Image.open(approved).convert("RGB"), Image.open(actual).convert("RGB")
    assert abs(old.width - new.width) <= 2 and abs(old.height - new.height) <= 2, (
        f"{name}: size changed from {old.size} to {new.size}; review {actual}"
    )
    changed = sum(1 for px in ImageChops.difference(old, new.resize(old.size)).getdata() if max(px) > 24)
    pct = 100 * changed / (old.width * old.height)
    assert pct <= max_diff_pct, f"{name}: {pct:.2f}% of pixels changed; review {actual}"
    actual.unlink()


def hover_glyph(page, line_text: str, glyph: str, nth: int = 0) -> str:
    """Hover one rendered KaTeX glyph on the Document-view line containing `line_text`; return the card."""
    point = page.evaluate(
        """([lineText, glyph, nth]) => {
            for (const line of document.querySelectorAll('.english-editor .cm-line')) {
                if (!line.textContent.includes(lineText)) continue;
                // Other sentences of the paragraph can have the same words.
                const texts = document.createTreeWalker(line, NodeFilter.SHOW_TEXT);
                let start = texts.nextNode();
                while (start && !start.nodeValue.includes(lineText)) start = texts.nextNode();
                const isAfter = (e) => !start || e === start || Boolean(start.compareDocumentPosition(e) & Node.DOCUMENT_POSITION_FOLLOWING);
                const hits = [...line.querySelectorAll('.katex-html *')]
                    .filter((e) => isAfter(e) && e.children.length === 0 && e.textContent.trim() === glyph);
                if (!hits[nth]) continue;
                const r = hits[nth].getBoundingClientRect();
                return { x: r.x + r.width / 2, y: r.y + r.height / 2 };
            }
            return null;
        }""",
        [line_text, glyph, nth],
    )
    assert point, f"No glyph {glyph!r} on line {line_text!r}"
    page.mouse.move(4, 4)
    page.wait_for_selector(".cm-distill-hover-card", state="detached")
    page.mouse.move(point["x"] - 1, point["y"])
    page.mouse.move(point["x"], point["y"], steps=2)
    page.wait_for_selector(".cm-distill-hover-card", timeout=4000)
    cards = page.locator(".cm-distill-hover-card")
    assert cards.count() == 1, f"Expected one card for {glyph!r}, got {cards.count()}"
    return cards.first.inner_text()


def hover_words(page, line_text: str, words: str) -> str:
    """Hover `words` on the Document-view line containing `line_text`; return the card."""
    point = page.evaluate(
        """([lineText, words]) => {
            for (const line of document.querySelectorAll('.english-editor .cm-line')) {
                if (!line.textContent.includes(lineText)) continue;
                // Other sentences of the paragraph can have the same words.
                const texts = document.createTreeWalker(line, NodeFilter.SHOW_TEXT);
                let start = texts.nextNode();
                while (start && !start.nodeValue.includes(lineText)) start = texts.nextNode();
                const isAfter = (e) => !start || e === start || Boolean(start.compareDocumentPosition(e) & Node.DOCUMENT_POSITION_FOLLOWING);
                const walk = document.createTreeWalker(line, NodeFilter.SHOW_TEXT);
                for (let node; (node = walk.nextNode()); ) {
                    const at = node.nodeValue.indexOf(words);
                    if (at < 0 || !isAfter(node)) continue;
                    const range = document.createRange();
                    range.setStart(node, at);
                    range.setEnd(node, at + words.length);
                    const r = range.getBoundingClientRect();
                    return { x: r.x + r.width / 2, y: r.y + r.height / 2 };
                }
            }
            return null;
        }""",
        [line_text, words],
    )
    assert point, f"No {words!r} on line {line_text!r}"
    page.mouse.move(4, 4)
    page.wait_for_selector(".cm-distill-hover-card", state="detached")
    page.mouse.move(point["x"] - 1, point["y"])
    page.mouse.move(point["x"], point["y"], steps=2)
    page.wait_for_selector(".cm-distill-hover-card", timeout=4000)
    return page.locator(".cm-distill-hover-card").first.inner_text()


def type_realistic(page, text: str):
    """Type character-by-character with realistic 50-150 ms human inter-key delays."""
    for ch in text:
        delay_ms = RNG.randint(50, 150)
        page.keyboard.type(ch, delay=0)
        time.sleep(delay_ms / 1000.0)


def press_realistic(page, key: str, count: int = 1):
    for _ in range(count):
        page.keyboard.press(key)
        time.sleep(RNG.randint(50, 110) / 1000.0)


def goto_line_end(page, editor_sel: str, line_index_0: int):
    """Focus the editor and move the caret to the end of 0-based `line_index_0`."""
    # A row of the page is no line of the source: the lines of a paragraph run on.
    page.locator(f"{editor_sel} .cm-content").evaluate(
        """(content, [n, isWhole]) => {
            const { view } = content.cmTile ?? content.cmView;
            const line = view.state.doc.line(n + 1);
            view.focus();
            view.dispatch({ selection: { anchor: isWhole ? line.from : line.to, head: line.to }, scrollIntoView: true });
        }""",
        [line_index_0, False],
    )
    time.sleep(0.08)


def select_line(page, editor_sel: str, line_index_0: int):
    """Select the words of the 0-based line, without its indentation and newline."""
    page.locator(f"{editor_sel} .cm-content").evaluate(
        """(content, n) => {
            const { view } = content.cmTile ?? content.cmView;
            const { from, to, text } = view.state.doc.line(n + 1);
            view.focus();
            view.dispatch({ selection: { anchor: from + text.search(/\\S|$/), head: to }, scrollIntoView: true });
        }""",
        line_index_0,
    )
    time.sleep(0.08)


def assert_undo_redo_exact(page, before_src: str, after_src: str, label: str, max_undos: int = 6):
    assert after_src != before_src, f"[{label}] edit did not change hybrid source"
    # Undo until before_src is restored (handles multi-group edits cleanly)
    undos = 0
    source = page.evaluate("() => window.__distill.getHybridSource()")
    while source != before_src:
        assert undos < max_undos, f"[{label}] Undo did not restore exact source!\nExpected:\n{before_src}\nGot:\n{source}"
        source = press_to_change(page, "Control+z")
        undos += 1

    # Redo the same number of times and verify exact after_src
    for _ in range(undos):
        source = press_to_change(page, "Control+y")
    assert source == after_src, f"[{label}] Redo did not restore exact edited source!\nExpected:\n{after_src}\nGot:\n{source}"

    # Leave state restored to before_src for the next isolated block test
    for _ in range(undos):
        source = press_to_change(page, "Control+z")
    assert source == before_src
    wait_settled(page)


def run_tests():
    with running_servers("block-edits") as url:
        with sync_playwright() as p:
            browser = launch_browser(p)
            page = browser.new_page(viewport={"width": 1280, "height": 840})
            # ── 0. First-paint neutral loading state (before first inspection lands) ──
            page.goto(url, wait_until="domcontentloaded")
            page.wait_for_selector("#doc-pane", timeout=5000)
            time.sleep(0.08)
            fp = page.evaluate("""() => ({
                structured: Boolean(window.__distill?.isStructuredFromLean?.()),
                overlayVisible: Boolean(document.querySelector('.doc-loading-overlay')),
                visibleText: (document.querySelector('#doc-pane')?.innerText || '').trim()
            })""")
            if not fp["structured"]:
                assert fp["overlayVisible"], f"Expected neutral loading overlay before first inspection, got: {fp}"
                assert "distill theorem" not in fp["visibleText"], f"Raw distill theorem visible on first paint: {fp}"
                assert "import Distill" not in fp["visibleText"], f"Raw import visible on first paint: {fp}"
                assert "/-!" not in fp["visibleText"], f"Raw /-! prose visible on first paint: {fp}"
                assert "Loading document" in fp["visibleText"], f"Expected Loading document label, got: {fp}"
            wait_settled(page)
            assert page.locator(".doc-loading-overlay").count() == 0, "Loading overlay must disappear after first inspection"
            print("[PASS] 0. First-paint neutral loading state verified (no raw source flash before inspection)")

            # Load our multi-block test document
            page.evaluate("(src) => window.__distill.loadSource(src)", MULTI_BLOCK_DOC)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && (window.__distill.getInspection()?.declarations || []).length === 2",
                timeout=30000,
            )
            base_src = page.evaluate("() => window.__distill.getHybridSource()")
            assert UNTOUCHED_PROSE in base_src
            assert UNTOUCHED_DECL_1 in base_src
            assert UNTOUCHED_DECL_2 in base_src
            time.sleep(0.45)

            # ── 1. Prose block edit (Document view) ──
            eng_lines = page.evaluate("() => window.__distill.getEnglishText().split('\\n')")
            prose_ln = next(i for i, l in enumerate(eng_lines) if "# Chapter 1: Set Basics" in l)
            goto_line_end(page, ".english-editor", prose_ln)
            type_realistic(page, " (Rev 2)")
            time.sleep(0.35)
            after_prose = page.evaluate("() => window.__distill.getHybridSource()")
            assert "/-! # Chapter 1: Set Basics (Rev 2) -/" in after_prose, f"Prose edit missing: {after_prose}"
            assert UNTOUCHED_DECL_1 in after_prose, "Decl 1 mutated when editing prose!"
            assert UNTOUCHED_DECL_2 in after_prose, f"Decl 2 mutated when editing prose!\nBASE:\n{base_src!r}\nAFTER:\n{after_prose!r}"
            assert_undo_redo_exact(page, base_src, after_prose, "Prose (Document)")
            print("[PASS] 1. Prose block realistic typing (50-150 ms/key): untouched decls byte-identical + exact undo/redo")

            # ── 2a. Theorem header edit (Document view) ──
            eng_lines = page.evaluate("() => window.__distill.getEnglishText().split('\\n')")
            hdr_ln = next(i for i, l in enumerate(eng_lines) if l.startswith("distill theorem first demo"))
            goto_line_end(page, ".english-editor", hdr_ln)
            type_realistic(page, " revised")
            time.sleep(0.35)
            after_hdr_eng = page.evaluate("() => window.__distill.getHybridSource()")
            assert "distill theorem first demo revised" in after_hdr_eng, f"Header edit missing: {after_hdr_eng}"
            assert UNTOUCHED_PROSE in after_hdr_eng, "Prose mutated when editing English header!"
            assert UNTOUCHED_DECL_2 in after_hdr_eng, "Decl 2 mutated when editing English header!"
            assert_undo_redo_exact(page, base_src, after_hdr_eng, "Header (Document)")
            print("[PASS] 2a. English theorem header realistic typing: untouched blocks byte-identical + exact undo/redo")

            # ── 2b. Theorem header edit (Code view) ──
            show_view(page, "Code")
            lean_lines = page.evaluate("() => window.__distill.getLeanText().split('\\n')")
            lean_hdr_ln = next(i for i, l in enumerate(lean_lines) if l.startswith("theorem second_demo"))
            # Move to end of `second_demo` identifier
            page.locator(".lean-editor .cm-content").click()
            page.keyboard.press("Control+Home")
            for _ in range(lean_hdr_ln):
                page.keyboard.press("ArrowDown")
            for _ in range(len("theorem second_demo")):
                page.keyboard.press("ArrowRight")
            time.sleep(0.08)
            type_realistic(page, "_v2")
            time.sleep(0.35)
            after_hdr_lean = page.evaluate("() => window.__distill.getHybridSource()")
            assert "theorem second_demo_v2" in after_hdr_lean, f"Lean header edit missing: {after_hdr_lean}"
            assert UNTOUCHED_PROSE in after_hdr_lean, "Prose mutated when editing Lean header!"
            assert UNTOUCHED_DECL_1 in after_hdr_lean, "Decl 1 mutated when editing Lean header!"
            assert_undo_redo_exact(page, base_src, after_hdr_lean, "Header (Code)")
            print("[PASS] 2b. Lean theorem header realistic typing: untouched blocks byte-identical + exact undo/redo")

            # ── 3. Lean step edit (Code view) ──
            lean_lines = page.evaluate("() => window.__distill.getLeanText().split('\\n')")
            lean_step_ln = next(i for i, l in enumerate(lean_lines) if l.strip() == "exact ⟨hB, hA⟩")
            goto_line_end(page, ".lean-editor", lean_step_ln)
            type_realistic(page, " -- done")
            time.sleep(0.35)
            after_lean_step = page.evaluate("() => window.__distill.getHybridSource()")
            assert "exact ⟨hB, hA⟩ -- done" in after_lean_step, f"Lean step edit missing: {after_lean_step}"
            assert UNTOUCHED_PROSE in after_lean_step, "Prose mutated when editing Lean step!"
            assert UNTOUCHED_DECL_1 in after_lean_step, "Decl 1 (English steps) mutated when editing Lean step!"
            assert_undo_redo_exact(page, base_src, after_lean_step, "Lean step (Code)")
            print("[PASS] 3. Lean step realistic typing (Code view): untouched blocks byte-identical + exact undo/redo")

            # ── 4. English step edit (Document view) ──
            show_view(page, "Document")
            eng_lines = page.evaluate("() => window.__distill.getEnglishText().split('\\n')")
            eng_step_ln = next(i for i, l in enumerate(eng_lines) if "Let x ∈ C." in l)
            goto_line_end(page, ".english-editor", eng_step_ln)
            press_realistic(page, "Backspace", 1)
            type_realistic(page, " be arbitrary.")
            time.sleep(0.35)
            after_eng_step = page.evaluate("() => window.__distill.getHybridSource()")
            assert "Let x ∈ C be arbitrary." in after_eng_step, f"English step edit missing: {after_eng_step}"
            assert UNTOUCHED_PROSE in after_eng_step, "Prose mutated when editing English step!"
            assert "  Remark: keep this hypothesis in mind." in after_eng_step, "Remark mutated when editing English step!"
            assert UNTOUCHED_DECL_2 in after_eng_step, "Decl 2 mutated when editing English step!"
            assert_undo_redo_exact(page, base_src, after_eng_step, "English step (Document)")
            print("[PASS] 4. English step realistic typing (Document view): untouched blocks byte-identical + exact undo/redo")

            # ── 5. Remark edit inside proof (Document view) ──
            eng_lines = page.evaluate("() => window.__distill.getEnglishText().split('\\n')")
            rem_ln = next(i for i, l in enumerate(eng_lines) if "Remark: keep this hypothesis in mind." in l)
            goto_line_end(page, ".english-editor", rem_ln)
            press_realistic(page, "Backspace", 1)
            type_realistic(page, " throughout.")
            time.sleep(0.35)
            after_rem = page.evaluate("() => window.__distill.getHybridSource()")
            assert "  Remark: keep this hypothesis in mind throughout." in after_rem, f"Remark edit missing: {after_rem}"
            assert UNTOUCHED_PROSE in after_rem, "Prose mutated when editing remark!"
            assert "  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection." in after_rem
            assert UNTOUCHED_DECL_2 in after_rem, "Decl 2 mutated when editing remark!"
            assert_undo_redo_exact(page, base_src, after_rem, "Remark (Document)")
            print("[PASS] 5. Remark realistic typing (Document view): untouched blocks byte-identical + exact undo/redo")

            # ── 6. An explanation is not in the text of the author (Document view) ──
            wait_settled(page)
            before_open = page.evaluate("() => [window.__distill.getHybridSource(), window.__distill.getEnglishText()]")
            page.locator('.english-editor .cm-distill-mark[aria-label$="the explanation"]').first.click()
            passage = page.locator(".english-editor .cm-distill-passage").first
            passage.wait_for(state="visible", timeout=5000)
            assert passage.inner_text().strip(), "an explanation without words"
            assert passage.evaluate("el => !el.isContentEditable"), "the words of Distill can be edited"
            passage.click()
            after_open = page.evaluate("() => [window.__distill.getHybridSource(), window.__distill.getEnglishText()]")
            assert after_open == before_open, "opening an explanation changed the text"
            assert passage.count(), "a click into the explanation closes it"
            print("[PASS] 6. An explanation opens below its sentence, cannot be edited, and is not in the text")

            # ── 6b. Writing an explanation into the proof (Document view) ──
            before_all = after_open[0]
            before_promote = before_all.rstrip("\n") + """

distill theorem chain
  Let A, B, and C be sets with A ⊆ B and B ⊆ C. Then A ⊆ C.
proof
  Let x ∈ A.
  So x ∈ C.
"""
            page.evaluate("(s) => window.__distill.loadSource(s)", before_promote)
            wait_settled(page)
            before_promote = page.evaluate("() => window.__distill.getHybridSource()")
            page.locator('.english-editor .cm-distill-mark[aria-label="Open the explanation"]').last.click()
            passage = page.locator(".english-editor .cm-distill-passage:not(.cm-distill-between)").first
            passage.hover()
            passage.locator(".cm-distill-write").click()
            time.sleep(0.35)
            after_promote = page.evaluate("() => window.__distill.getHybridSource()")
            assert after_promote != before_promote, "the explanation was not written into the source"
            assert UNTOUCHED_PROSE in after_promote, "Prose mutated when writing an explanation!"
            assert UNTOUCHED_DECL_2 in after_promote, "Decl 2 mutated when writing an explanation!"
            assert_undo_redo_exact(page, before_promote, after_promote, "Write an explanation (Document)")
            page.evaluate("(s) => window.__distill.loadSource(s)", before_all)
            wait_settled(page)
            # What two cases rest on is above the first of them until the author says it.
            page.evaluate("(s) => window.__distill.loadSource(s)", before_all.rstrip("\n") + """

distill theorem two cases
  Let n be an integer with n ≥ 2. Then n ^ 2 ≥ 4.
proof
  Case 1: n = 2. Then n ^ 2 ≥ 4.
  Case 2: n ≥ 3. Then n ^ 2 ≥ 4.
""")
            wait_settled(page)
            before_cases = page.evaluate("() => window.__distill.getHybridSource()")
            between = page.locator(".english-editor .cm-distill-between").last
            between.scroll_into_view_if_needed()
            between.hover()
            between.locator(".cm-distill-write").click()
            time.sleep(0.35)
            after_cases = page.evaluate("() => window.__distill.getHybridSource()")
            first = "  Case 1: n = 2. Then n ^ 2 ≥ 4."
            assert after_cases == before_cases.replace(first, "  Either n = 2 or n ≥ 3.\n" + first), after_cases
            assert_undo_redo_exact(page, before_cases, after_cases, "Add what the cases rest on (Document)")
            press_to_change(page, "Control+y")
            wait_settled(page)
            said = page.locator(".english-editor .cm-distill-between").all_inner_texts()
            assert not any("3" in s for s in said), f"it is said twice: {said}"
            page.evaluate("(s) => window.__distill.loadSource(s)", before_all)
            wait_settled(page)
            print("[PASS] 6b. An explanation is written into the proof: untouched blocks byte-identical + exact undo/redo")

            # ── Helper for multi-line realistic typing ──
            def type_multiline_realistic(lines_to_type):
                for idx, ln_txt in enumerate(lines_to_type):
                    if idx > 0:
                        press_realistic(page, "Enter", 1)
                        # Clear only auto-inserted indentation on the new line, never the newline itself
                        page.keyboard.press("End")
                        page.keyboard.press("Shift+Home")
                        if page.evaluate("() => (window.getSelection()?.toString() || '').length > 0"):
                            page.keyboard.press("Backspace")
                    type_realistic(page, ln_txt)

            # ── 7a. Cross-block: Select all -> Delete -> Type new theorem from scratch (Document view) ──
            show_view(page, "Document")
            wait_settled(page)
            before_sel_all_doc = page.evaluate("() => window.__distill.getHybridSource()")
            page.locator(".english-editor .cm-content").click()
            time.sleep(0.1)
            page.keyboard.press("Control+a")
            time.sleep(0.08)
            press_realistic(page, "Backspace", 1)
            time.sleep(0.2)
            type_multiline_realistic([
                "distill theorem self subset",
                "  Let A be a set.",
                "  Then A ⊆ A.",
                "proof",
                "  Let x ∈ A.",
                "  Therefore, x ∈ A.",
            ])
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && (window.__distill.getInspection()?.declarations || []).length === 1",
                timeout=30000,
            )
            after_sel_all_doc = page.evaluate("() => window.__distill.getHybridSource()")
            assert "distill theorem self subset" in after_sel_all_doc, f"New theorem missing: {after_sel_all_doc}"
            assert_undo_redo_exact(page, before_sel_all_doc, after_sel_all_doc, "Select-all + retype (Document)", max_undos=20)
            wait_settled(page)
            print("[PASS] 7a. Select all -> delete -> type new theorem from scratch (Document view) + exact undo/redo")

            # ── 7b. Cross-block: Select all -> Delete -> Type new theorem from scratch (Code view) ──
            show_view(page, "Code")
            before_sel_all_code = page.evaluate("() => window.__distill.getHybridSource()")
            page.locator(".lean-editor .cm-content").click()
            time.sleep(0.1)
            page.keyboard.press("Control+a")
            time.sleep(0.08)
            press_realistic(page, "Backspace", 1)
            time.sleep(0.2)
            type_multiline_realistic([
                "import Distill",
                "",
                "theorem fresh_id (P : Prop) (h : P) : P := by",
                "  exact h",
            ])
            wait_settled(page)
            page.wait_for_function(
                "() => (window.__distill.getInspection()?.declarations || []).length === 1 && window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0",
                timeout=30000,
            )
            after_sel_all_code = page.evaluate("() => window.__distill.getHybridSource()")
            assert "theorem fresh_id" in after_sel_all_code, f"New Lean theorem missing: {after_sel_all_code}"
            assert_undo_redo_exact(page, before_sel_all_code, after_sel_all_code, "Select-all + retype (Code)", max_undos=20)
            wait_settled(page)
            print("[PASS] 7b. Select all -> delete -> type new theorem from scratch (Code view) + exact undo/redo")

            # ── 8a. Cross-block: Paste prose + def + 2 theorems into middle of document (Document view) ──
            show_view(page, "Document")
            wait_settled(page)
            before_paste_doc = page.evaluate("() => window.__distill.getHybridSource()")
            # Click the last step of Decl 1 in Live Preview, then ArrowDown once onto the blank line between Decl 1 and Decl 2
            english = page.evaluate("() => window.__distill.getEnglishText()").split("\n")
            goto_line_end(page, ".english-editor", next(i for i, l in enumerate(english) if "definition of intersection" in l))
            page.keyboard.press("ArrowDown")
            time.sleep(0.08)
            paste_doc_payload = (
                "\n# Inserted Section\n\n"
                "def myId {α : Type} (x : α) : α := x\n\n"
                "distill theorem pasted one\n"
                "  Let A be a set.\n"
                "  Then A ⊆ A.\n"
                "proof\n"
                "  Let x ∈ A.\n"
                "  Therefore, x ∈ A.\n\n"
                "distill theorem pasted two\n"
                "  Let A and B be sets.\n"
                "  Then A ∩ B ⊆ A.\n"
                "proof\n"
                "  Let x ∈ A ∩ B.\n"
                "  Since x ∈ A ∩ B, x ∈ A by the definition of intersection.\n"
            )
            page.keyboard.insert_text(paste_doc_payload)
            time.sleep(0.4)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && (window.__distill.getInspection()?.declarations || []).length === 5",
                timeout=30000,
            )
            after_paste_doc = page.evaluate("() => window.__distill.getHybridSource()")
            assert "/- # Inserted Section -/" in after_paste_doc, f"Pasted prose not wrapped: {after_paste_doc}"
            assert UNTOUCHED_PROSE in after_paste_doc, "Prose 1 mutated on middle paste (Document)!"
            assert UNTOUCHED_DECL_1 in after_paste_doc, "Decl 1 mutated on middle paste (Document)!"
            assert UNTOUCHED_DECL_2 in after_paste_doc, "Decl 2 mutated on middle paste (Document)!"
            assert_undo_redo_exact(page, before_paste_doc, after_paste_doc, "Paste multi-decl (Document)", max_undos=6)
            wait_settled(page)
            print("[PASS] 8a. Paste prose + def + 2 theorems into middle (Document view): untouched blocks byte-identical + 5 decls verified + exact undo/redo")

            # ── 8b. Cross-block: Paste prose + def + 2 theorems into middle of document (Code view) ──
            show_view(page, "Code")
            before_paste_code = page.evaluate("() => window.__distill.getHybridSource()")
            lean_lines = page.evaluate("() => window.__distill.getLeanText()").split("\n")
            blank_between_code = next(
                i for i, l in enumerate(lean_lines)
                if l == "" and i > 5 and i + 1 < len(lean_lines) and lean_lines[i + 1].startswith("theorem second_demo")
            )
            goto_line_end(page, ".lean-editor", blank_between_code)
            paste_code_payload = (
                "\n/-! # Code Inserted -/\n\n"
                "def myIdCode {α : Type} (x : α) : α := x\n\n"
                "theorem pasted_code_one {α : Type} (A : Set α) : A ⊆ A := by\n"
                "  intro x hx\n"
                "  exact hx\n\n"
                "theorem pasted_code_two {α : Type} (A B : Set α) : A ∩ B ⊆ A := by\n"
                "  intro x hx\n"
                "  exact hx.left\n"
            )
            page.keyboard.insert_text(paste_code_payload)
            time.sleep(0.4)
            wait_settled(page)
            page.wait_for_function(
                "() => (window.__distill.getInspection()?.declarations || []).length === 5 && window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0",
                timeout=30000,
            )
            after_paste_code = page.evaluate("() => window.__distill.getHybridSource()")
            assert UNTOUCHED_PROSE in after_paste_code, "Prose 1 mutated on middle paste (Code)!"
            assert UNTOUCHED_DECL_1 in after_paste_code, "Decl 1 (English) mutated on middle paste (Code)!"
            assert UNTOUCHED_DECL_2 in after_paste_code, "Decl 2 mutated on middle paste (Code)!"
            assert_undo_redo_exact(page, before_paste_code, after_paste_code, "Paste multi-decl (Code)", max_undos=6)
            wait_settled(page)
            print("[PASS] 8b. Paste prose + def + 2 theorems into middle (Code view): untouched blocks byte-identical + 5 decls verified + exact undo/redo")

            # ── 9a & 9b. Cross-block: Cut selection spanning end of Decl 1 and start of Decl 2, keeping Prose 1 & Decl 3 byte-identical ──
            UNTOUCHED_DECL_3 = """theorem third_untouched {α : Type} (A : Set α) : A ⊆ A := by
  intro x hx
  exact hx"""
            THREE_DECL_DOC = MULTI_BLOCK_DOC + "\n" + UNTOUCHED_DECL_3 + "\n"
            page.evaluate("(src) => window.__distill.loadSource(src)", THREE_DECL_DOC)
            wait_settled(page)
            page.wait_for_function(
                "() => (window.__distill.getInspection()?.declarations || []).length === 3 && window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0",
                timeout=30000,
            )
            base_three = page.evaluate("() => window.__distill.getHybridSource()")
            assert UNTOUCHED_PROSE in base_three and UNTOUCHED_DECL_3 in base_three

            # 9a: Cut in Document view spanning end of Decl 1 -> start of Decl 2
            show_view(page, "Document")
            last_step_el = page.locator(".english-editor .cm-line", has_text="definition of intersection").first
            last_step_el.click()
            page.keyboard.press("Home")
            # Select across the blank line and into Decl 2's header
            for _ in range(3):
                page.keyboard.press("Shift+ArrowDown")
            press_to_change(page, "Control+x")
            after_cut_doc = page.evaluate("() => window.__distill.getHybridSource()")
            assert after_cut_doc != base_three, "Cross-decl cut did not modify hybrid source (Document)"
            assert UNTOUCHED_PROSE in after_cut_doc, "Prose 1 mutated on cross-decl cut (Document)!"
            assert UNTOUCHED_DECL_3 in after_cut_doc, "Decl 3 (untouched Lean decl) mutated on cross-decl cut (Document)!"
            assert_undo_redo_exact(page, base_three, after_cut_doc, "Cross-decl cut (Document)", max_undos=6)
            wait_settled(page)
            print("[PASS] 9a. Cut spanning end of Decl 1 -> start of Decl 2 (Document view): Prose 1 & Decl 3 byte-identical + exact undo/redo")

            # 9b: Cut in Code view spanning end of Decl 1 -> start of Decl 2
            show_view(page, "Code")
            lean_lines = page.evaluate("() => window.__distill.getLeanText()").split("\n")
            cut_start_code = next(i for i, l in enumerate(lean_lines) if "theorem second_demo" in l) - 2
            page.locator(".lean-editor .cm-content").click()
            page.keyboard.press("Control+Home")
            for _ in range(cut_start_code):
                page.keyboard.press("ArrowDown")
            page.keyboard.press("Home")
            for _ in range(3):
                page.keyboard.press("Shift+ArrowDown")
            press_to_change(page, "Control+x")
            after_cut_code = page.evaluate("() => window.__distill.getHybridSource()")
            assert after_cut_code != base_three, "Cross-decl cut did not modify hybrid source (Code)"
            assert UNTOUCHED_PROSE in after_cut_code, "Prose 1 mutated on cross-decl cut (Code)!"
            assert UNTOUCHED_DECL_3 in after_cut_code, "Decl 3 mutated on cross-decl cut (Code)!"
            assert_undo_redo_exact(page, base_three, after_cut_code, "Cross-decl cut (Code)", max_undos=6)
            wait_settled(page)
            print("[PASS] 9b. Cut spanning end of Decl 1 -> start of Decl 2 (Code view): Prose 1 & Decl 3 byte-identical + exact undo/redo")


            # ── 10. Realistic char-by-char Lean typing never inserts sorry or comments out tactics ──
            ADDON_A_DOC = """import Distill
open Distill Distill.Set

theorem addon_a_typing {α : Type} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) :
    C ⊆ A ∩ B := by
"""
            page.evaluate("(src) => window.__distill.loadSource(src)", ADDON_A_DOC)
            wait_settled(page)
            show_view(page, "Code")
            page.locator(".lean-editor .cm-content").click()
            page.keyboard.press("Control+End")
            page.keyboard.press("Enter")
            time.sleep(0.1)

            typed_so_far = ""
            proof_chunks = [
                ("  intro x hx", 0.35),
                ("\n  have hA : x ∈ A := hCA x hx", 0.35),
                ("\n  exac", 0.65),  # Deliberately broken tactic; wait so inspection runs on error state!
                ("t ⟨hA, hCB x hx⟩", 0.2),
            ]
            for chunk, pause_after in proof_chunks:
                for ch in chunk:
                    if ch == "\n":
                        page.keyboard.press("Enter")
                        page.keyboard.press("End")
                        page.keyboard.press("Shift+Home")
                        if page.evaluate("() => (window.getSelection()?.toString() || '').length > 0"):
                            page.keyboard.press("Backspace")
                        typed_so_far += "\n"
                    else:
                        if ord(ch) > 127:
                            page.keyboard.insert_text(ch)
                        else:
                            page.keyboard.type(ch, delay=0)
                        typed_so_far += ch
                    time.sleep(RNG.uniform(0.05, 0.11))
                    cur_hybrid = page.evaluate("() => window.__distill.getHybridSource()")
                    assert "sorry" not in cur_hybrid, (
                        f"FAILED: 'sorry' inserted during Lean typing! typed={typed_so_far!r}\n{cur_hybrid}"
                    )
                    assert "-- " not in cur_hybrid, (
                        f"FAILED: line commented out during Lean typing! typed={typed_so_far!r}\n{cur_hybrid}"
                    )
                    last_typed_line = typed_so_far.split("\n")[-1].strip()
                    if last_typed_line:
                        assert last_typed_line in cur_hybrid, (
                            f"FAILED: stored source lost typed text {last_typed_line!r}!\n{cur_hybrid}"
                        )
                time.sleep(pause_after)
                # Re-verify after inspection settles on broken/partial state
                cur_hybrid = page.evaluate("() => window.__distill.getHybridSource()")
                assert "sorry" not in cur_hybrid, f"FAILED after pause: 'sorry' inserted!\n{cur_hybrid}"
                assert "-- " not in cur_hybrid, f"FAILED after pause: line commented out!\n{cur_hybrid}"

            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0 && window.__distill.getToolbarStatus() === 'Verified'",
                timeout=30000,
            )
            final_addon_a = page.evaluate("() => window.__distill.getHybridSource()")
            assert "intro x hx" in final_addon_a and "exact ⟨hA, hCB x hx⟩" in final_addon_a
            assert "sorry" not in final_addon_a and "-- " not in final_addon_a
            print("[PASS] 10. char-by-char Lean typing (incl. broken states) never inserts sorry or comments out tactics, finishes Verified")

            # ── 11a. Mixed English+Lean decl cut across end -> next decl start (both Document & Code views) ──
            MIXED_TWO_DOC = """import Distill
open Distill Distill.Set Distill.English

distill theorem mixed_first
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  intro x hx
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  have hB : x ∈ B := hCB x hx
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.

theorem mixed_second {α : Type} {A B : Set α} (h : A ⊆ B) : A ⊆ B := by
  intro x hx
  exact h x hx
"""
            page.evaluate("(src) => window.__distill.loadSource(src)", MIXED_TWO_DOC)
            wait_settled(page)
            page.wait_for_function(
                "() => (window.__distill.getInspection()?.declarations || []).length === 2 && window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0",
                timeout=30000,
            )
            base_mixed = page.evaluate("() => window.__distill.getHybridSource()")

            # 11a-i: Document view cross-decl cut
            show_view(page, "Document")
            english = page.evaluate("() => window.__distill.getEnglishText()").split("\n")
            select_line(page, ".english-editor", next(i for i, l in enumerate(english) if "definition of intersection" in l))
            page.keyboard.press("ArrowLeft")
            for _ in range(3):
                page.keyboard.press("Shift+ArrowDown")
            press_to_change(page, "Control+x")
            wait_settled(page)
            steps_after_doc_cut = page.evaluate("() => window.__distill.getHybridSteps()")
            step_pairs_doc = [(s["origin"], "\n".join(s["rawLines"]).strip()) for s in steps_after_doc_cut]
            assert ("lean", "intro x hx") in step_pairs_doc, f"(Doc cut) lost Lean step 1: {step_pairs_doc}"
            assert ("english", "Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.") in step_pairs_doc, (
                f"(Doc cut) lost English step 2: {step_pairs_doc}"
            )
            assert ("lean", "have hB : x ∈ B := hCB x hx") in step_pairs_doc, f"(Doc cut) lost Lean step 3: {step_pairs_doc}"
            hybrid_after_doc_cut = page.evaluate("() => window.__distill.getHybridSource()")
            assert "  exact h x hx" in hybrid_after_doc_cut and "Therefore, x ∈ B." not in hybrid_after_doc_cut, (
                f"(Doc cut) did not preserve Decl 2 untouched Lean step byte-for-byte:\n{hybrid_after_doc_cut}"
            )
            press_until(page, "Control+z", lambda now: now == base_mixed, "(Doc cut) undo mismatch")
            wait_settled(page)

            # 11a-ii: Code view cross-decl cut
            show_view(page, "Code")
            lean_mixed_lines = page.evaluate("() => window.__distill.getLeanText()").split("\n")
            cut_idx = next(i for i, l in enumerate(lean_mixed_lines) if "theorem mixed_second" in l) - 2
            page.locator(".lean-editor .cm-content").click()
            page.keyboard.press("Control+Home")
            for _ in range(cut_idx):
                page.keyboard.press("ArrowDown")
            page.keyboard.press("Home")
            for _ in range(3):
                page.keyboard.press("Shift+ArrowDown")
            press_to_change(page, "Control+x")
            wait_settled(page)
            steps_after_code_cut = page.evaluate("() => window.__distill.getHybridSteps()")
            step_pairs_code = [(s["origin"], "\n".join(s["rawLines"]).strip()) for s in steps_after_code_cut]
            assert ("lean", "intro x hx") in step_pairs_code, f"(Code cut) lost Lean step 1: {step_pairs_code}"
            assert ("english", "Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.") in step_pairs_code, (
                f"(Code cut) lost English step 2: {step_pairs_code}"
            )
            assert ("lean", "have hB : x ∈ B := hCB x hx") in step_pairs_code, f"(Code cut) lost Lean step 3: {step_pairs_code}"
            hybrid_after_code_cut = page.evaluate("() => window.__distill.getHybridSource()")
            assert "  exact h x hx" in hybrid_after_code_cut and "Therefore, x ∈ B." not in hybrid_after_code_cut, (
                f"(Code cut) did not preserve Decl 2 untouched Lean step byte-for-byte:\n{hybrid_after_code_cut}"
            )
            press_until(page, "Control+z", lambda now: now == base_mixed, "(Code cut) undo mismatch")
            wait_settled(page)
            print("[PASS] 11a. both views: cross-decl cut on mixed English+Lean decl preserves every untouched step sourceMode & source byte-for-byte")

            # 11b. An unfinished section that mixes English and Lean is edited one step at a time in Code view
            page.evaluate("(src) => window.__distill.loadSource(src)", """import Distill
open Distill Distill.Set Distill.English

distill theorem mixed_section
  Let A, B, and C be sets.
  Suppose that A ⊆ B and B ⊆ C.
  Then A ⊆ C ∧ A ⊆ B.
proof
  We show that A ⊆ C.
    intro x hx
    Since A ⊆ B and x ∈ A, x ∈ B.
  Since A ⊆ C and A ⊆ B, A ⊆ C ∧ A ⊆ B.
""")
            wait_settled(page)
            wait_incomplete(page)
            show_view(page, "Code")
            before_section = page.evaluate("() => window.__distill.getHybridSource()")
            code = page.evaluate("() => window.__distill.getLeanText()").split("\n")
            closing = code.index("    sorry")
            assert code[closing - 2] == "    intro x hx", f"(mixed section) steps are not on their own lines: {code}"
            goto_line_end(page, ".lean-editor", closing)
            page.keyboard.press("Shift+Home")
            for ch in "exact hBC x (hAB x hx)":
                page.keyboard.type(ch, delay=0)
                time.sleep(0.05)
            page.wait_for_function("() => window.__distill.getToolbarStatus() === 'Verified'", timeout=30000)
            after_section = page.evaluate("() => window.__distill.getHybridSource()")
            expected_section = before_section.replace(
                "x ∈ A, x ∈ B.\n", "x ∈ A, x ∈ B.\n    exact hBC x (hAB x hx)\n"
            )
            assert after_section == expected_section, f"(mixed section) other steps changed:\n{after_section}"
            assert_undo_redo_exact(page, before_section, after_section, "Mixed section", max_undos=30)
            wait_settled(page)
            print("[PASS] 11b. Code view: typing over the sorry of a mixed section adds one Lean step to it and changes nothing else")

            # 11c. Paste into middle of a Lean-authored declaration from Document view
            LEAN_ONLY_DOC = """import Distill
open Distill Distill.Set

theorem lean_mid_paste {α : Type} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) :
    C ⊆ A ∩ B := by
  intro x hx
  have hA : x ∈ A := hCA x hx
  exact ⟨hA, hCB x hx⟩
"""
            page.evaluate("(src) => window.__distill.loadSource(src)", LEAN_ONLY_DOC)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified'",
                timeout=30000,
            )
            show_view(page, "Document")
            step1_el = page.locator(".english-editor .cm-line", has_text="Let").nth(1)
            step1_el.click()
            page.keyboard.press("End")
            page.keyboard.insert_text("\n  Remark: middle paste check.\n  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.")
            time.sleep(0.5)
            wait_settled(page)
            steps_after_mid_paste = page.evaluate("() => window.__distill.getHybridSteps()")
            step_pairs_paste = [(s["origin"], "\n".join(s["rawLines"]).strip()) for s in steps_after_mid_paste]
            assert ("lean", "intro x hx") in step_pairs_paste, f"(mid-paste) lost Lean step 1: {step_pairs_paste}"
            assert ("lean", "have hA : x ∈ A := hCA x hx") in step_pairs_paste, f"(mid-paste) lost Lean step 2: {step_pairs_paste}"
            assert ("lean", "exact ⟨hA, hCB x hx⟩") in step_pairs_paste, f"(mid-paste) lost Lean step 3: {step_pairs_paste}"
            print("[PASS] 11c. Document view: paste into middle of Lean-authored decl keeps all untouched steps Lean-authored byte-for-byte")

            # ── 12. Live LaTeX while typing an unfinished sentence ──
            LIVE_LATEX_DOC = """import Distill
open Distill Distill.Set Distill.English

distill theorem live_latex_demo
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Let x ∈ C.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.
"""
            page.evaluate("(src) => window.__distill.loadSource(src)", LIVE_LATEX_DOC)
            wait_settled(page)
            show_view(page, "Document")
            let_line = page.locator(".english-editor .cm-line", has_text="Let").first
            let_line.click()
            page.keyboard.press("End")
            page.keyboard.press("Enter")
            # Type an UNFINISHED sentence (no period, not yet verified by Lean)
            for ch in "  Because C ⊆ A and x ∈ C, we have ":
                if ord(ch) > 127:
                    page.keyboard.insert_text(ch)
                else:
                    page.keyboard.type(ch, delay=0)
                time.sleep(0.025)
            time.sleep(0.15)
            # Move cursor slightly or keep on same line — KaTeX widgets for C ⊆ A and x ∈ C must render live
            unfinished_katex = page.evaluate("""() => {
                const lines = Array.from(document.querySelectorAll('.english-editor .cm-line'));
                const target = lines.find(l => (l.textContent || '').includes('we have'));
                if (!target) return { found: false, count: 0, text: '' };
                return { found: true, count: target.querySelectorAll('.katex').length, text: target.textContent || '' };
            }""")
            assert unfinished_katex["found"] and unfinished_katex["count"] >= 2, (
                f"FAILED: expected >= 2 live KaTeX widgets on unfinished line, got {unfinished_katex}"
            )
            print(f"[PASS] 12. live KaTeX rendered ({unfinished_katex['count']} formulas) while typing unfinished sentence")

            # ── 13. Styled hover popup verification + visual baseline screenshot ──
            HOVER_DOC = """import Distill
open Distill Distill.Set Distill.English

distill theorem hover_demo
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.
"""
            page.evaluate("(src) => window.__distill.loadSource(src)", HOVER_DOC)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified'",
                timeout=30000,
            )
            show_view(page, "Document")
            # Hover over 'intersection' token (definition hoverable) using real mouse movement
            hover_pt = page.evaluate("""() => {
                const lines = document.querySelectorAll('.english-editor .cm-line');
                for (const ln of lines) {
                    const walker = document.createTreeWalker(ln, NodeFilter.SHOW_TEXT);
                    let node;
                    while ((node = walker.nextNode())) {
                        const idx = (node.nodeValue || '').indexOf('intersection');
                        if (idx >= 0) {
                            const r = document.createRange();
                            r.setStart(node, idx + 2);
                            r.setEnd(node, idx + 8);
                            const rect = r.getBoundingClientRect();
                            return { x: rect.left + rect.width / 2, y: rect.top + rect.height / 2 };
                        }
                    }
                }
                return null;
            }""")
            assert hover_pt is not None, "FAILED: could not locate 'intersection' token"
            page.mouse.move(hover_pt["x"], hover_pt["y"], steps=5)
            page.wait_for_selector(".cm-distill-hover-card", timeout=5000)
            time.sleep(0.25)
            hover_styles = page.evaluate("""() => {
                const card = document.querySelector('.cm-distill-hover-card');
                const kind = card?.querySelector('.cm-distill-hover-kind');
                const name = card?.querySelector('.cm-distill-hover-name');
                if (!card) return null;
                const cs = getComputedStyle(card);
                const kcs = kind ? getComputedStyle(kind) : null;
                return {
                    bg: cs.backgroundColor,
                    border: cs.borderTopWidth,
                    shadow: cs.boxShadow,
                    radius: cs.borderRadius,
                    kindText: kind?.textContent?.trim() || '',
                    kindBg: kcs?.backgroundColor || '',
                    nameText: name?.textContent?.trim() || '',
                    rect: card.getBoundingClientRect().toJSON(),
                };
            }""")
            assert hover_styles is not None, "FAILED: hover card missing"
            assert hover_styles["bg"] not in ("", "rgba(0, 0, 0, 0)", "transparent"), f"FAILED: unstyled bg {hover_styles}"
            assert hover_styles["border"] != "0px", f"FAILED: missing border {hover_styles}"
            assert hover_styles["shadow"] != "none", f"FAILED: missing box-shadow {hover_styles}"
            assert hover_styles["kindText"] != "", f"FAILED: missing kind pill {hover_styles}"

            # Compare with the approved image. A changed look needs the maintainer's approval: the new
            # capture is written next to the approved one as `*.actual.png` for review.
            r = hover_styles["rect"]
            clip_x = max(0, r["x"] - 48)
            clip_y = max(0, r["y"] - 48)
            clip = {
                "x": clip_x,
                "y": clip_y,
                "width": min(1280 - clip_x, r["width"] + 96),
                "height": min(800 - clip_y, r["height"] + 96),
            }
            compare_with_baseline(page, "hover-popup-definition", clip)
            print(f"[PASS] 13. hover popup styled ({hover_styles['kindText']}, bg={hover_styles['bg']}, border={hover_styles['border']}) and matches its baseline")

            # ── 14. Authored goal step ("We show that P.") & Lean `show` + `· exact` edited from English view ──
            LEAN_SHOW_DOC = """import Distill
open Distill Distill.Set

theorem lean_show_goal_edit {α : Type} {A B : Set α} : A ∩ B ⊆ A := by
  intro x hx
  show x ∈ A
  · exact hx.left
"""
            page.evaluate("(src) => window.__distill.loadSource(src)", LEAN_SHOW_DOC)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified'",
                timeout=30000,
            )
            show_view(page, "Document")
            eng_show_before = page.evaluate("() => window.__distill.getEnglishText()")
            assert "We show that x ∈ A." in eng_show_before, f"Test 14 FAILED: missing goal header:\n{eng_show_before}"
            assert "    Since x ∈ A ∩ B, x ∈ A by the definition of intersection." in eng_show_before, (
                f"Test 14 FAILED: missing indented authored child:\n{eng_show_before}"
            )
            # Edit the child sentence from English view
            child_line = page.locator(".english-editor .cm-line", has_text="definition of intersection").first
            child_line.click()
            page.keyboard.press("Home")
            page.keyboard.press("Shift+End")
            page.keyboard.insert_text("    Therefore, x ∈ A by the definition of intersection.")
            time.sleep(0.4)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0",
                timeout=30000,
            )
            hybrid_show_after = page.evaluate("() => window.__distill.getHybridSource()")
            assert "We show that x ∈ A." in hybrid_show_after, f"Test 14 FAILED: goal header lost:\n{hybrid_show_after}"
            assert "Therefore, x ∈ A by the definition of intersection." in hybrid_show_after, (
                f"Test 14 FAILED: edited child lost:\n{hybrid_show_after}"
            )
            assert "  intro x hx" in hybrid_show_after, f"Test 14 FAILED: untouched Lean intro step mutated:\n{hybrid_show_after}"
            print("[PASS] 14. Lean `show` + `· exact` goal step renders indented child in Document view and verifies after editing from English view")


            # ── 15. Typing an English case split in Document view ──
            CASE_SPLIT_START = """import Distill
open Distill Distill.English

distill theorem browser case split
  Let P be a proposition.
  Then P ∨ ¬P.
proof
"""
            page.evaluate("(src) => window.__distill.loadSource(src)", CASE_SPLIT_START)
            wait_settled(page)
            show_view(page, "Document")
            page.locator(".english-editor .cm-content").click()
            page.keyboard.press("Control+End")
            for ln in [
                "  We consider two cases.",
                "  Case P holds.",
                "    Since P, P ∨ ¬P.",
                "  Case ¬P holds.",
                "    Since ¬P, P ∨ ¬P.",
            ]:
                page.keyboard.insert_text(ln)
                page.keyboard.press("Enter")
                page.keyboard.press("End")
                page.keyboard.press("Shift+Home")
                if page.evaluate("() => (window.getSelection()?.toString() || '').length > 0"):
                    page.keyboard.press("Backspace")
                time.sleep(0.08)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0",
                timeout=30000,
            )
            lean_case_view = page.evaluate("() => window.__distill.getLeanText()")
            assert "by_cases" in lean_case_view, f"Test 15 FAILED: Lean view missing by_cases:\n{lean_case_view}"
            print("[PASS] 15. typing English case split in Document view verifies cleanly and emits by_cases in Code view")

            # ── 16. Disjunction case split: type to Verified, edit branch preserving sibling, unfinished case error on case line ──
            DISJ_CASE_START = """import Distill
open Distill Distill.English

distill theorem browser disj cases
  Let P and Q be propositions.
  Suppose that P ∨ Q.
  Then Q ∨ P.
proof
"""
            page.evaluate("(src) => window.__distill.loadSource(src)", DISJ_CASE_START)
            wait_settled(page)
            show_view(page, "Document")
            page.locator(".english-editor .cm-content").click()
            page.keyboard.press("Control+End")
            for ln in [
                "  Since P ∨ Q, we consider two cases.",
                "  Case P holds.",
                "    Since P, Q ∨ P.",
                "  Case Q holds.",
                "    Since Q, Q ∨ P.",
            ]:
                page.keyboard.insert_text(ln)
                page.keyboard.press("Enter")
                page.keyboard.press("End")
                page.keyboard.press("Shift+Home")
                if page.evaluate("() => (window.getSelection()?.toString() || '').length > 0"):
                    page.keyboard.press("Backspace")
                time.sleep(0.08)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0",
                timeout=30000,
            )
            lean_disj_view = page.evaluate("() => window.__distill.getLeanText()")
            assert ("rcases" in lean_disj_view or "Or.elim" in lean_disj_view) and "by_cases" not in lean_disj_view, (
                f"Test 16a FAILED: expected rcases/Or.elim (not by_cases) in Code view:\n{lean_disj_view}"
            )
            hybrid_disj_before = page.evaluate("() => window.__distill.getHybridSource()")
            sibling_block = "  Case Q holds.\n    Since Q, Q ∨ P."
            assert sibling_block in hybrid_disj_before, (
                f"Test 16a FAILED: missing sibling block before edit:\n{hybrid_disj_before}"
            )

            # 16b. Edit Case P branch and confirm sibling Case Q source is byte-for-byte unchanged
            eng_lines_16 = page.evaluate("() => window.__distill.getEnglishText()").splitlines()
            branch_p_idx = next(i for i, l in enumerate(eng_lines_16) if "Since P, Q ∨ P." in l)
            select_line(page, ".english-editor", branch_p_idx)
            page.keyboard.insert_text("Therefore, Q ∨ P.")
            time.sleep(0.3)
            wait_settled(page)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && window.__distill.getDiagnostics().filter(d => d.severity === 1).length === 0",
                timeout=30000,
            )
            hybrid_disj_after_edit = page.evaluate("() => window.__distill.getHybridSource()")
            assert "    Therefore, Q ∨ P." in hybrid_disj_after_edit, (
                f"Test 16b FAILED: edited Case P branch missing:\n{hybrid_disj_after_edit}"
            )
            assert sibling_block in hybrid_disj_after_edit, (
                f"Test 16b FAILED: sibling Case Q branch mutated after editing Case P:\n{hybrid_disj_after_edit}"
            )

            # 16c. Leave Case Q unfinished: one warning on the Case Q line, no errors
            eng_lines_16c = page.evaluate("() => window.__distill.getEnglishText()").splitlines()
            branch_q_idx = next(i for i, l in enumerate(eng_lines_16c) if "Since Q, Q ∨ P." in l)
            select_line(page, ".english-editor", branch_q_idx)
            page.keyboard.insert_text("Remark: still working.")
            page.wait_for_function(
                "() => window.__distill.getDiagnostics().some(d => (d.message || '').includes('This case is not finished:'))",
                timeout=30000,
            )
            wait_settled(page)
            unfin_lines = page.evaluate("() => window.__distill.getHybridSource()").splitlines()
            case_q_idx = next(i for i, l in enumerate(unfin_lines) if l.strip() == "Case Q holds.")
            diags = page.evaluate("() => window.__distill.getDiagnostics()")
            assert [(d["severity"], d["range"]["start"]["line"]) for d in diags] == [(2, case_q_idx)], (
                f"Test 16c FAILED: expected one warning on line {case_q_idx}, got {diags}"
            )
            wait_incomplete(page)
            print("[PASS] 16. Disjunction cases: typed to Verified, branch edit preserved sibling, unfinished case is one warning on its own line")

            # ── 17. Unfinished proofs: Incomplete, `sorry` only in the generated Lean view ──
            unfinished = """import Distill
open Distill Distill.Set Distill.English

distill theorem missing step
  Let A and B be sets.
  Then A ∩ B ⊆ A.
proof
  Let x ∈ A ∩ B.

distill example
  Let P be a proposition.
  Then P ∨ ¬P.
proof"""
            page.evaluate("(src) => window.__distill.loadSource(src)", unfinished)
            page.wait_for_function(
                "() => window.__distill.getDiagnostics().filter(d => d.message.includes('is not finished')).length === 2",
                timeout=30000,
            )
            wait_settled(page)
            wait_incomplete(page)
            assert "sorry" not in page.evaluate("() => window.__distill.getHybridSource()")
            assert page.evaluate("() => window.__distill.getLeanText()").count("\n  sorry") == 2
            show_view(page, "Code")
            page.wait_for_function("() => window.__distill.getLeanViewStatus() === 'idle'", timeout=30000)
            time.sleep(1.5)
            errors = page.evaluate("() => window.__distill.getLeanViewDiagnostics().filter(d => d.severity === 1)")
            assert errors == [], f"Test 17 FAILED: generated Lean has errors: {errors}"
            wait_incomplete(page)
            # Replacing the placeholder finishes the proof, and only then changes the source.
            lean_lines = page.evaluate("() => window.__distill.getLeanText()").splitlines()
            page.locator(".lean-editor .cm-line").nth(lean_lines.index("  sorry")).click()
            page.keyboard.press("Home")
            page.keyboard.press("Shift+End")
            type_realistic(page, "exact hxAB.left")
            page.wait_for_function(
                "() => window.__distill.getDiagnostics().filter(d => d.message.includes('is not finished')).length === 1",
                timeout=30000,
            )
            source = page.evaluate("() => window.__distill.getHybridSource()")
            assert "  Let x ∈ A ∩ B.\n  exact hxAB.left" in source and "sorry" not in source, source
            show_view(page, "Document")
            print("[PASS] 17. Unfinished proofs: Incomplete in both views, placeholder never stored, replacing it finishes the proof")

            # ── 18. Hover: formula symbols, stacked sections, both views ──
            # Every sign says what it stands for here, also + and =, and in words for a reader of mathematics.
            page.evaluate("(src) => window.__distill.loadSource(src)", """import Distill
open Distill Distill.English

distill theorem signs
  Let m be an integer.
  Then m * m + m = m * (m + 1).
proof
  By algebra, m * m + m = m * (m + 1).""")
            page.wait_for_function("() => window.__distill.getDiagnostics().length === 0", timeout=30000)
            wait_settled(page)
            for glyph, expected in [("+", "sum of integers"), ("⋅", "product of integers"), ("=", "is equal to")]:
                card = hover_glyph(page, "Then", glyph)
                assert expected in card, f"{glyph}: {card}"
            hover_doc = """import Distill
open Distill Distill.Set Distill.English

distill theorem hover demo
  Let A₁ and B be sets.
  Then A₁ ∩ B ⊆ B ∪ A₁.
proof
  Let x ∈ A₁ ∩ B.
  Because x ∈ A₁ ∩ B, we have that x ∈ B by the definition of union.
  Since x ∈ B, x ∉ A₁."""
            page.evaluate("(src) => window.__distill.loadSource(src)", hover_doc)
            page.wait_for_function(
                "() => window.__distill.getDiagnostics().some(d => d.severity === 1) && window.__distill.getDiagnostics().some(d => d.severity === 2)",
                timeout=30000,
            )
            wait_settled(page)
            for line, glyph, expected in [
                ("Then", "⊆", "subset"),
                ("Then", "∩", "intersection"),
                ("Then", "∪", "union"),
                ("Then", "B", "B : Set α"),
                ("Then", "1", "A₁ : Set α"),
            ]:
                card = hover_glyph(page, line, glyph)
                assert expected in card and "WARNING" not in card, f"{glyph}: {card}"
            # A message is about its own part of the sentence, and not about the formulas beside it.
            card = hover_glyph(page, "Because", "∈")
            assert "belongs to" in card and "WARNING" not in card, card
            for hover, line, what, first, second in [
                (hover_words, "Because", "union", "WARNING", "DEFINITION"),
                (hover_glyph, "Since", "x", "ERROR", "x : α"),
            ]:
                card = hover(page, line, what)
                assert card.index(first) < card.index(second), f"Stacked card out of order: {card}"
                boxes = page.evaluate("""() => {
                    const card = document.querySelector('.cm-distill-hover-card').getBoundingClientRect();
                    const s = [...document.querySelectorAll('.cm-distill-hover-section')].map((e) => e.getBoundingClientRect());
                    return { sections: s.length, stacked: s.every((r, i) => i === 0 || r.top >= s[i - 1].bottom),
                             inside: s.every((r) => r.left >= card.left && r.right <= card.right + 1),
                             onScreen: card.left >= 0 && card.top >= 0 && card.right <= innerWidth && card.bottom <= innerHeight };
                }""")
                assert boxes == {"sections": 2, "stacked": True, "inside": True, "onScreen": True}, boxes
            # The card stays open while the pointer moves into it.
            box = page.locator(".cm-distill-hover-card").bounding_box()
            page.mouse.move(box["x"] + 20, box["y"] + 12, steps=4)
            time.sleep(0.5)
            assert page.locator(".cm-distill-hover-card").count() == 1, "Card closed when entered"
            # Moving along one formula updates the card.
            page.mouse.move(4, 4)
            first = hover_glyph(page, "Then", "⊆")
            r = page.evaluate("""() => {
                const line = [...document.querySelectorAll('.english-editor .cm-line')].find((l) => l.textContent.includes('Then'));
                const g = [...line.querySelectorAll('.katex-html *')].find((e) => !e.children.length && e.textContent.trim() === '∪').getBoundingClientRect();
                return { x: g.x + g.width / 2, y: g.y + g.height / 2 };
            }""")
            page.mouse.move(r["x"], r["y"], steps=8)
            page.wait_for_function(
                "() => document.querySelector('.cm-distill-hover-card strong')?.textContent === 'union'", timeout=4000
            )
            assert "subset" in first
            # Code view explains diagnostics only.
            show_view(page, "Code")
            page.locator(".lean-editor .cm-line", has_text="theorem hover_demo").hover(position={"x": 120, "y": 8})
            time.sleep(0.6)
            assert page.locator(".cm-distill-hover-card").count() == 0, "Code view must not explain symbols"
            page.locator(".lean-editor .cm-lean-squiggle").first.hover()
            page.wait_for_selector(".cm-distill-hover-card .cm-lean-diag-row", timeout=4000)
            assert page.locator(".cm-distill-hover-card .cm-distill-hover-kind").count() == 0
            print("[PASS] 18. Hover: symbols resolve, diagnostics and definitions stack in one card, Code view shows diagnostics only")

            # ── 19. The stacked card is shown whole, and matches its approved images ──
            show_view(page, "Document")
            page.evaluate("(src) => window.__distill.loadSource(src)", """import Distill
open Distill Distill.Set Distill.English

distill theorem hover demo
  Let A and B be sets.
  Then A ∩ B ⊆ B.
proof
  Let x ∈ A ∩ B.
  Because x ∈ A ∩ B, we have that x ∈ B by the definition of union.""")
            page.wait_for_function(
                "() => window.__distill.getDiagnostics().length === 1 && window.__distill.getDiagnostics()[0].severity === 2",
                timeout=30000,
            )
            wait_settled(page)
            # 560 px leaves no room below the line, so the card must open above it.
            for height in (840, 560):
                page.set_viewport_size({"width": 1280, "height": height})
                time.sleep(0.4)
                hover_words(page, "Because", "union")
                fit = page.evaluate("""() => {
                    const c = document.querySelector('.cm-distill-hover-card'), r = c.getBoundingClientRect();
                    return { onScreen: r.top >= 0 && r.bottom <= innerHeight, whole: c.scrollHeight <= c.clientHeight };
                }""")
                assert fit == {"onScreen": True, "whole": True}, f"Card cut off at height {height}: {fit}"
            page.set_viewport_size({"width": 1280, "height": 840})
            for theme in ("light", "dark"):
                page.emulate_media(color_scheme=theme)
                time.sleep(0.4)
                hover_words(page, "Because", "union")
                time.sleep(0.2)
                r = page.locator(".cm-distill-hover-card").bounding_box()
                clip = {"x": r["x"] - 48, "y": r["y"] - 48, "width": r["width"] + 96, "height": r["height"] + 96}
                compare_with_baseline(page, f"hover-card-stacked-{theme}", clip)
            print("[PASS] 19. Stacked hover card is never cut off and matches its light and dark baselines")

            browser.close()
        print("\nALL REALISTIC-TYPING SINGLE-BLOCK, CROSS-BLOCK & FIRST-PAINT BROWSER TESTS PASSED!")


if __name__ == "__main__":
    run_tests()
