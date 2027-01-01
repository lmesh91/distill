#!/usr/bin/env python3
"""
Automated browser tests for Distill's Hybrid Source / Two Views architecture,
shared undo history, expandable details, hover tooltips, and frontend polish.

Tests:
  (a) Author English with distinctive wording, edit a different step in Lean view,
      assert the authored English step is unchanged byte-for-byte in both hybrid
      source and Distill view.
  (b) Edit one step in Distill view and one step in Lean view, confirm the hybrid
      holds one English step and one Lean step and verifies cleanly (0 errors).
  (c) Undo from each view (Ctrl+Z in Lean view and Ctrl+Z in Distill view) uses
      the single shared hybrid undo history.
  (d) Unparseable text is stored as authored and marked unresolved; the other
      view shows a placeholder for it.
  (e) The explanations of sentences are closed by default, open below them, and
      are no part of the text.
  (f) Frontend polish: --font-reading in Document view, no line numbers in
      Distill view, fullscreen Document default with Proof context hidden and
      hairline toggle.
"""

import time
from pathlib import Path
from playwright.sync_api import sync_playwright

from servers import running_servers
from test_browser import launch_browser

ROOT = Path(__file__).resolve().parent.parent
# A proof with a sentence that leaves something to the reader
WRITTEN_IN = """import Distill
open Distill Distill.English

distill theorem chain
  Let A, B, and C be sets with A ⊆ B and B ⊆ C. Then A ⊆ C.
proof
  Let x ∈ A.
  So x ∈ C.
"""


def wait_verified(page, timeout_ms: int = 30000):
    page.wait_for_function(
        """() => {
            const d = window.__distill;
            return d && (d.getStatus() === 'Done' || d.getStatus() === 'Ready') && d.getInspection() !== null;
        }""",
        timeout=timeout_ms,
    )
    time.sleep(0.5)


def wait_lean_view_verified(page, timeout_ms: int = 35000):
    page.wait_for_function(
        """() => {
            const d = window.__distill;
            return d && d.getLeanViewStatus() === 'verified';
        }""",
        timeout=timeout_ms,
    )
    time.sleep(0.3)


def edit_single_line(page, cm_locator, line_index: int, new_line_text: str):
    """Select only the words of the 0-based line_index of a CodeMirror editor, and replace them. The indentation stays."""
    # A row of the page is no line of the source: the lines of a paragraph run on.
    content = cm_locator if cm_locator.evaluate("el => el.matches('.cm-content')") else cm_locator.locator(".cm-content")
    content.evaluate(
        """(content, [n, isWhole]) => {
            const { view } = content.cmTile ?? content.cmView;
            const line = view.state.doc.line(n + 1);
            const begin = line.from + line.text.search(/\\S|$/);
            view.focus();
            view.dispatch({ selection: { anchor: isWhole ? begin : line.to, head: line.to }, scrollIntoView: true });
        }""",
        [line_index, True],
    )
    page.keyboard.insert_text(new_line_text.lstrip())


def run_tests():
    with running_servers("hybrid") as url:
        with sync_playwright() as p:
            browser = launch_browser(p)
            page = browser.new_page(viewport={"width": 1440, "height": 900})
            page.goto(url, wait_until="networkidle")
            wait_verified(page)

            # ── Test (f): Frontend polish defaults ──────────────────────────────
            assert page.locator(".context-hairline").is_visible(), "Context hairline should be visible when Proof context is hidden"
            assert page.locator(".context-pane").count() == 0, "Proof context should be hidden by default"
            assert page.locator(".english-editor .cm-lineNumbers").count() == 0, "Distill view must not have line numbers"
            font_family = page.locator(".english-editor .cm-content").evaluate(
                "el => getComputedStyle(el).fontFamily"
            )
            assert "Source Serif 4" in font_family or "Georgia" in font_family, f"Expected --font-reading, got: {font_family}"
            print("[PASS] (f) Fullscreen Document default, hairline rail, no line numbers, --font-reading active")

            # ── Switch to Split view & Lean sample for (a), (b), (c) ────────────
            page.get_by_role("button", name="Split", exact=True).click()
            time.sleep(0.5)
            page.locator("select.sample-select").select_option("lean-subset-inter")
            wait_verified(page)

            eng_cm = page.locator("#doc-pane .cm-content")
            lean_cm = page.locator(".cm-content").first

            # ── Test (a): Author English with distinctive wording on final step ─
            distinctive = "Since x ∈ A and x ∈ B, we conclude that x ∈ A ∩ B by the definition of intersection."
            eng_lines = page.evaluate("() => window.__distill.getEnglishText()").split("\n")
            target_eng_idx = next(
                i for i, ln in enumerate(eng_lines) if "A ∩ B" in ln and ("Since" in ln or "intersection" in ln)
            )
            indent = eng_lines[target_eng_idx][: len(eng_lines[target_eng_idx]) - len(eng_lines[target_eng_idx].lstrip())]
            edit_single_line(page, eng_cm, target_eng_idx, f"{indent}{distinctive}")
            time.sleep(1.2)
            wait_verified(page)

            # Now edit a DIFFERENT step (`have hB`) in the Lean view
            lean_lines = page.evaluate("() => window.__distill.getLeanText()").split("\n")
            target_lean_idx = next(i for i, ln in enumerate(lean_lines) if "have hB" in ln)
            edit_single_line(page, lean_cm, target_lean_idx, "  have hB : x ∈ B := by exact hCB x hx")
            time.sleep(1.2)
            wait_verified(page)

            hybrid_after_a = page.evaluate("() => window.__distill.getHybridSource()")
            eng_after_a = page.evaluate("() => window.__distill.getEnglishText()")
            assert distinctive in hybrid_after_a, (
                f"Test (a) FAILED: distinctive English step lost from hybrid!\nHybrid:\n{hybrid_after_a}"
            )
            assert distinctive in eng_after_a, (
                f"Test (a) FAILED: distinctive English step changed in Distill view!\nEnglish:\n{eng_after_a}"
            )
            print("[PASS] (a) Authored English step preserved byte-for-byte after editing a different step in Lean view")

            # ── Test (b): Hybrid holds both English and Lean steps & verifies ───
            steps_info = page.evaluate(
                "() => window.__distill.getHybridSteps().map(s => ({ origin: s.origin, authored: s.rawLines.join('\\n') }))"
            )
            origins = [s["origin"] for s in steps_info]
            assert "english" in origins and "lean" in origins, (
                f"Test (b) FAILED: expected both 'english' and 'lean' steps, got: {steps_info}"
            )
            assert any(s["origin"] == "english" and distinctive in s["authored"] for s in steps_info)
            # The line has a piece for the claim and one for its proof.
            lean_pieces = "".join(s["authored"] for s in steps_info if s["origin"] == "lean")
            assert "have hB : x ∈ B := by exact hCB x hx" in lean_pieces, f"Missing Lean step: {steps_info}"
            assert "\n  have hB : x ∈ B := by exact hCB x hx\n" in hybrid_after_a, hybrid_after_a
            diags_b = page.evaluate("() => window.__distill.getDiagnostics().filter(d => d.severity === 1)")
            assert len(diags_b) == 0, f"Test (b) FAILED: unexpected Lean errors in hybrid: {diags_b}"
            print(f"[PASS] (b) Hybrid holds mixed English + Lean steps and verifies with 0 errors ({origins})")

            # ── Test (c): Shared undo from each view ────────────────────────────
            lean_cm.click()
            page.keyboard.press("Control+z")
            time.sleep(0.5)
            hybrid_after_undo1 = page.evaluate("() => window.__distill.getHybridSource()")
            assert "by exact hCB x hx" not in hybrid_after_undo1, (
                f"Test (c) FAILED: Ctrl+Z in Lean view did not undo Lean edit!\n{hybrid_after_undo1}"
            )
            assert distinctive in hybrid_after_undo1, (
                f"Test (c) FAILED: Ctrl+Z in Lean view undid too much!\n{hybrid_after_undo1}"
            )

            eng_cm.click()
            page.keyboard.press("Control+z")
            time.sleep(0.5)
            hybrid_after_undo2 = page.evaluate("() => window.__distill.getHybridSource()")
            assert distinctive not in hybrid_after_undo2, (
                f"Test (c) FAILED: Ctrl+Z in Distill view did not undo English edit!\n{hybrid_after_undo2}"
            )
            print("[PASS] (c) Shared hybrid undo works from both Lean view and Distill view")

            # ── Test (d): Unparseable text stored as authored + placeholder ─────
            eng_lines_d = page.evaluate("() => window.__distill.getEnglishText()").split("\n")
            last_step_idx = next(i for i, ln in enumerate(eng_lines_d) if "A ∩ B" in ln and "Since" in ln)
            bad_line = "  This is completely unparseable gibberish xyz123."
            edit_single_line(page, eng_cm, last_step_idx, bad_line)
            time.sleep(1.5)
            hybrid_bad = page.evaluate("() => window.__distill.getHybridSource()")
            lean_bad = page.evaluate("() => window.__distill.getLeanText()")
            assert "gibberish xyz123" in hybrid_bad, "Test (d) FAILED: unparseable text not kept in hybrid"
            assert "unresolved" in lean_bad.lower() or "sorry" in lean_bad.lower(), (
                f"Test (d) FAILED: Lean view should show placeholder for unresolved step:\n{lean_bad}"
            )
            lv_status_bad = page.evaluate("() => window.__distill.getLeanViewStatus()")
            tb_status_bad = page.evaluate("() => window.__distill.getToolbarStatus()")
            assert lv_status_bad != "verified", f"Test (d) FAILED: Lean view must NOT claim verified on unresolved step, got {lv_status_bad!r}"
            assert tb_status_bad != "Verified", f"Test (d) FAILED: Toolbar must NOT claim Verified on unresolved step, got {tb_status_bad!r}"
            print("[PASS] (d) Unparseable text stored as authored, placeholder shown, and ✓ Verified withheld")

            # Undo back to clean state
            eng_cm.click()
            page.keyboard.press("Control+z")
            time.sleep(1.0)
            wait_verified(page)

            # ── Test (e): Explanations are closed by default, and are no part of the text ─
            marks = page.locator('.english-editor .cm-distill-mark[aria-label$="the explanation"]')
            assert marks.count() >= 1, "Test (e) FAILED: expected at least one sentence with an explanation"
            passages = page.locator(".english-editor .cm-distill-passage")
            assert marks.first.inner_text() == "+" and passages.count() == 0, "Test (e) FAILED: an explanation is open by default"
            source = page.evaluate("() => window.__distill.getHybridSource()")
            page.locator(".cm-line:has(.cm-distill-all)").first.hover()
            page.locator(".cm-distill-all-btn", has_text="Open all").first.click()
            time.sleep(0.4)
            assert marks.first.inner_text() == "−", "Test (e) FAILED: an explanation did not open"
            said = " ".join(passages.all_inner_texts()).lower()
            assert "definition of subset" in said, f"Test (e) FAILED: the explanations do not say why: {said}"
            page.locator(".cm-line:has(.cm-distill-all)").first.hover()
            page.locator(".cm-distill-all-btn", has_text="As written").first.click()
            time.sleep(0.4)
            assert passages.count() == 0, "Test (e) FAILED: the way back leaves explanations open"
            assert page.evaluate("() => window.__distill.getHybridSource()") == source, "Test (e) FAILED: the source has changed"
            print("[PASS] (e) Explanations are closed by default, open and close together, and leave the source alone")

            # ── Test (e2): An explanation takes the place of its sentence when the author asks for it ─
            before = page.evaluate("() => window.__distill.getHybridSource()")
            page.evaluate("(s) => window.__distill.loadSource(s)", WRITTEN_IN)
            page.wait_for_function("() => window.__distill.isCurrent()", timeout=60000)
            marks.first.wait_for(state="visible", timeout=10000)
            source = page.evaluate("() => window.__distill.getHybridSource()")
            # "Let x ∈ A." chooses something, so its explanation cannot take its place.
            marks.first.click()
            time.sleep(0.3)
            assert page.locator(".english-editor .cm-distill-write").count() == 0, "Test (e2) FAILED: a sentence that chooses something can be replaced"
            marks.last.click()
            passage = page.locator(".english-editor .cm-distill-passage:has(> .cm-distill-write)").first
            passage.hover()
            passage.locator(".cm-distill-write").click()
            time.sleep(0.4)
            promoted = page.evaluate("() => window.__distill.getHybridSource()")
            assert "So x ∈ C." in source and "So x ∈ C." not in promoted and "Since" in promoted, (
                f"Test (e2) FAILED: the explanation did not take the place of its sentence:\n{promoted}"
            )
            page.evaluate("(s) => window.__distill.loadSource(s)", before)
            page.wait_for_function("() => window.__distill.isCurrent()", timeout=60000)
            print("[PASS] (e2) An explanation is written into the proof as sentences of the author")

            # ── Test (f): Font isolation (Distill Mono in Lean editor, reading font in Document) ─
            lean_font = page.evaluate("""() => {
                const el = document.querySelector('.lean-pane .cm-content');
                return el ? getComputedStyle(el).fontFamily : '';
            }""")
            doc_font = page.evaluate("""() => {
                const el = document.querySelector('.doc-pane .cm-content');
                return el ? getComputedStyle(el).fontFamily : '';
            }""")
            assert "Distill Mono" in lean_font, f"Test (f) FAILED: Lean editor must use Distill Mono, got {lean_font!r}"
            assert "Source Serif 4" in doc_font, f"Test (f) FAILED: Document view must use Source Serif 4, got {doc_font!r}"
            print(f"[PASS] (f) Font isolation verified: Lean={lean_font!r}, Document={doc_font!r}")

            # ── Test (g): Independent Lean-view verification (English, case split, existential) ─
            page.locator("select.sample-select").select_option("english-intersection")
            wait_verified(page)
            wait_lean_view_verified(page)
            assert page.evaluate("() => window.__distill.isStructuredFromLean()") is True
            lv_diags_1 = page.evaluate("() => window.__distill.getLeanViewDiagnostics().filter(d => d.severity === 1)")
            assert len(lv_diags_1) == 0, f"Test (g) FAILED on english-intersection: {lv_diags_1}"
            assert page.evaluate("() => window.__distill.getToolbarStatus()") == "Verified"
            # A case split in two sentences.
            case_split_src = '''import Distill
open Distill Distill.English

distill theorem union monotonicity
  Let A, B, and C be sets.
  Suppose that A ⊆ B.
  Then A ∪ C ⊆ B ∪ C.
proof
  Let x ∈ A ∪ C.
  If x ∈ A, then x ∈ B by the definition of subset, so x ∈ B ∪ C by the definition of union.
  Otherwise, x ∈ C, so x ∈ B ∪ C by the definition of union.
'''
            page.evaluate("(src) => window.__distill.loadSource(src)", case_split_src)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && window.__distill.getLeanViewStatus() === 'verified'",
                timeout=35000,
            )

            # A sentence that is not read is an error, and nothing is verified.
            unread_src = case_split_src.replace("Otherwise, x ∈ C, so", "Quite evidently on the other hand")
            assert unread_src != case_split_src
            page.evaluate("(src) => window.__distill.loadSource(src)", unread_src)
            page.wait_for_function("() => window.__distill.getDiagnostics().some(d => d.severity === 1)", timeout=35000)
            diags_2 = page.evaluate("() => window.__distill.getDiagnostics().filter(d => d.severity === 1)")
            assert any("cannot be read" in d.get("message", "") for d in diags_2), (
                f"Test (g) FAILED: expected an error that says so for a sentence that is not read, got: {diags_2}"
            )
            assert page.evaluate("() => window.__distill.getToolbarStatus()") != "Verified", (
                "Test (g) FAILED: toolbar must not claim Verified with a sentence that is not read"
            )
            assert page.evaluate("() => window.__distill.getLeanViewStatus()") != "verified", (
                "Test (g) FAILED: Lean view must not claim verified with a sentence that is not read"
            )

            # Choosing an object that exists, with its Lean checked by itself.
            exists_src = '''import Distill
open Distill Distill.English

theorem recorded_ex_proj {α : Type} {P Q : α → Prop} (h : ∃ x, P x ∧ Q x) : ∃ x, Q x := by
  Choose x such that P x ∧ Q x.
  Because P x ∧ Q x, we have that Q x.
  Therefore, there exists x such that Q x.
'''
            page.evaluate("(src) => window.__distill.loadSource(src)", exists_src)
            page.wait_for_function(
                "() => window.__distill.getToolbarStatus() === 'Verified' && window.__distill.getLeanViewStatus() === 'verified'",
                timeout=35000,
            )
            print("[PASS] (g) The Lean view verifies by itself, and a sentence that is not read is reported")

            browser.close()
        print("\nALL HYBRID BROWSER TESTS PASSED!")


if __name__ == "__main__":
    run_tests()
