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
  (e) Per-step expandable details are folded by default, expand via disclosure
      button, and editing a detail line replaces the parent step in the hybrid
      with its expanded English steps.
  (f) Frontend polish: --font-reading in Document view, no line numbers in
      Distill view, fullscreen Document default with Proof context hidden and
      hairline toggle.
"""

import os
import subprocess
import time
from pathlib import Path
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parent.parent
NODE_BIN = str(Path.home() / ".local/node22/bin")
ELAN_BIN = str(Path.home() / ".elan/bin")
ENV = {
    **os.environ,
    "PATH": f"{NODE_BIN}:{ELAN_BIN}:{os.environ.get('PATH', '')}",
    "LEAN_RELAY_PORT": "8081",
    "DISTILL_E2E": "1",
    "LEAN_ABORT_ON_PANIC": "1",
}


def wait_port(url: str, timeout: float = 20.0):
    import urllib.request

    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            with urllib.request.urlopen(url, timeout=1):
                return
        except Exception:
            time.sleep(0.25)
    raise RuntimeError(f"Timed out waiting for {url}")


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
    """Click 0-based line_index in a CodeMirror editor, select only that line's text (not its newline), and replace it."""
    line_el = cm_locator.locator(".cm-line").nth(line_index)
    line_el.click()
    page.keyboard.press("Home")
    page.keyboard.press("Home")
    page.keyboard.press("Shift+End")
    page.keyboard.press("Shift+End")
    page.keyboard.press("Shift+End")
    page.keyboard.insert_text(new_line_text)


def run_tests():
    relay = subprocess.Popen(
        ["node", "--experimental-strip-types", "relay/server.ts"],
        cwd=ROOT,
        env=ENV,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    preview = subprocess.Popen(
        ["node", "./node_modules/vite/bin/vite.js", "preview", "--host", "127.0.0.1", "--port", "4194", "--strictPort"],
        cwd=ROOT,
        env=ENV,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    try:
        time.sleep(2.5)
        wait_port("http://127.0.0.1:4194/e2e-lean", timeout=25)
        with sync_playwright() as p:
            browser = p.chromium.launch()
            page = browser.new_page(viewport={"width": 1440, "height": 900})
            page.goto("http://127.0.0.1:4194/e2e-lean", wait_until="networkidle")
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
            assert any(s["origin"] == "lean" and "by exact hCB x hx" in s["authored"] for s in steps_info), f"Missing Lean step: {steps_info}"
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

            # ── Test (e): Expandable details folded by default + detail-line edit ─
            fold_btns = page.locator(".cm-distill-fold-btn")
            assert fold_btns.count() >= 1, "Test (e) FAILED: expected at least one expandable step disclosure button"
            first_btn_text = fold_btns.first.inner_text()
            assert "▸" in first_btn_text, f"Test (e) FAILED: details should be folded by default, got {first_btn_text!r}"
            fold_btns.first.click()
            time.sleep(0.4)
            eng_expanded = page.evaluate("() => window.__distill.getEnglishText()")
            assert "▾" in fold_btns.first.inner_text(), "Test (e) FAILED: step did not expand on click"
            exp_lines = eng_expanded.split("\n")
            detail_idx = next(
                (i for i, ln in enumerate(exp_lines) if ln.startswith("    ") and "definition of subset" in ln.lower()),
                None,
            )
            assert detail_idx is not None, f"Test (e) FAILED: expected indented detail line after expand:\n{eng_expanded}"
            edited_detail = exp_lines[detail_idx].replace("it suffices to show", "we need to show")
            edit_single_line(page, eng_cm, detail_idx, edited_detail)
            time.sleep(0.6)
            hybrid_promoted = page.evaluate("() => window.__distill.getHybridSource()")
            assert "we need to show" in hybrid_promoted, (
                f"Test (e) FAILED: editing a detail line did not replace parent step in hybrid:\n{hybrid_promoted}"
            )
            print("[PASS] (e) Per-step details folded by default, expand via disclosure, and editing a detail promotes to hybrid English steps")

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
            # Capture fresh split view screenshot
            page.screenshot(path="/working_dir/c_46017ca8445f7fca/artifacts/file_generation/ttl=63d/output/distill-split-view.png")

            # Capture fresh document view screenshot
            page.get_by_role("button", name="Document", exact=True).click()
            time.sleep(0.4)
            page.screenshot(path="/working_dir/c_46017ca8445f7fca/artifacts/file_generation/ttl=63d/output/distill-document-view.png")
            page.get_by_role("button", name="Split", exact=True).click()
            time.sleep(0.4)

            # Removed construct boundary 1: If ... Otherwise ... (case split)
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
            page.wait_for_function("() => window.__distill.getDiagnostics().some(d => d.severity === 1)", timeout=35000)
            diags_2 = page.evaluate("() => window.__distill.getDiagnostics().filter(d => d.severity === 1)")
            assert any("parse error near" in d.get("message", "").lower() for d in diags_2), (
                f"Test (g) FAILED: expected honest parse error for removed If/Otherwise construct, got: {diags_2}"
            )
            assert page.evaluate("() => window.__distill.getToolbarStatus()") != "Verified", (
                "Test (g) FAILED: toolbar must not claim Verified on removed If/Otherwise construct"
            )
            assert page.evaluate("() => window.__distill.getLeanViewStatus()") != "verified", (
                "Test (g) FAILED: Lean view must not claim verified on removed If/Otherwise construct"
            )

            # Removed construct boundary 2: Choose x such that ... (existential)
            exists_src = '''import Distill
open Distill Distill.English

theorem recorded_ex_proj {α : Type} {P Q : α → Prop} (h : ∃ x, P x ∧ Q x) : ∃ x, Q x := by
  Choose x such that P x ∧ Q x.
  Because P x ∧ Q x, we have that Q x.
  Therefore, there exists x such that Q x.
'''
            page.evaluate("(src) => window.__distill.loadSource(src)", exists_src)
            page.wait_for_function("() => window.__distill.getDiagnostics().some(d => d.severity === 1)", timeout=35000)
            diags_3 = page.evaluate("() => window.__distill.getDiagnostics().filter(d => d.severity === 1)")
            assert any("parse error near" in d.get("message", "").lower() for d in diags_3), (
                f"Test (g) FAILED: expected honest parse error for removed Choose construct, got: {diags_3}"
            )
            assert page.evaluate("() => window.__distill.getToolbarStatus()") != "Verified", (
                "Test (g) FAILED: toolbar must not claim Verified on removed Choose construct"
            )
            assert page.evaluate("() => window.__distill.getLeanViewStatus()") != "verified", (
                "Test (g) FAILED: Lean view must not claim verified on removed Choose construct"
            )
            print("[PASS] (g) Independent Lean-view verification passed for intersection; honest parse-error boundary verified for removed If/Otherwise and Choose")

            browser.close()
        print("\nALL HYBRID BROWSER TESTS PASSED!")
    finally:
        relay.terminate()
        preview.terminate()
        try:
            relay.wait(timeout=5)
        except Exception:
            relay.kill()
        try:
            preview.wait(timeout=5)
        except Exception:
            preview.kill()

        relay_out = relay.stdout.read().decode("utf-8", "replace") if relay.stdout else ""
        if "PANIC" in relay_out:
            raise AssertionError(f"PANIC detected in Lean relay output:\n{relay_out}")

if __name__ == "__main__":
    run_tests()
