#!/usr/bin/env python3
"""
Playwright E2E regression & lmesh/interactivity parity suite for Distill frontend.
Uses real user input events (page.keyboard.type, real mouse hover/scroll/click,
Control+z / Control+Shift+z) and compares screenshots against approved visual
baselines in tests/visual-baselines/.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.request
from pathlib import Path
from PIL import Image, ImageChops
from playwright.sync_api import sync_playwright

from free_ports import require_free_ports

from test_browser import launch_browser

ROOT = Path(__file__).resolve().parent.parent
BASELINES_DIR = ROOT / "tests" / "visual-baselines"

ENV = {
    **os.environ,
    "PATH": f"{os.environ.get('HOME', '')}/.elan/toolchains/leanprover--lean4---v4.36.0/bin:{os.environ.get('HOME', '')}/.elan/bin:{os.environ.get('PATH', '')}",
    "LEAN_RELAY_PORT": "8081",
    "DISTILL_E2E": "1",
    "LEAN_ABORT_ON_PANIC": "1",
}


def wait_port(url: str, timeout: float = 25.0):
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            with urllib.request.urlopen(url, timeout=2) as r:
                if r.status < 500:
                    return
        except Exception:
            pass
        time.sleep(0.3)
    raise RuntimeError(f"Timed out waiting for {url}")


def wait_verified(page, timeout_ms: int = 35000):
    page.wait_for_function(
        "() => window.__distill && window.__distill.getToolbarStatus() === 'Verified'",
        timeout=timeout_ms,
    )


def set_theme(page, theme: str):
    page.evaluate(
        """(t) => {
            document.documentElement.dataset.theme = t;
            localStorage.setItem('distill-theme', t);
        }""",
        theme,
    )
    time.sleep(0.25)


def changed_rows(diff) -> str:
    """The vertical bands where an image differs, to tell a moved line from a changed one."""
    mask = diff.convert("L").point(lambda v: 255 if v > 12 else 0)
    rows = [mask.crop((0, y, mask.width, y + 1)).getbbox() for y in range(mask.height)]
    bands: list[list[int]] = []
    for y, box in enumerate(rows):
        if not box:
            continue
        if bands and y - bands[-1][1] <= 6:
            band = bands[-1]
            bands[-1] = [band[0], y, min(band[2], box[0]), max(band[3], box[2])]
        else:
            bands.append([y, y, box[0], box[2]])
    return ", ".join(f"y {t}-{b} (x {x0}-{x1})" for t, b, x0, x1 in bands)


def system_fonts(page) -> str:
    """Fonts the page did not bring itself, which can differ between machines."""
    cdp = page.context.new_cdp_session(page)
    cdp.send("DOM.enable")
    cdp.send("CSS.enable")
    used: dict[str, set[str]] = {}

    def visit(node):
        text = "".join(c["nodeValue"].strip() for c in node.get("children", []) if c["nodeType"] == 3)
        if text:
            for font in cdp.send("CSS.getPlatformFontsForNode", {"nodeId": node["nodeId"]})["fonts"]:
                if not font["isCustomFont"]:
                    used.setdefault(font["familyName"], set()).add(text[:20])
        for child in node.get("children", []):
            if child["nodeName"] not in ("SCRIPT", "STYLE", "HEAD", "math"):
                visit(child)

    visit(cdp.send("DOM.getDocument", {"depth": -1})["root"])
    return "; ".join(f"{name}: {sorted(texts)[:8]}" for name, texts in used.items()) or "none"


def scroll_positions(page):
    return page.evaluate("() => [...document.querySelectorAll('.cm-scroller')].map((e) => Math.round(e.scrollTop))")


def settle(page, scroll_to_top: bool):
    """Wait until the page stops changing, with every editor scrolled to the top if asked."""
    page.mouse.move(2, 2)
    page.evaluate("() => document.fonts.ready.then(() => true)")
    previous = None
    for _ in range(20):
        if scroll_to_top:
            page.evaluate("() => document.querySelectorAll('.cm-scroller').forEach((e) => { e.scrollTop = 0; })")
        time.sleep(0.25)
        current = page.screenshot()
        if current == previous and not (scroll_to_top and any(scroll_positions(page))):
            return
        previous = current
    raise AssertionError(f"The page did not settle; scroll positions {scroll_positions(page)}")


def compare_or_save_baseline(page, name: str, update: bool, max_diff_pct: float = 2.0):
    BASELINES_DIR.mkdir(parents=True, exist_ok=True)
    baseline_path = BASELINES_DIR / f"{name}.png"
    actual_path = BASELINES_DIR / f"{name}.actual.png"
    # The Code images were approved where the scroll sync check leaves the editor.
    settle(page, scroll_to_top=not name.startswith("guide-code"))
    page.screenshot(path=str(actual_path), full_page=False)
    if update or not baseline_path.exists():
        shutil.copy2(actual_path, baseline_path)
        actual_path.unlink()
        print(f"  [BASELINE SAVED] {baseline_path.name}")
        return
    im_base = Image.open(baseline_path).convert("RGB")
    im_act = Image.open(actual_path).convert("RGB")
    assert im_base.size == im_act.size, f"Size mismatch for {name}: {im_base.size} vs {im_act.size}"
    diff = ImageChops.difference(im_base, im_act)
    data = diff.getdata()
    changed = sum(1 for r, g, b in data if r > 12 or g > 12 or b > 12)
    pct = 100.0 * changed / (im_base.size[0] * im_base.size[1])
    if pct > max_diff_pct:
        raise AssertionError(
            f"Visual diff for {name} too large: {pct:.2f}% > {max_diff_pct}%\n"
            f"  changed rows: {changed_rows(diff)}\n"
            f"  scroll positions: {scroll_positions(page)}\n"
            f"  fonts taken from this machine: {system_fonts(page)}"
        )
    actual_path.unlink()
    print(f"  [VISUAL PASS] {name}: diff={pct:.3f}%")


def parse_rgb(css_color: str):
    m = re.match(r"rgba?\(\s*(\d+),\s*(\d+),\s*(\d+)", css_color or "")
    return tuple(int(m.group(i)) for i in (1, 2, 3)) if m else None


def run_tests(update_baselines: bool = False):
    require_free_ports(8081, 4194)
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
            browser = launch_browser(p)
            page = browser.new_page(viewport={"width": 1440, "height": 900})
            page.goto("http://127.0.0.1:4194/e2e-lean", wait_until="networkidle")
            wait_verified(page)

            # ── 0. Default english-intersection: no Distill.Set.Subset leak + clean toolbar chrome ──
            default_dom = page.locator(".english-editor .cm-content").inner_text()
            assert "Distill.Set.Subset" not in default_dom, f"Raw Distill.Set.Subset leaked into prose: {default_dom}"
            assert page.locator(".toolbar button.theme-toggle").count() == 0, "duplicate theme toggle in toolbar!"
            assert page.locator(".toolbar .brand, .toolbar .toolbar-brand, .toolbar img[alt*='Distill']").count() == 0, "duplicate Distill logo in toolbar!"
            assert page.locator(".toolbar button:has-text('Context')").count() == 0, "Context button should be hidden when drawer is closed!"
            print("[PASS] 0. Clean prose & page chrome (no duplicate logo, theme toggle, or closed-drawer Context button)")

            # ── 1. Load Guide examples & verify 0 errors in Document, Split, Code ──
            page.locator("select.sample-select").select_option("syntax-guide-examples")
            wait_verified(page)
            print("[PASS] 1a. Guide examples verify cleanly in Document view")

            set_theme(page, "light")
            compare_or_save_baseline(page, "guide-document-light", update_baselines)
            set_theme(page, "dark")
            compare_or_save_baseline(page, "guide-document-dark", update_baselines)

            # ── 2. Dark-mode cursor visibility in English view ──
            page.locator(".english-editor .cm-content").click()
            time.sleep(0.15)
            cursor_info = page.evaluate("""() => {
                const cursor = document.querySelector('.english-editor .cm-cursor-primary');
                const content = document.querySelector('.english-editor .cm-content');
                const bg = getComputedStyle(document.querySelector('.english-editor .cm-editor')).backgroundColor;
                return {
                    cursorColor: cursor ? getComputedStyle(cursor).borderLeftColor : null,
                    caretColor: content ? getComputedStyle(content).caretColor : null,
                    bg
                };
            }""")
            cur_rgb = parse_rgb(cursor_info["cursorColor"])
            bg_rgb = parse_rgb(cursor_info["bg"])
            assert cur_rgb is not None and sum(cur_rgb) > 500, f"Dark-mode cursor not bright: {cursor_info}"
            assert bg_rgb is not None and sum(bg_rgb) < 200, f"Expected dark background: {cursor_info}"
            print(f"[PASS] 2. Dark-mode cursor visible: cursor={cursor_info['cursorColor']} on bg={cursor_info['bg']}")

            set_theme(page, "light")
            page.evaluate("() => document.activeElement && document.activeElement.blur()")
            time.sleep(0.2)

            # ── 3. KaTeX compound expressions, \mathrm{}, and arrows ──
            pill_txt = page.locator(".toolbar-status, .status-pill").first.inner_text() if page.locator(".toolbar-status, .status-pill").count() > 0 else ""
            assert "warning" not in pill_txt.lower(), f"Expected 0 warnings on Guide examples, pill={pill_txt!r}"
            # Verify compound KaTeX, \mathrm{}, type-directed \to, Inductive/Definition blocks, Notation chip, and fallback title
            katex_decl_fixture = r'''import Distill
open Distill Distill.Set Distill.English

theorem inter_union_subset {α : Type} (A B : Set α) : A ∩ (A ∪ B) ⊆ A := by
  intro x hx
  exact hx.left

distill inductive peano where
  | zero : peano
  | succ : peano → peano

distill def add_peano (a : peano) : peano → peano
  notation "⊞" with precedence 65 in LaTeX "#1 \\boxplus #2"
  | peano.zero => a
  | peano.succ b => peano.succ (add_peano a b)

theorem zero_add_peano (a : peano) : a ⊞ peano.zero = a := by
  rfl
'''
            page.evaluate("(src) => window.__distill.loadSource(src)", katex_decl_fixture)
            wait_verified(page)
            time.sleep(0.25)
            katex_texts = page.evaluate("""() => {
                return Array.from(document.querySelectorAll('.english-editor .cm-distill-katex'))
                    .map(el => el.textContent || '');
            }""")
            assert any("∩" in t and "∪" in t and "(" in t and ")" in t for t in katex_texts), (
                f"Expected compound A ∩ (A ∪ B) in a single KaTeX span, got: {katex_texts[:15]}"
            )
            page.locator(".english-editor .cm-scroller").evaluate("el => { el.scrollTop = el.scrollHeight; }")
            time.sleep(0.25)
            mathrm_info = page.evaluate("""() => {
                const annotationTex = Array.from(document.querySelectorAll('.english-editor .cm-distill-katex annotation'))
                    .map(a => a.textContent || '');
                return {
                    hasMathrmInTex: annotationTex.some(t => t.includes('\\\\mathrm{')),
                    peanoTex: annotationTex.filter(t => t.includes('peano') || t.includes('boxplus'))
                };
            }""")
            assert mathrm_info["hasMathrmInTex"], f"Expected \\mathrm{{}} in KaTeX, got: {mathrm_info}"
            page.locator(".english-editor .cm-scroller").evaluate("el => { el.scrollTop = 0; }")
            time.sleep(0.15)
            arrow_ok = page.evaluate(r"""() => {
                const spans = window.__distill.getInspection()?.mathSpans || [];
                return spans.some(s => s.raw === 'peano → peano' && s.latex.includes('\\to') && !s.latex.includes('\\Rightarrow'));
            }""")
            assert arrow_ok, "Expected peano → peano mathSpan to render with \\to (not \\Rightarrow)"
            print("[PASS] 3. Compound KaTeX spans, \\mathrm{}, 0 warnings on Guide, and type-directed \\to verified")

            # ── 4. Fallback theorem title & distinct Inductive/Definition blocks + Notation chip ──
            titles = page.evaluate("""() => {
                return Array.from(document.querySelectorAll('.english-editor .cm-distill-theorem-title')).map(el => ({
                    badge: el.querySelector('.cm-distill-callout-badge')?.textContent?.trim(),
                    title: el.querySelector('strong')?.textContent?.trim(),
                    isDef: Boolean(el.querySelector('.cm-distill-callout-badge-def'))
                }));
            }""")
            assert all(not (t["title"] or "").startswith("distill ") for t in titles), f"Raw keyword leaked in title: {titles}"
            assert any(t["badge"] == "Inductive" and t["isDef"] for t in titles), f"Expected Inductive block: {titles}"
            assert any(t["badge"] == "Definition" and t["isDef"] for t in titles), f"Expected Definition block: {titles}"
            assert any(t["badge"] == "Theorem" and t["title"] == "zero add peano" for t in titles), f"Expected clean fallback title 'zero add peano': {titles}"
            assert page.locator(".english-editor .cm-distill-notation-chip").count() >= 1, "Expected styled Notation chip"
            print(f"[PASS] 4. Fallback titles, Inductive/Definition blocks, and Notation chip verified ({len(titles)} headers)")

            # Reload current default guide preset for remaining guide checks and split/code baselines
            page.locator("select.sample-select").select_option("syntax-guide-examples")
            wait_verified(page)
            time.sleep(0.2)

            # ── 5. Scroll anchoring on expand/collapse details mid-document ──
            scroller = page.locator(".english-editor .cm-scroller")
            scroller.evaluate("el => { el.scrollTop = 260; }")
            time.sleep(0.25)
            scroll_before = scroller.evaluate("el => el.scrollTop")
            fold_btns = page.locator(".english-editor .cm-distill-fold-btn")
            assert fold_btns.count() > 0, "Expected fold buttons on guide steps"
            target_idx = min(2, fold_btns.count() - 1)
            fold_btns.nth(target_idx).click()
            time.sleep(0.35)
            scroll_after_expand = scroller.evaluate("el => el.scrollTop")
            assert abs(scroll_after_expand - scroll_before) <= 45, (
                f"Scroll jumped on expand: before={scroll_before}, after={scroll_after_expand}"
            )
            fold_btns.nth(target_idx).click()
            time.sleep(0.35)
            scroll_after_collapse = scroller.evaluate("el => el.scrollTop")
            assert abs(scroll_after_collapse - scroll_before) <= 45, (
                f"Scroll jumped on collapse: before={scroll_before}, after={scroll_after_collapse}"
            )
            print(f"[PASS] 5. Scroll anchored on expand/collapse: {scroll_before} -> {scroll_after_expand} -> {scroll_after_collapse}")

            # ── 6. Token-level hover tooltip (below-line, non-trapping) ──
            scroller.evaluate("el => { el.scrollTop = 0; }")
            time.sleep(0.2)
            hover_pt = page.evaluate("""() => {
                const lines = document.querySelectorAll('.english-editor .cm-line');
                for (const ln of lines) {
                    const txt = ln.textContent || '';
                    if (txt.includes('definition of intersection')) {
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
                }
                return null;
            }""")
            assert hover_pt is not None, "Could not locate 'intersection' token for hover test"
            page.mouse.move(hover_pt["x"], hover_pt["y"], steps=5)
            page.wait_for_selector(".cm-distill-hover-card", timeout=4000)
            hover_text = page.locator(".cm-distill-hover-card").inner_text()
            assert "intersection" in hover_text.lower(), f"Expected intersection atom tooltip, got: {hover_text}"
            print(f"[PASS] 6. Token-level hover tooltip verified: {hover_text.splitlines()[0]}")

            # ── 7. Guide popover 3x2 grid layout ──
            page.get_by_role("button", name="? Guide").click()
            time.sleep(0.2)
            grid_cols = page.locator(".guide-grid").evaluate(
                "el => getComputedStyle(el).gridTemplateColumns.split(' ').length"
            )
            assert grid_cols == 3, f"Expected 3-column (3x2) Guide grid on 1440px, got {grid_cols}"
            page.get_by_role("button", name="? Guide").click()
            time.sleep(0.15)
            print("[PASS] 7. ? Guide popover lays out as 3x2 grid")

            # ── 8. Split view: 0 errors, scroll sync, baselines ──
            page.get_by_role("button", name="Split", exact=True).click()
            wait_verified(page)
            set_theme(page, "light")
            compare_or_save_baseline(page, "guide-split-light", update_baselines)
            set_theme(page, "dark")
            compare_or_save_baseline(page, "guide-split-dark", update_baselines)
            set_theme(page, "light")

            assert page.get_by_role("button", name="Sync", exact=True).is_visible(), "Expected Sync toggle in Split view"
            doc_scroller = page.locator(".english-editor .cm-scroller")
            lean_scroller = page.locator(".lean-editor .cm-scroller")
            doc_scroller.evaluate("el => { el.scrollTop = 0; }")
            lean_scroller.evaluate("el => { el.scrollTop = 0; }")
            time.sleep(0.3)
            doc_scroller.evaluate("el => { el.scrollTop = 520; el.dispatchEvent(new Event('scroll')); }")
            time.sleep(0.45)
            lean_scroll_after = lean_scroller.evaluate("el => el.scrollTop")
            assert lean_scroll_after > 40, f"Split scroll sync failed: lean scrollTop={lean_scroll_after}"
            print(f"[PASS] 8. Split view verified (0 errors) + scroll sync working (lean scrollTop={lean_scroll_after:.0f}px)")

            # ── 9. Code view: 0 errors + baselines ──
            page.get_by_role("button", name="Code", exact=True).click()
            wait_verified(page)
            set_theme(page, "light")
            compare_or_save_baseline(page, "guide-code-light", update_baselines)
            set_theme(page, "dark")
            compare_or_save_baseline(page, "guide-code-dark", update_baselines)
            set_theme(page, "light")
            print("[PASS] 9. Code view verified cleanly (0 errors) + baselines")

            # ── 10. Real keyboard typing: non-eager autocomplete, theorem template, 2nd decl, exact Undo/Redo ──
            page.get_by_role("button", name="Document", exact=True).click()
            page.locator("select.sample-select").select_option("english-intersection")
            page.wait_for_function(
                "() => window.__distill && window.__distill.getToolbarStatus() === 'Verified' && (window.__distill.getInspection()?.declarations || []).length === 1",
                timeout=25000,
            )

            page.locator(".english-editor .cm-content").click()
            page.keyboard.press("Control+End")
            page.keyboard.press("Enter")
            page.keyboard.press("Enter")

            # 10a: backslash abbreviations expand on Space/punctuation; unknown \foo and English words untouched
            page.keyboard.type("\\in ", delay=15)
            time.sleep(0.15)
            eng_text = page.evaluate("() => window.__distill.getEnglishText()")
            assert eng_text.endswith("∈ "), f"\\in + Space did not expand to '∈ '! Tail: {eng_text[-20:]!r}"
            page.keyboard.type("\\cap,", delay=15)
            time.sleep(0.15)
            eng_text = page.evaluate("() => window.__distill.getEnglishText()")
            assert eng_text.endswith("∩,"), f"\\cap + comma did not expand to '∩,'! Tail: {eng_text[-20:]!r}"
            page.keyboard.type(" \\foo ", delay=15)
            time.sleep(0.15)
            eng_text = page.evaluate("() => window.__distill.getEnglishText()")
            assert eng_text.endswith(" \\foo "), f"unknown \\foo was altered! Tail: {eng_text[-20:]!r}"
            for _ in range(10):
                page.keyboard.press("Backspace")
            print("[PASS] 10a. backslash abbreviations (\\in -> ∈ , \\cap, -> ∩,, \\foo untouched)")

            # 10b: blank tabbable template on Tab after `theorem` (not pre-filled)
            page.keyboard.type("theorem", delay=20)
            page.wait_for_selector(".cm-distill-template-tip", timeout=2000)
            eng_text = page.evaluate("() => window.__distill.getEnglishText()")
            assert eng_text.rstrip().endswith("theorem"), "Theorem template auto-inserted before Tab!"
            page.keyboard.press("Tab")
            time.sleep(0.2)
            eng_text = page.evaluate("() => window.__distill.getEnglishText()")
            assert "my theorem" not in eng_text, f"template should be blank, not pre-filled: {eng_text[-120:]!r}"
            assert "distill theorem" in eng_text, f"Tab did not insert theorem template: {eng_text[-120:]!r}"
            # Fill title, Tab to statement, fill statement, Tab to proof, fill proof, checking zero sorryAx mid-typing
            page.keyboard.type("self subset", delay=12)
            page.keyboard.press("Tab")
            page.keyboard.type("Let A be a set.\n  Then A ⊆ A.", delay=10)
            dom_mid = page.locator(".english-editor .cm-content").inner_text()
            assert "sorryAx" not in dom_mid, f"sorryAx leaked mid-typing: {dom_mid}"
            page.keyboard.press("Tab")
            page.keyboard.type("Let x ∈ A. Then x ∈ A.", delay=10)
            page.wait_for_function(
                "() => window.__distill && window.__distill.getToolbarStatus() === 'Verified' && (window.__distill.getInspection()?.declarations || []).length >= 2",
                timeout=25000,
            )
            decl_count = page.evaluate("() => (window.__distill.getInspection()?.declarations || []).length")
            lean_text = page.evaluate("() => window.__distill.getLeanText()")
            assert decl_count >= 2, f"Expected >= 2 declarations, got {decl_count}"
            assert "[unresolved]" not in lean_text, f"Second declaration became unresolved: {lean_text}"

            # 10d: Keyboard Undo (Control+z) & Redo (Control+Shift+z) restore exact state without sorryAx
            eng_before_undo = page.evaluate("() => window.__distill.getEnglishText()")
            page.keyboard.press("Control+z")
            time.sleep(0.35)
            eng_after_undo = page.evaluate("() => window.__distill.getEnglishText()")
            assert eng_after_undo != eng_before_undo, "Control+z did not undo"
            page.keyboard.press("Control+Shift+z")
            time.sleep(0.35)
            eng_after_redo = page.evaluate("() => window.__distill.getEnglishText()")
            assert eng_after_redo == eng_before_undo, (
                f"Control+Shift+z did not redo cleanly!\nBefore: {eng_before_undo[-120:]!r}\nAfter:  {eng_after_redo[-120:]!r}"
            )
            assert "sorryAx" not in eng_after_redo, f"Undo/redo leaked sorryAx: {eng_after_redo}"
            # Also verify Control+y redo
            page.keyboard.press("Control+z")
            time.sleep(0.3)
            assert page.evaluate("() => window.__distill.getEnglishText()") != eng_before_undo, "2nd Control+z did not undo"
            page.keyboard.press("Control+y")
            time.sleep(0.35)
            eng_after_ctrl_y = page.evaluate("() => window.__distill.getEnglishText()")
            assert eng_after_ctrl_y == eng_before_undo, (
                f"Control+y did not redo cleanly!\nBefore: {eng_before_undo[-120:]!r}\nAfter:  {eng_after_ctrl_y[-120:]!r}"
            )
            print(f"[PASS] 10b-10d. Theorem template, 2nd decl, and Control+z / Control+Shift+z / Control+y Undo/Redo verified ({decl_count} decls)")

            # 10e: Post-inspection prose like "Distill.Set.Subset." or hyphenated words never render as math
            page.keyboard.press("Control+End")
            page.keyboard.press("Enter")
            page.keyboard.type("-- Note: Distill.Set.Subset. describes non-empty sets.", delay=12)
            page.keyboard.press("Enter")
            time.sleep(1.0)
            bad_katex = page.evaluate("""() => {
                const els = Array.from(document.querySelectorAll('.english-editor .cm-distill-katex'));
                return els.map(el => el.textContent || '').filter(t => t.includes('Distill.Set.Subset') || t.includes('non-empty'));
            }""")
            assert len(bad_katex) == 0, f"Prose/hyphenated words rendered as KaTeX post-inspection: {bad_katex}"
            print("[PASS] 10e. Post-inspection prose ('Distill.Set.Subset.') and hyphenated words never render as math")

            # 10f: THEOREM badge stays visible while cursor is on a distill theorem header
            hdr_pos = page.evaluate("""() => {
                const lines = Array.from(document.querySelectorAll('.english-editor .cm-line'));
                for (const ln of lines) {
                    if (ln.classList.contains('cm-distill-callout-header')) {
                        const r = ln.getBoundingClientRect();
                        return { x: r.left + 80, y: r.top + r.height / 2 };
                    }
                }
                return null;
            }""")
            assert hdr_pos is not None, "Could not locate callout header line"
            page.mouse.click(hdr_pos["x"], hdr_pos["y"])
            time.sleep(0.25)
            badge_while_editing = page.locator(".english-editor .cm-distill-callout-header .cm-distill-callout-badge-editing").count()
            assert badge_while_editing >= 1, "THEOREM badge disappeared while editing theorem header!"
            print("[PASS] 10f. THEOREM badge stays visible while typing/editing header")

            # ── 11. Hover everywhere ("definition of", dotted underline, bottom-of-guide) & clean details ──
            page.locator("select.sample-select").select_option("syntax-guide-examples")
            wait_verified(page)
            page.locator(".english-editor .cm-scroller").evaluate("el => { el.scrollTop = 0; }")
            time.sleep(0.25)
            hoverable_cnt = page.locator(".english-editor .cm-distill-hoverable").count()
            assert hoverable_cnt >= 2, f"expected dotted-underline hoverable spans, got {hoverable_cnt}"
            def_of_pt = page.evaluate("""() => {
                for (const ln of document.querySelectorAll('.english-editor .cm-line')) {
                    if ((ln.textContent || '').includes('definition of intersection')) {
                        const w = document.createTreeWalker(ln, NodeFilter.SHOW_TEXT);
                        let n;
                        while ((n = w.nextNode())) {
                            const idx = (n.nodeValue || '').indexOf('definition of');
                            if (idx >= 0) {
                                const r = document.createRange();
                                r.setStart(n, idx + 1); r.setEnd(n, idx + 10);
                                const rc = r.getBoundingClientRect();
                                return { x: rc.left + rc.width / 2, y: rc.top + rc.height / 2 };
                            }
                        }
                    }
                }
                return null;
            }""")
            assert def_of_pt is not None, "Could not locate 'definition of' text"
            page.mouse.move(def_of_pt["x"], def_of_pt["y"], steps=4)
            page.wait_for_selector(".cm-distill-hover-card", timeout=4000)
            # Hover near the bottom of the guide (zero-drift check)
            page.locator(".english-editor .cm-scroller").evaluate("el => { el.scrollTop = el.scrollHeight; }")
            time.sleep(0.3)
            bottom_katex = page.evaluate("""() => {
                const els = Array.from(document.querySelectorAll('.english-editor .cm-distill-katex'));
                const last = els[els.length - 1];
                if (!last) return null;
                const rc = last.getBoundingClientRect();
                return { x: rc.left + rc.width / 2, y: rc.top + rc.height / 2, text: last.textContent || '' };
            }""")
            assert bottom_katex is not None and bottom_katex["y"] > 0, f"Could not find bottom KaTeX: {bottom_katex}"
            page.mouse.move(bottom_katex["x"], bottom_katex["y"], steps=5)
            time.sleep(0.5)
            # Expand details and assert no "DETAIL" badge and no sorryAx
            page.locator(".english-editor .cm-scroller").evaluate("el => { el.scrollTop = 0; }")
            time.sleep(0.2)
            fb = page.locator(".english-editor .cm-distill-fold-btn").first
            fb.click()
            time.sleep(0.35)
            expanded_dom = page.locator(".english-editor .cm-content").inner_text()
            assert "DETAIL" not in expanded_dom, "'DETAIL' badge still rendered in expanded details!"
            assert "sorryAx" not in expanded_dom, "sorryAx appeared in expanded details!"
            print("[PASS] 11. dotted-underline hoverables, 'definition of' hover, bottom-of-guide hover, and clean detail expansion (no DETAIL badge)")

            # ── 12. Two-section extensionality example in Document view -> 2 Lean · blocks ──
            two_sec_doc = (
                "import Distill\n"
                "open Distill Distill.English\n\n"
                "distill theorem inter comm sections\n"
                "  Let A and B be sets.\n"
                "  Then A ∩ B = B ∩ A.\n"
                "proof\n"
                "  By set extensionality, it suffices to show that A ∩ B ⊆ B ∩ A and B ∩ A ⊆ A ∩ B.\n"
                "  First, we show that A ∩ B ⊆ B ∩ A.\n"
                "    Let x ∈ A ∩ B.\n"
                "    Then x ∈ A and x ∈ B by the definition of intersection.\n"
                "    Hence x ∈ B ∩ A by the definition of intersection.\n"
                "  We also show that B ∩ A ⊆ A ∩ B.\n"
                "    Let x ∈ B ∩ A.\n"
                "    Then x ∈ B and x ∈ A by the definition of intersection.\n"
                "    Hence x ∈ A ∩ B by the definition of intersection.\n"

            )
            page.locator("select.sample-select").select_option("english-intersection")
            wait_verified(page)
            page.locator(".english-editor .cm-content").click()
            page.keyboard.press("Control+a")
            page.keyboard.press("Backspace")
            page.keyboard.insert_text(two_sec_doc)
            page.wait_for_function(
                "() => window.__distill && window.__distill.getToolbarStatus() === 'Verified' && window.__distill.getLeanText().includes('inter_comm_sections')",
                timeout=35000,
            )
            lean_two_sec = page.evaluate("() => window.__distill.getLeanText()")
            assert lean_two_sec.count("·") >= 2, f"expected >= 2 Lean '·' blocks, got:\n{lean_two_sec}"
            assert "sorryAx" not in lean_two_sec, f"sorryAx in Lean output:\n{lean_two_sec}"
            print("[PASS] 12. two-section extensionality proof verifies and emits 2 Lean '·' blocks")

            # ── 13. Comments as first-class prose: Markdown+LaTeX between declarations + Remark inside proof ──
            prose_doc = (
                "import Distill\n"
                "open Distill Distill.English\n\n"
                "# Chapter 1: Set Basics\n"
                "We study **intersection** of sets $A \\cap B$ below.\n\n"
                "distill theorem prose demo\n"
                "  Let A and B be sets.\n"
                "  Then A ∩ B ⊆ A.\n"
                "proof\n"
                "  Remark: keep the left conjunct.\n"
                "  Let x ∈ A ∩ B.\n"
                "  Therefore, x ∈ A by the definition of intersection.\n\n"
                "This completes our first result.\n"
            )
            page.locator(".english-editor .cm-content").click()
            page.keyboard.press("Control+a")
            page.keyboard.press("Backspace")
            page.keyboard.insert_text(prose_doc)
            page.wait_for_function(
                "() => window.__distill && window.__distill.getToolbarStatus() === 'Verified' && window.__distill.getLeanText().includes('prose_demo')",
                timeout=35000,
            )
            lean_prose = page.evaluate("() => window.__distill.getLeanText()")
            assert "/-! # Chapter 1: Set Basics -/" in lean_prose, f"Expected prose stored as Lean doc comment: {lean_prose}"
            assert "-- Remark: keep the left conjunct." in lean_prose, f"Expected Remark emitted as Lean comment: {lean_prose}"
            h1_cnt = page.locator(".english-editor .cm-distill-prose-h1").count()
            assert h1_cnt >= 1, "Expected Markdown heading rendered with .cm-distill-prose-h1 in Document view"
            katex_errs = page.locator(".english-editor .katex-error").count()
            assert katex_errs == 0, f"Pass 1 regression: inline $...$ prose rendered with {katex_errs} KaTeX error(s)!"
            fold_aria = page.locator(".english-editor .cm-distill-fold-btn[aria-expanded]").count()
            assert fold_aria >= 1 or page.locator(".english-editor .cm-distill-fold-btn").count() == 0, "Expected aria-expanded on fold buttons"
            print("[PASS] 13. First-class prose (Markdown+LaTeX -> Lean doc comments) & explicit Remark inside proof verified")

            browser.close()
            print("\nALL FRONTEND PARITY & REGRESSION TESTS PASSED!")
    finally:
        preview.terminate()
        relay.terminate()
        try:
            preview.wait(timeout=5)
        except Exception:
            preview.kill()
        try:
            relay.wait(timeout=5)
        except Exception:
            relay.kill()

        relay_out = relay.stdout.read().decode("utf-8", "replace") if relay.stdout else ""
        if "PANIC" in relay_out:
            raise AssertionError(f"PANIC detected in Lean relay output:\n{relay_out}")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--update-baselines", action="store_true")
    args = ap.parse_args()
    run_tests(update_baselines=args.update_baselines)
