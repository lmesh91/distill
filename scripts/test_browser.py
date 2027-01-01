"""Starts the browser of the tests. Its pages may not throw: an editor goes on after an exception in it, and
the edit is lost without a sign."""

import os
import time
from pathlib import Path

FONT_SETTINGS = Path(__file__).resolve().parent / "fonts" / "browser-tests.conf"

# What the browser itself reports about requests, which is not an exception.
NOT_AN_EXCEPTION = ("Failed to load resource", "WebSocket connection to")


def launch_browser(playwright):
    """Chromium that draws text the same on every machine, so that approved images match. Closing it fails if
    a page threw an exception."""
    browser = playwright.chromium.launch(
        args=["--font-render-hinting=full", "--disable-lcd-text"],
        env={**os.environ, "FONTCONFIG_FILE": str(FONT_SETTINGS)},
    )
    thrown: list[str] = []

    def watch(page):
        # `SLOW=8` makes the page that many times slower, to see whether a test depends on time.
        if rate := os.environ.get("SLOW"):
            page.context.new_cdp_session(page).send("Emulation.setCPUThrottlingRate", {"rate": float(rate)})
        page.on("pageerror", lambda error: thrown.append(str(error)))
        page.on(
            "console",
            lambda m: thrown.append(m.text) if m.type == "error" and not m.text.startswith(NOT_AN_EXCEPTION) else None,
        )

    new_context, new_page, close = browser.new_context, browser.new_page, browser.close

    def watched_context(**options):
        context = new_context(**options)
        context.on("page", watch)
        return context

    def watched_page(**options):
        page = new_page(**options)
        watch(page)
        return page

    def checked_close(**options):
        close(**options)
        assert not thrown, f"The page threw {len(thrown)} exceptions:\n" + "\n".join(dict.fromkeys(thrown))

    browser.new_context, browser.new_page, browser.close = watched_context, watched_page, checked_close
    return browser


# ── Waiting for a state, and not for a time ──

VIEWS = {"Document": ".english-editor", "Code": ".lean-editor"}


def source_of(page) -> str:
    return page.evaluate("() => window.__distill.getHybridSource()")


def state_of(page) -> dict:
    return page.evaluate(
        """() => {
            const d = window.__distill;
            const shown = (sel) => {
                const content = document.querySelector(sel + ' .cm-content');
                const view = content?.cmTile?.root?.view ?? content?.cmView?.view;
                return view && content.getClientRects().length ? view.state.doc.toString() : null;
            };
            const [english, lean] = [shown('.english-editor'), shown('.lean-editor')];
            return {
                status: d.getStatus(), current: d.isCurrent(), structured: d.isStructuredFromLean(),
                inspected: d.getInspection() !== null, toolbar: d.getToolbarStatus(), leanView: d.getLeanViewStatus(),
                newest: (english === null || english === d.getEnglishText()) && (lean === null || lean === d.getLeanText()),
                fonts: document.fonts.status, source: d.getHybridSource(),
            };
        }"""
    )


def wait_settled(page, timeout: float = 30, structured: bool = True) -> dict:
    """Wait until Lean's answer is about the text as it is now, and the page shows it and has nothing to do."""

    def is_settled(s: dict) -> bool:
        return (
            s["current"]
            and s["status"] in ("Done", "Ready")
            and s["inspected"]
            and (s["structured"] or not structured)
            and s["leanView"] != "checking"
            and s["newest"]
            and s["fonts"] == "loaded"
        )

    deadline = time.monotonic() + timeout
    before = None
    while True:
        state = state_of(page)
        # Two looks with a frame between them, since one answer can start something new.
        if is_settled(state) and state == before:
            return state
        before = state
        assert time.monotonic() < deadline, f"The document did not settle: {state}"
        page.evaluate("() => new Promise((r) => requestAnimationFrame(() => setTimeout(r, 30)))")


def show_view(page, name: str):
    """Open Document, Split or Code view, and wait until its editors are there."""
    page.get_by_role("button", name=name, exact=True).click()
    for view, editor in VIEWS.items():
        page.locator(f"{editor} .cm-content").wait_for(state="visible" if name in (view, "Split") else "hidden")


def press_until(page, key: str, is_done, what: str, timeout: float = 10) -> str:
    """Press a key once, and wait for the source that it makes."""
    page.keyboard.press(key)
    deadline = time.monotonic() + timeout
    while not is_done(source := source_of(page)):
        assert time.monotonic() < deadline, f"{what}: {source}"
        page.wait_for_timeout(20)
    return source


def press_to_change(page, key: str) -> str:
    before = source_of(page)
    return press_until(page, key, lambda now: now != before, f"{key} did not change the document")
