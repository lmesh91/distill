"""Starts the browser of the tests. Its pages may not throw: an editor goes on after an exception in it, and
the edit is lost without a sign."""

import os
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
