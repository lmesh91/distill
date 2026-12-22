"""Starts the browser that the tests take screenshots with."""

import os
from pathlib import Path

FONT_SETTINGS = Path(__file__).resolve().parent / "fonts" / "browser-tests.conf"


def launch_browser(playwright):
    """Chromium that draws text the same on every machine, so that approved images match."""
    return playwright.chromium.launch(
        args=["--font-render-hinting=full", "--disable-lcd-text"],
        env={**os.environ, "FONTCONFIG_FILE": str(FONT_SETTINGS)},
    )
