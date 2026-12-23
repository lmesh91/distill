#!/usr/bin/env python3
"""
Reads the page as a reader sees it.

Opens the gallery of `lake exe survey proofread` in Document view with everything unfolded, and compares
what is on screen with what Lean said:

- Every formula is typeset the way Lean typesets it, without errors, and with no name of Lean in it.
- Words are in the text font, and nothing that belongs to Lean stands among them.
- Titles are the titles in the source, and no word is repeated or lost.
- Nothing is cut off, and nothing lies over something else.

`python3 scripts/test-display.py [file.lean …]` checks other files. Needs a production build
(`npm run build`) and the compiled Lean library.
"""

import importlib.util
import json
import re
import subprocess
import sys
import time
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("typing_suite", ROOT / "scripts/test-typing-browser.py")
suite = importlib.util.module_from_spec(spec)
spec.loader.exec_module(suite)

GALLERY = ROOT / "scripts/survey/gallery"

# What is on screen, line by line: words with their font, and formulas with their LaTeX.
READ_PAGE = r"""
() => {
  // Code view has an editor of its own, which is hidden.
  const content = [...document.querySelectorAll('.cm-content')].find((el) => el.getBoundingClientRect().height > 0);
  const { state } = (content.cmTile ?? content.cmView).view;
  const view = (content.cmTile ?? content.cmView).view;
  const lines = [];
  for (const el of content.querySelectorAll('.cm-line, .cm-distill-theorem-title')) {
    if (el.matches('.cm-line') && el.querySelector('.cm-distill-theorem-title')) continue;
    const pieces = [];
    const walk = (node) => {
      if (node.nodeType === Node.TEXT_NODE) {
        if (node.textContent.trim() === '') { pieces.push({ words: node.textContent }); return; }
        const style = getComputedStyle(node.parentElement);
        if (style.visibility === 'hidden' || style.display === 'none') return;
        pieces.push({ words: node.textContent, font: style.fontFamily, size: style.fontSize });
        return;
      }
      if (node.nodeType !== Node.ELEMENT_NODE) return;
      if (node.matches('button, [aria-hidden=true]:not(.katex-html)')) return;
      if (node.matches('.katex-error')) { pieces.push({ latex: node.textContent, isError: true }); return; }
      if (node.matches('.katex')) {
        const tex = node.querySelector('annotation[encoding="application/x-tex"]');
        pieces.push({ latex: tex ? tex.textContent : node.textContent, isError: node.querySelector('.katex-error') !== null });
        return;
      }
      if (node.matches('[class*=badge], [class*=marker]')) return;
      node.childNodes.forEach(walk);
    };
    walk(el);
    const box = el.getBoundingClientRect();
    let source = '';
    if (el.matches('.cm-line')) { try { source = state.doc.lineAt(view.posAtDOM(el)).text; } catch {} }
    lines.push({
      pieces, source, kind: el.className,
      isCutOff: el.scrollWidth > el.clientWidth + 2, top: box.top, bottom: box.bottom, left: box.left, right: box.right,
    });
  }
  return lines;
}
"""

LEAN_WORDS = re.compile(r"(?<![\w'])(Nat|Int|Prop|Set|fun|sorry|True|False|Function\.\w+)(?![\w'])")
LEAN_SIGNS = re.compile(r"[∈∉⊆∪∩∅∀∃→↔¬∧∨≤≥≠↦⟨⟩↑✝λ]|:=|=>")
TWICE = re.compile(r"\b(\w+) \1\b|\b(\w{3,}) of \2\b", re.IGNORECASE)
LEAN_IN_LATEX = re.compile(r"\\(?:text|mathrm|operatorname)\{(Nat|Int|Rat|Set|Prop|Type|False|True|inl|inr|fst|snd|succ|cast)\}|↑|✝|\\text\{\?\}")
# `fact0`: a name with its argument stuck to it.
STUCK = re.compile(r"\\(?:text|mathrm|operatorname)\{\w+\}\s*(?:\\,\s*)?(?:\d|[a-z](?![a-z]))")


@contextmanager
def running_app():
    """The relay to Lean and the built site, while the pages are read."""
    commands = [
        ["node", "--experimental-strip-types", "relay/server.ts"],
        ["node", "./node_modules/vite/bin/vite.js", "preview", "--host", "127.0.0.1", "--port", "4194", "--strictPort"],
    ]
    quiet = {"cwd": ROOT, "env": suite.ENV, "stdout": subprocess.DEVNULL, "stderr": subprocess.STDOUT}
    running = [subprocess.Popen(command, **quiet) for command in commands]
    try:
        time.sleep(2.5)
        suite.wait_port(suite.URL)
        yield suite.URL
    finally:
        for process in running:
            process.terminate()


def latex_from_lean(page) -> set[str]:
    """Every formula that Lean typeset for this document."""
    found = set()

    def collect(value):
        if isinstance(value, dict):
            for key, item in value.items():
                if key == "latex" and isinstance(item, str):
                    found.add(squeeze(item))
                collect(item)
        elif isinstance(value, list):
            for item in value:
                collect(item)

    collect(page.evaluate("() => JSON.parse(JSON.stringify(window.__distill.getInspection() ?? {}))"))
    return found


def squeeze(latex: str) -> str:
    return re.sub(r"\s+", "", latex)


def shown(line: dict) -> str:
    return "".join(p.get("words") or (f"${p['latex']}$" if "latex" in p else "") for p in line["pieces"]).strip()


def is_prose(line: dict) -> bool:
    """A sentence of a statement or a proof, and not Lean or an `import`."""
    source = line["source"].strip()
    return bool(re.match(r"[A-Z¬(∀∃]", source)) and source.endswith((".", ":"))


def check(line: dict, own: set[str], from_lean: set[str]) -> list[str]:
    text = shown(line)
    problems = []
    is_title = "title" in line["kind"]
    if "[unresolved]" in text or "unresolved" in line["kind"]:
        return ["an unresolved step, though Lean accepts the proof"]
    if not (is_prose(line) or is_title):
        return []
    words = [p for p in line["pieces"] if p.get("font")]
    for piece in words:
        if "mono" in piece["font"].split(",")[0].lower() or "code" in piece["font"].split(",")[0].lower():
            problems.append(f"in the font for code: {piece['words'].strip()!r}")
            break
    prose = "".join(p["words"] if "words" in p else "§" for p in line["pieces"]).strip()
    if LEAN_SIGNS.search(prose):
        problems.append("symbols among the words")
    if LEAN_WORDS.search(prose) and not is_title:
        problems.append("Lean among the words")
    if TWICE.search(prose):
        problems.append("a word twice")
    if not is_title and not prose.endswith((".", ":")):
        problems.append("no full stop")
    for piece in line["pieces"]:
        if "latex" not in piece:
            continue
        latex = piece["latex"]
        if piece["isError"]:
            problems.append(f"a formula that cannot be typeset: {latex}")
        if LEAN_IN_LATEX.search(latex):
            problems.append(f"Lean in a formula: {latex}")
        if STUCK.search(latex):
            problems.append(f"a function without brackets: {latex}")
        # A variable or a number looks the same whoever typesets it.
        if len(squeeze(latex)) > 3 and squeeze(latex) not in from_lean and latex not in own:
            problems.append(f"not typeset by Lean: {latex}")
    if line["isCutOff"]:
        problems.append("cut off")
    return problems


def titles(source: str) -> list[str]:
    found = []
    for line in source.splitlines():
        match = re.match(r"\s*distill (?:theorem|lemma|def|structure|inductive) ([^({\[:]+)$", line)
        if match:
            found.append(match.group(1).strip())
    return found


def sentences_of(inspection: dict) -> list[str]:
    """What Lean says of every proof, in its order: the text of each step and then of those inside it."""

    def words(parts) -> str:
        out = ""
        for part in parts or []:
            if "children" in part:
                out += words(part["children"])
            else:
                out += "§" if part.get("kind") == "math" else part.get("text", "")
        return out

    def walk(steps):
        for step in steps or []:
            yield words(step.get("text"))
            yield from walk(step.get("children"))

    return [s for d in inspection.get("declarations", []) for s in walk(d.get("steps"))]


def out_of_order(lines: list[dict], expected: list[str]) -> list[str]:
    """Steps on screen that come before one that Lean puts first. Both must be on screen exactly once."""

    def key(text: str) -> str:
        return re.sub(r"[§\s.:]+", " ", text).strip().lower()

    seen = ["".join(p["words"] if "words" in p else "§" for p in l["pieces"]) for l in lines]
    seen = [key(s) for s in seen]
    expected = [key(s) for s in expected]
    both = [s for s in expected if s and seen.count(s) == 1 and expected.count(s) == 1]
    places = [seen.index(s) for s in both]
    return [both[i + 1] for i in range(len(places) - 1) if places[i + 1] < places[i]]


def check_file(page, path: Path) -> list[str]:
    page.evaluate("(source) => window.__distill.loadSource(source)", path.read_text())
    page.get_by_role("button", name="Document", exact=True).click()
    suite.wait_answer(page)
    # Unfold everything, a few at a time since each one makes room for others.
    for _ in range(300):
        folded = page.locator('.cm-content [aria-expanded="false"]')
        if folded.count() == 0:
            break
        folded.first.click()
        time.sleep(0.04)
    time.sleep(0.8)
    from_lean = latex_from_lean(page)
    lines = page.evaluate(READ_PAGE)
    problems = []
    for line in lines:
        for problem in check(line, set(), from_lean):
            problems.append(f"{path.name}: {problem}\n    in: {shown(line)}")
    inspection = page.evaluate("() => JSON.parse(JSON.stringify(window.__distill.getInspection() ?? {}))")
    for text in out_of_order(lines, sentences_of(inspection)):
        problems.append(f"{path.name}: out of order\n    in: {text}")
    if len(lines) < 5:
        problems.append(f"{path.name}: nothing is on screen")
    # Lines that lie over each other.
    placed = sorted((l for l in lines if l["bottom"] > l["top"] and "title" not in l["kind"]), key=lambda l: l["top"])
    for above, below in zip(placed, placed[1:]):
        if above["bottom"] > below["top"] + 3 and above["left"] < below["right"] and below["left"] < above["right"]:
            problems.append(f"{path.name}: one line lies over another\n    in: {shown(below)}")
    source = page.evaluate("() => window.__distill.getHybridSource()")
    on_screen = [shown(l) for l in lines if "title" in l["kind"]]
    for title in titles(source):
        if not any(title == seen or seen.endswith(title) for seen in on_screen):
            problems.append(f"{path.name}: the title {title!r} is not on screen. There is {on_screen}")
    print(f"{path.name}: {len(lines)} lines, {len(problems)} problems")
    return problems


def main() -> int:
    files = [Path(a) for a in sys.argv[1:]] or sorted(GALLERY.glob("*.lean"))
    problems = []
    with running_app() as url, suite.sync_playwright() as p:
        browser = suite.launch_browser(p)
        # Tall enough for all of a file, since the editor only draws what is in view.
        page = browser.new_page(viewport={"width": 1100, "height": 12000})
        page.goto(url, wait_until="networkidle")
        suite.wait_answer(page)
        for file in files:
            problems += check_file(page, file)
        browser.close()
    kinds = {}
    for problem in problems:
        kind = problem.split(": ", 1)[1].split(":")[0].split("\n")[0]
        kinds[kind] = kinds.get(kind, 0) + 1
    print("\n".join(problems))
    print(json.dumps(kinds, indent=2, ensure_ascii=False))
    print("PASS" if not problems else f"FAIL: {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
