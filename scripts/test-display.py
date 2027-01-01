#!/usr/bin/env python3
"""
Reads the page as a reader sees it.

Opens the gallery of `lake exe survey proofread` in Document view with everything unfolded, and compares
what is on screen with what Lean said:

- Every formula is typeset the way Lean typesets it, without errors, and with no name of Lean in it.
- Words are in the text font, and nothing that belongs to Lean stands among them.
- Titles are the titles in the source, and no word is repeated or lost.
- Steps come in the order of the proof. Paragraphs of one depth start at one place. Outside of proofs, the rows
  that a line wraps to start right of it.
- A step that only announces something has its reasons below it from the start. The marks of sentences and
  parts are in sight, and an open explanation stands below its sentence.
- Everything in the toolbar is on the screen, whatever Lean says.
- Nothing is cut off, lies over something else, or is too faint: in both themes, in Split view, and in
  a window as narrow as a phone.
- A closed proof has only words of the author and grey ones of Distill, and closing leaves the source alone.
- A sentence that cannot be read has buttons for sentences that can.
- The card of every word that can be pointed at explains it, and the goals read like the proof.

`python3 scripts/test-display.py [file.lean …]` checks other files. `--quick` leaves out the cards and the
goals. Needs a production build
(`npm run build`) and the compiled Lean library.
"""

import importlib.util
import re
import sys
import time
from pathlib import Path

from servers import running_servers

from playwright.sync_api import TimeoutError as PlaywrightTimeout

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("typing_suite", ROOT / "scripts/test-typing-browser.py")
suite = importlib.util.module_from_spec(spec)
spec.loader.exec_module(suite)

GALLERY = ROOT / "scripts/survey/gallery"

# The words of an element with their font and contrast, and its formulas with their LaTeX.
READ_PIECES = r"""
const channels = (color) => (color.match(/[\d.]+/g) ?? []).map(Number);
const toRgb = (color) => {
  const c = channels(color);
  // Chromium writes the result of `color-mix` as `color(srgb r g b / a)`, from 0 to 1.
  return color.startsWith('color(') ? [c[0] * 255, c[1] * 255, c[2] * 255, c[3] ?? 1] : [c[0], c[1], c[2], c[3] ?? 1];
};
const over = (top, below) => [0, 1, 2].map((i) => top[i] * top[3] + below[i] * (1 - top[3]));
const backgroundOf = (el) => {
  const layers = [];
  for (let e = el; e; e = e.parentElement) layers.push(toRgb(getComputedStyle(e).backgroundColor));
  return layers.reverse().reduce((below, top) => over(top, below), [255, 255, 255]);
};
const brightness = (rgb) => {
  const [r, g, b] = rgb.map((v) => (v / 255 <= 0.03928 ? v / 255 / 12.92 : ((v / 255 + 0.055) / 1.055) ** 2.4));
  return 0.2126 * r + 0.7152 * g + 0.0722 * b;
};
const contrastOf = (el) => {
  const below = backgroundOf(el);
  const [a, b] = [brightness(over(toRgb(getComputedStyle(el).color), below)), brightness(below)];
  return (Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05);
};
const readPieces = (root, isWhole = false) => {
  const pieces = [];
  const walk = (node) => {
    if (node.nodeType === Node.TEXT_NODE) {
      if (node.textContent.trim() === '') { pieces.push({ words: node.textContent }); return; }
      const style = getComputedStyle(node.parentElement);
      if (style.visibility === 'hidden' || style.display === 'none') return;
      pieces.push({ words: node.textContent, font: style.fontFamily, contrast: contrastOf(node.parentElement),
        isGenerated: node.parentElement.closest('.cm-distill-generated') !== null });
      return;
    }
    if (node.nodeType !== Node.ELEMENT_NODE) return;
    if (node.matches('button, pre, code, [aria-hidden=true]:not(.katex-html)')) return;
    if (node.matches('.katex-error')) { pieces.push({ latex: node.textContent, isError: true }); return; }
    if (node.matches('.katex')) {
      const tex = node.querySelector('annotation[encoding="application/x-tex"]');
      pieces.push({
        latex: tex ? tex.textContent : node.textContent, isGenerated: node.closest('.cm-distill-generated') !== null, isError: node.querySelector('.katex-error') !== null,
        contrast: contrastOf(node), right: node.getBoundingClientRect().right,
      });
      return;
    }
    if (node.matches('[class*=badge], .cm-distill-all')) return;
    // The sentence above the first line of a structure is a line of its own, and so is an explanation.
    if (!isWhole && node !== root && node.matches('.cm-distill-said-intro, .cm-distill-title-below, .cm-distill-passage')) return;
    node.childNodes.forEach(walk);
  };
  walk(root);
  return pieces;
};
// Where the first row of a line starts, and the row below it that starts furthest to the left.
const startsOf = (root) => {
  const boxes = [];
  const closing = [];
  const walk = (node) => {
    if (node.nodeType === Node.TEXT_NODE) {
      if (!node.textContent.trim()) return;
      const range = document.createRange();
      range.selectNodeContents(node);
      boxes.push(...range.getClientRects());
      if (/^[.,;:)]/.test(node.textContent)) {
        range.setEnd(node, 1);
        closing.push(range.getBoundingClientRect().left);
      }
      return;
    }
    if (node.nodeType !== Node.ELEMENT_NODE || node.matches('button, code, .katex-mathml, .cm-distill-indent, .cm-distill-all')) return;
    if (node !== root && node.matches('.cm-distill-said-intro, .cm-distill-title-below, .cm-distill-passage')) return;
    if (node.matches('.katex-html')) { node.querySelectorAll('.base, .katex-base').forEach((b) => boxes.push(b.getBoundingClientRect())); return; }
    node.childNodes.forEach(walk);
  };
  walk(root);
  const seen = boxes.filter((b) => b.width > 1);
  if (seen.length === 0) return {};
  // A tall formula reaches above the words beside it, so a row is all that has its middle within the tallest box.
  const highest = seen.reduce((a, b) => (b.top < a.top ? b : a));
  const top = seen.filter((b) => b.top < highest.top + 4).reduce((a, b) => (b.bottom > a.bottom ? b : a));
  const first = seen.filter((b) => (b.top + b.bottom) / 2 < top.bottom);
  const wrapped = seen.filter((b) => !first.includes(b));
  return { start: Math.min(...first.map((b) => b.left)), wrapped: Math.min(99999, ...wrapped.map((b) => b.left)),
    startsWithStop: closing.some((left) => wrapped.some((b) => Math.abs(b.left - left) < 0.5 && !seen.some((o) => o.right <= left + 1 && o.top < b.bottom && o.bottom > b.top))) };
};
// The words that can be pointed at, and are underlined as far as the space after them at the end of a row.
const underlinedSpaces = (root) => [...root.querySelectorAll('.cm-distill-hoverable')].filter((el) => {
  const words = [];
  const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
  while (walker.nextNode()) for (const word of walker.currentNode.textContent.matchAll(/\S+/g)) {
    const range = document.createRange();
    range.setStart(walker.currentNode, word.index);
    range.setEnd(walker.currentNode, word.index + word[0].length);
    words.push(...range.getClientRects());
  }
  const style = getComputedStyle(el);
  // The underline is the border, or a background that is a bit shorter than the row.
  const short = parseFloat(style.borderBottomWidth) > 0 ? 0 : parseFloat(style.backgroundSize.split('- ')[1] ?? 0);
  return [...el.getClientRects()].some((row) => {
    const inRow = words.filter((w) => w.top < row.bottom && w.bottom > row.top);
    return inRow.length > 0 && row.right - short > Math.max(...inRow.map((w) => w.right)) + 1.5;
  });
}).map((el) => el.textContent);
"""

# What is on screen, line by line.
READ_PAGE = "() => {" + READ_PIECES + r"""
  // Code view has an editor of its own, which can be hidden.
  const content = document.querySelector('.english-editor .cm-content');
  const { view } = content.cmTile ?? content.cmView;
  const lines = [];
  const marksOf = (el) => [...el.querySelectorAll('.cm-distill-mark')]
    .filter((mark) => (mark.closest('.cm-distill-passage') ?? mark.closest('.cm-line')) === el)
    .map((mark) => {
      const { left, right, top } = mark.getBoundingClientRect();
      return { left, right, top, what: mark.getAttribute('aria-label'), isOpen: mark.getAttribute('aria-expanded') === 'true' };
    });
  for (const el of content.querySelectorAll('.cm-line, .cm-distill-theorem-title, .cm-distill-title-below, .cm-distill-said-intro, .cm-distill-passage')) {
    if (el.matches('.cm-line') && el.querySelector('.cm-distill-theorem-title')) continue;
    const pieces = readPieces(el);
    const box = el.getBoundingClientRect();
    let source = '';
    if (el.matches('.cm-line')) { try { source = view.state.doc.lineAt(view.posAtDOM(el)).text; } catch {} }
    lines.push({
      // A paragraph has the explanations between its sentences.
      pieces, flow: el.matches('.cm-line') ? readPieces(el, true) : [], source, kind: el.className, isSaid: el.matches('.cm-distill-said') || el.querySelector('.cm-distill-said:not(.cm-distill-said-intro)') !== null || el.matches('.cm-distill-passage'),
      title: el.querySelector('strong')?.textContent ?? '',
      badge: Math.min(99, ...[...el.querySelectorAll('[class*=badge]')].map(contrastOf)), ...startsOf(el),
      underlined: underlinedSpaces(el), marks: marksOf(el), passages: el.querySelectorAll('.cm-distill-passage').length,
      isCutOff: el.scrollWidth > el.clientWidth + 2 || pieces.some((p) => p.right > box.right + 2),
      top: box.top, bottom: box.bottom, left: box.left, right: box.right,
    });
  }
  return lines;
}"""

# The words that can be pointed at, once each, with their place in the document.
FIND_WORDS = r"""
() => {
  const content = document.querySelector('.english-editor .cm-content');
  const { view } = content.cmTile ?? content.cmView;
  const seen = new Map();
  for (const el of content.querySelectorAll('.cm-distill-hoverable')) {
    const word = el.textContent.trim().toLowerCase();
    if (!seen.has(word)) seen.set(word, view.posAtDOM(el));
  }
  return [...seen];
}
"""

# Bring a word into view. Returns where to point.
SHOW_WORD = r"""
async ([word, pos]) => {
  const content = document.querySelector('.english-editor .cm-content');
  const { view } = content.cmTile ?? content.cmView;
  view.dispatch({ effects: view.constructor.scrollIntoView(pos, { y: 'center' }) });
  await new Promise((done) => setTimeout(done, 120));
  const el = [...content.querySelectorAll('.cm-distill-hoverable')].find(
    (el) => el.textContent.trim().toLowerCase() === word && view.posAtDOM(el) === pos);
  const box = el.getClientRects()[0];
  return [box.x + Math.min(6, box.width / 2), box.y + box.height / 2];
}
"""

READ_CARD = "() => {" + READ_PIECES + r"""
  const card = document.querySelector('.cm-distill-hover-card');
  if (!card) return null;
  const box = card.getBoundingClientRect();
  return {
    title: card.querySelector('.cm-distill-hover-header')?.textContent ?? '',
    texts: [...card.querySelectorAll('.cm-distill-hover-summary')].map(readPieces),
    hasLean: card.querySelector('pre') !== null,
    isInside: box.left >= 0 && box.top >= 0 && box.right <= innerWidth + 1 && box.bottom <= innerHeight + 1,
  };
}"""

READ_GOALS = "() => {" + READ_PIECES + r"""
  return [...document.querySelectorAll('.goal-card .english-line, .goal-card .english-target')].map((el) => ({
    pieces: readPieces(el), isCutOff: el.scrollWidth > el.clientWidth + 2,
  }));
}"""

LEAN_WORDS = re.compile(r"(?<![\w'])(Nat|Int|Prop|Set|fun|sorry|True|False|Function\.\w+)(?![\w'])")
LEAN_SIGNS = re.compile(r"[∈∉⊆∪∩∅∀∃→↔¬∧∨≤≥≠↦⟨⟩↑✝λ]|:=|=>")
TWICE = re.compile(r"\b(\w+) \1\b|\b(\w{3,}) of \2\b", re.IGNORECASE)
LEAN_IN_LATEX = re.compile(r"\\(?:text|mathrm|operatorname)\{(Nat|Int|Rat|Set|Prop|Type|False|True|inl|inr|fst|snd|succ|cast)\}|↑|✝|\\text\{\?\}")
# `fact0`: a name with its argument stuck to it.
STUCK = re.compile(r"\\(?:text|mathrm|operatorname)\{\w+\}\s*(?:\\,\s*)?(?:\d|[a-z](?![a-z]))")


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
    # What Lean sends when an explanation is opened is in the document.
    collect(page.evaluate("() => JSON.parse(JSON.stringify(window.__distill.getBlocks()))"))
    return found


def squeeze(latex: str) -> str:
    return re.sub(r"\s+", "", latex)


def is_from_lean(latex: str, from_lean: set[str]) -> bool:
    """Lean typeset it, or everything between its relations: "a ∈ ℤ" and "a = b = c" are a sentence to
    Lean, and not one formula. A variable or a number looks the same whoever typesets it."""
    if latex in from_lean:
        return True
    if len(latex) <= 3 or re.fullmatch(r"\\mathbb\{?[A-Z]\}?", latex):
        return True
    relations = re.finditer(r"\\in(?![a-z])|(?<!\\n)=|\\leq?(?![a-z])|<", latex)
    return any(
        is_from_lean(latex[: r.start()], from_lean) and is_from_lean(latex[r.end() :], from_lean) for r in relations
    )


def shown(line: dict) -> str:
    return "".join(p.get("words") or (f"${p['latex']}$" if "latex" in p else "") for p in line["pieces"]).strip()


def is_prose(line: dict) -> bool:
    """A sentence of a statement or a proof, and not Lean or an `import`."""
    source = line["source"].strip()
    return bool(re.match(r"[A-Z¬(∀∃]", source)) and source.endswith((".", ":"))


def check_text(pieces: list[dict], from_lean: set[str], is_title: bool = False) -> list[str]:
    """What is wrong with some text wherever it stands: its fonts, colours, words and formulas."""
    problems = []
    for piece in pieces:
        if piece.get("font") and re.search("mono|code", piece["font"].split(",")[0].lower()):
            problems.append(f"in the font for code: {piece['words'].strip()!r}")
            break
    faint = [p for p in pieces if p.get("contrast", 21) < 3]
    if faint:
        problems.append(f"hard to read: contrast {faint[0]['contrast']:.1f}")
    prose = prose_of(pieces)
    if LEAN_SIGNS.search(prose):
        problems.append("symbols among the words")
    if LEAN_WORDS.search(prose) and not is_title:
        problems.append("Lean among the words")
    if TWICE.search(prose) and not is_title:
        problems.append("a word twice")
    for piece in pieces:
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
        if not is_from_lean(squeeze(latex), from_lean):
            problems.append(f"not typeset by Lean: {latex}")
    return problems


def prose_of(pieces: list[dict]) -> str:
    return "".join(p["words"] if "words" in p else "§" for p in pieces).strip()


def check(line: dict, from_lean: set[str]) -> list[str]:
    is_title = "theorem-title" in line["kind"]
    if "[unresolved]" in shown(line) or "unresolved" in line["kind"]:
        return ["an unresolved step, though Lean accepts the proof"]
    if shown(line).startswith("⋯"):
        return ["Lean in place of a step"]
    if not (is_prose(line) or line["isSaid"] or is_title):
        return ["code in a card"] if "def-body" in line["kind"] and line["source"].strip() else []
    problems = check_text(line["pieces"], from_lean, is_title)
    if is_title and shown(line) != line["title"].strip():
        problems.append("more than a title in the title bar")
    if line["badge"] < 4.45:
        problems.append(f"a label that is hard to read: contrast {line['badge']:.1f}")
    # A proof has paragraphs, which are told apart by the room between them.
    if not re.search("title|prose|step-english|passage", line["kind"]) and line.get("wrapped", 99999) < line.get("start", 0) + 8:
        problems.append(f"a row that starts {line['wrapped'] - line['start']:+.0f} px from its line, like a new step")
    if line.get("startsWithStop"):
        problems.append("a row that starts with a full stop or a comma")
    if line.get("underlined"):
        problems.append(f"a space is underlined after {line['underlined'][0]!r}")
    if not (is_title or line["isSaid"]) and not prose_of(line["pieces"]).endswith((".", ":")):
        problems.append("no full stop")
    if line["isCutOff"]:
        problems.append("cut off")
    return problems


def titles(source: str) -> list[str]:
    found = []
    for line in source.splitlines():
        match = re.match(r"\s*distill (?:theorem|lemma|def|structure|inductive) ([^({\[:]+?)(?: where)?$", line)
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
            # The page has a line for each sentence of the source. The reasons are below the first one.
            first, *rest = words(step.get("sourceText") or step.get("text")).split("\n")
            inside = step.get("children") or []
            yield first
            yield from walk([s for s in inside if s.get("origin") == "generated"])
            yield from rest
            yield from walk([s for s in inside if s.get("origin") != "generated"])

    return [s for d in inspection.get("declarations", []) for s in walk(d.get("steps"))]


def out_of_order(lines: list[dict], expected: list[str]) -> list[str]:
    """Steps on screen that come before one that Lean puts first. Both must be on screen exactly once."""

    def key(text: str) -> str:
        return re.sub(r"[§\s.:]+", " ", text).strip().lower()

    page = " | ".join(key("".join(p["words"] if "words" in p else "§" for p in l["flow"])) for l in lines)
    expected = [key(s) for s in expected]
    both = [s for s in expected if s and page.count(s) == 1 and sum(other.count(s) for other in expected) == 1]
    places = [page.index(s) for s in both]
    return [both[i + 1] for i in range(len(places) - 1) if places[i + 1] < places[i]]


def press(page, name: str) -> None:
    """Open or close all of every proof, or show them as they were written."""
    for button in page.locator(".cm-distill-all-btn", has_text=name).all():
        if button.is_enabled():
            # It is only there while something points at its line.
            button.locator("xpath=ancestor::*[contains(concat(@class, ' '), 'cm-line ')]").hover()
            button.click()
            time.sleep(0.04)


def unfold(page) -> None:
    """Open every explanation, one after another since each one makes room for others. What Lean did is code."""
    for _ in range(300):
        folded = page.locator('.english-editor .cm-content .cm-distill-mark[aria-expanded="false"]:not([aria-label$="the Lean"])')
        if folded.count() == 0:
            # What an explanation has inside can still be on its way.
            page.wait_for_function("() => ![...document.querySelectorAll('.cm-distill-passage')].some((p) => p.textContent === '…')", timeout=20000)
            if folded.count() == 0:
                return
        folded.first.click()
        time.sleep(0.04)


def show(page, view: str, width: int, theme: str) -> list[dict]:
    """The lines of Document view after the page has changed."""
    # The editor draws only the lines in the window, and narrow lines are more rows.
    page.set_viewport_size({"width": width, "height": 12000 if width > 600 else 30000})
    page.evaluate("(theme) => document.documentElement.setAttribute('data-theme', theme)", theme)
    page.get_by_role("button", name=view, exact=True).click()
    page.mouse.move(2, 2)
    time.sleep(0.6)
    return page.evaluate(READ_PAGE)


def check_lines(lines: list[dict], from_lean: set[str]) -> list[str]:
    problems = [f"{problem}\n    in: {shown(line)}" for line in lines for problem in check(line, from_lean)]
    if len(lines) < 5:
        problems.append("nothing is on screen")
    # Steps of one depth start at one place, whatever is the matter with them.
    first_at = {}
    for line in lines:
        kind = re.search(r"cm-distill-(step|callout-body)", line["kind"])
        if not kind or "start" not in line or not line["source"].strip():
            continue
        depth = len(line["source"]) - len(line["source"].lstrip())
        begins = min([line["start"], *(m["left"] for m in line["marks"])])
        first, at = first_at.setdefault((kind.group(1), depth), (line, begins))
        if abs(at - begins) > 1.5:
            problems.append(
                f"{begins - at:+.0f} px from another step of its depth\n    in: {shown(line)}\n    and: {shown(first)}"
            )
    for line in lines:
        if any(m["left"] < line["left"] - 0.5 or m["right"] > line["right"] + 0.5 for m in line["marks"]):
            problems.append(f"a mark that is cut off\n    in: {shown(line)}")
        is_open = [m for m in line["marks"] if m["isOpen"] and m["what"].endswith("the explanation")]
        if len(is_open) > line["passages"]:
            problems.append(f"an explanation that is open and not there\n    in: {shown(line)}")
    # Lines that lie over each other.
    placed = sorted((l for l in lines if l["bottom"] > l["top"] and not re.search("title|intro|passage", l["kind"])), key=lambda l: l["top"])
    for above, below in zip(placed, placed[1:]):
        if above["bottom"] > below["top"] + 3 and above["left"] < below["right"] and below["left"] < above["right"]:
            problems.append(f"one line lies over another\n    in: {shown(below)}")
    return problems


def check_hovers(page) -> list[str]:
    """Point at every word that can be explained, once."""
    words = page.evaluate(FIND_WORDS)
    # A real window, in which a card has to find its place.
    page.set_viewport_size({"width": 1100, "height": 800})
    problems = []
    for word, position in words:
        page.mouse.move(2, 2)
        page.wait_for_selector(".cm-distill-hover-card", state="detached")
        x, y = page.evaluate(SHOW_WORD, [word, position])
        page.mouse.move(x - 1, y)
        page.mouse.move(x, y, steps=3)
        try:
            page.wait_for_selector(".cm-distill-hover-card", timeout=2500)
        except PlaywrightTimeout:
            problems.append(f"no card\n    for: {word!r}")
            continue
        time.sleep(0.25)
        card = page.evaluate(READ_CARD)
        found_here = []
        if not any(prose_of(text) for text in card["texts"]):
            found_here.append("a card that explains nothing")
        if not card["isInside"]:
            found_here.append("a card that is cut off")
        for text in card["texts"]:
            formulas = {squeeze(p["latex"]) for p in text if "latex" in p}
            found_here += check_text(text, formulas)
        said = " / ".join(shown({"pieces": text}) for text in card["texts"])
        problems += [f"{problem}\n    in the card for {word!r}: {said}" for problem in found_here]
    return problems


def check_goals(page) -> list[str]:
    """The goals before every step, in the panel."""
    page.set_viewport_size({"width": 1400, "height": 3000})
    if page.locator(".context-body").count() == 0:
        page.get_by_text("Context", exact=True).first.click()
    before = page.get_by_role("button", name="Before", exact=True)
    problems, seen, explained = [], set(), set()
    steps = page.locator(".english-editor .cm-distill-step-english")
    for n in range(steps.count()):
        if n >= steps.count():
            break
        steps.nth(n).click(position={"x": 60, "y": 8})
        time.sleep(0.25)
        if before.count():
            before.first.click()
        for line in page.evaluate(READ_GOALS):
            text = shown(line)
            if text in seen:
                continue
            seen.add(text)
            formulas = {squeeze(p["latex"]) for p in line["pieces"] if "latex" in p}
            found = check_text(line["pieces"], formulas) + (["cut off"] if line["isCutOff"] else [])
            problems += [f"{problem}\n    in the goal: {text}" for problem in found]
        words = page.locator(".goal-card .atom-definition")
        for i, word in enumerate(words.all_inner_texts()):
            if word in explained:
                continue
            explained.add(word)
            words.nth(i).hover()
            time.sleep(0.4)
            card = page.locator(".atom-popover")
            if card.count() != 1 or card.locator(".atom-summary").count() == 0:
                problems.append(f"a card that explains nothing\n    in the goals, for: {word}")
            page.mouse.move(2, 2)
            time.sleep(0.2)
    if not seen:
        problems.append("no goals are shown")
    page.get_by_role("button", name="Hide Context").click()
    return problems


def written(line: dict) -> str:
    """What is there of the author's text."""
    return shown({"pieces": [p for p in line["pieces"] if not p.get("isGenerated")]})


def check_closing(page, from_lean: set[str]) -> list[str]:
    """Close all parts of every proof, open one of them, and go back to what was written."""
    source = page.evaluate("() => window.__distill.getHybridSource()")
    press(page, "As written")
    everything = [shown(l) for l in show(page, "Document", 1100, "light")]
    # A part with something in it that is not shown stays open, and its mark cannot be used.
    closable = page.locator('.cm-distill-mark[aria-label="Close this part"]:enabled')
    is_offered = closable.count() > 0
    press(page, "Close all")
    closed = page.locator('.cm-distill-mark[aria-label="Open this part"]')
    problems = []
    if is_offered and (closed.count() == 0 or closable.count() > 0):
        problems.append(f"closed: {closable.count()} parts are still open, and {closed.count()} are closed")
    if closed.count() > 0:
        for width in [1100, 420]:
            there = show(page, "Document", width, "light")
            texts = [written(l) for l in there]
            problems += [f"closed, {width} px: {p}" for p in check_lines(there, from_lean)]
            rest = iter(everything)
            # Of a line with a closed part, only the heading is there.
            if not all(any(line.startswith(text) for line in rest) for text in texts if text):
                problems.append(f"closed, {width} px: the page has black words that the proof does not have")
            if len("".join(texts)) >= len("".join(everything)):
                problems.append(f"closed, {width} px: nothing is closed")
        closed.first.click()
        time.sleep(0.1)
        if len("".join(written(l) for l in page.evaluate(READ_PAGE))) <= len("".join(texts)):
            problems.append("closed: a part does not open by itself")
    press(page, "As written")
    if [shown(l) for l in show(page, "Document", 1100, "light")] != everything:
        problems.append("closed: the proof is not the same after it was closed")
    if page.evaluate("() => window.__distill.getHybridSource()") != source:
        problems.append("closed: the source has changed")
    return problems


# How well the message of an error can be read, and whether its card is in the window.
READ_ERROR = "() => {" + READ_PIECES + r"""
  const box = document.querySelector('.cm-distill-hover-card').getBoundingClientRect();
  return {
    // Sentences are in the font for reading. What they quote is code.
    hasProseInMono: readPieces(document.querySelector('.cm-lean-diag-msg')).some((p) => /mono/i.test((p.font ?? '').split(',')[0])),
    contrast: Math.min(...[...document.querySelectorAll('.cm-lean-diag-msg, .cm-lean-fix')].map(contrastOf)),
    isInside: box.left >= 4 && box.right <= innerWidth - 4 && box.bottom <= innerHeight + 1,
  };
}"""

MISSPELLED = suite.HEAD + """distill theorem subsets are transitive
  Let A, B, and C be sets.
  Suppose that A ⊆ B and B ⊆ C.
  Then A ⊆ C.
proof
  Let x ∈ A.
  Sinse A ⊆ B and x ∈ A, x ∈ B.
  Since B ⊆ C and x ∈ B, x ∈ C.
"""


def check_suggestions(page) -> list[str]:
    """A sentence that cannot be read has buttons for what can, which change the text only if pressed."""
    page.set_viewport_size({"width": 1100, "height": 800})
    page.evaluate("(source) => window.__distill.loadSource(source)", MISSPELLED)
    suite.wait_answer(page)
    want = "Since A ⊆ B and x ∈ A, x ∈ B."
    buttons = page.locator(".cm-distill-hover-card .cm-lean-fix")
    line = suite.editor_state(page, "document")["lines"].index("  Sinse A ⊆ B and x ∈ A, x ∈ B.")
    source = "() => window.__distill.getHybridSource()"

    def by_mouse():
        page.mouse.move(2, 2)
        box = page.locator(".english-editor .cm-lean-squiggle-error").first.bounding_box()
        page.mouse.move(box["x"] + 4, box["y"] + 10)
        page.mouse.move(box["x"] + 8, box["y"] + 10, steps=3)
        buttons.first.wait_for(timeout=5000)

    def by_keyboard():
        suite.put_cursor(page, "document", line)
        page.keyboard.press("Control+.")
        buttons.first.wait_for(timeout=5000)

    problems = []
    for theme, width, name, open_card, press in [
        ("light", 1100, "mouse", by_mouse, lambda: buttons.first.click()),
        ("dark", 420, "keyboard", by_keyboard, lambda: page.keyboard.press("Enter")),
    ]:
        page.set_viewport_size({"width": width, "height": 800})
        page.evaluate("(theme) => document.documentElement.setAttribute('data-theme', theme)", theme)
        time.sleep(0.4)
        open_card()
        card = page.evaluate(READ_ERROR)
        if card["contrast"] < 3 or not card["isInside"]:
            problems.append(f"{name}: the card is hard to read or cut off: {card}")
        if card["hasProseInMono"]:
            problems.append(f"{name}: the message is in the font for code")
        if buttons.first.get_attribute("aria-label") != f"Write: {want}" or not buttons.first.locator(".katex").count():
            problems.append(f"{name}: the button does not show {want!r} like the document")
        if want in page.locator(".cm-lean-diag-msg").first.inner_text():
            problems.append(f"{name}: the suggestion is in the message too")
        if page.evaluate(source) != MISSPELLED:
            problems.append(f"{name}: the text changed before a button was pressed")
        press()
        suite.wait_answer(page)
        if page.evaluate(source) != MISSPELLED.replace("Sinse", "Since"):
            problems.append(f"{name}: the button did not write the sentence:\n{page.evaluate(source)}")
        page.locator(".english-editor .cm-content").focus()
        page.keyboard.press("Control+z")
        suite.wait_answer(page)
        if page.evaluate(source) != MISSPELLED:
            problems.append(f"{name}: undo does not bring the old sentence back")
    return [f"suggestions, {p}" for p in problems]


def announcements(inspection: dict) -> list[str]:
    """The steps that only say what is shown, though Lean has reasons for them."""

    def walk(steps):
        for step in steps or []:
            inside = step.get("children") or []
            if step.get("kind") == "goal" and inside and all(s.get("origin") == "generated" for s in inside):
                yield step
            yield from walk(inside)

    return [
        sentence
        for declaration in inspection.get("declarations", [])
        for step in walk(declaration.get("steps"))
        for sentence in sentences_of({"declarations": [{"steps": [{**step, "children": []}]}]})
    ]


def check_folding(page, lines: list[dict], inspection: dict) -> list[str]:
    """No proof seems to stop at a step that only announces something, and such a step can be closed."""
    announced = set(announcements(inspection))
    closed = [l for l in lines if any(not m["isOpen"] and m["what"].endswith("the explanation") for m in l["marks"])]
    problems = [
        f"a proof that seems to stop\n    in: {shown(l)}" for l in closed if prose_of(l["pieces"]) in announced
    ]
    opened = page.locator('.english-editor .cm-distill-mark[aria-label="Close the explanation"]')
    count = opened.count()
    if count:
        opened.first.click()
        time.sleep(0.3)
        if opened.count() >= count:
            problems.append("a step that is open from the start cannot be closed")
    return problems


READ_TOOLBAR = """() => [...document.querySelectorAll('.toolbar select, .toolbar button, .toolbar-status')]
  .filter((el) => {
    const box = el.getBoundingClientRect();
    const isCut = el.scrollWidth > el.clientWidth + 1 && !(el.title && getComputedStyle(el).textOverflow === 'ellipsis');
    return box.left < 0 || box.right > innerWidth || (isCut && !el.matches('select'));
  }).map((el) => el.textContent.trim())"""


def check_toolbar(page) -> list[str]:
    problems = []
    for view in ["Document", "Split"]:
        page.get_by_role("button", name=view, exact=True).click()
        for width in range(420, 1421, 40):
            page.set_viewport_size({"width": width, "height": 800})
            problems += [f"toolbar, {view} view, {width} px: {name!r} is cut off" for name in page.evaluate(READ_TOOLBAR)]
    return problems


def check_file(page, path: Path, is_quick: bool) -> list[str]:
    page.evaluate("(source) => window.__distill.loadSource(source)", path.read_text())
    show(page, "Document", 1100, "light")
    suite.wait_answer(page)
    inspection = page.evaluate("() => JSON.parse(JSON.stringify(window.__distill.getInspection() ?? {}))")
    folding = check_folding(page, show(page, "Document", 1100, "light"), inspection)
    folding += check_toolbar(page)
    show(page, "Document", 1100, "light")
    unfold(page)
    from_lean = latex_from_lean(page)
    lines = show(page, "Document", 1100, "light")
    problems = folding + check_lines(lines, from_lean)
    stay = [l for l in lines if any(not m["isOpen"] and not m["what"].endswith("the Lean") for m in l["marks"])]
    problems += [f"it stays closed\n    in: {shown(l)}" for l in stay]
    said = sentences_of(inspection)
    problems += [f"out of order\n    in: {text}" for text in out_of_order(lines, said)]
    if not out_of_order(lines[::-1], said):
        problems.append("the check of the order would not notice a page that is upside down")
    source = page.evaluate("() => window.__distill.getHybridSource()")
    on_screen = [shown(l) for l in lines if "theorem-title" in l["kind"]]
    for title in titles(source):
        if not any(seen.startswith(title) or seen.endswith(title) for seen in on_screen):
            problems.append(f"the title {title!r} is not on screen. There is {on_screen}")
    # The same text elsewhere. Only what is new there is a problem of that view.
    known = set(problems)
    for view, width, theme in [("Document", 1100, "dark"), ("Document", 420, "light"), ("Split", 1400, "dark")]:
        there = show(page, view, width, theme)
        where = f"{view} view, {width} px, {theme}"
        problems += [f"{where}: {p}" for p in check_lines(there, from_lean) if p not in known]
        if any(l["left"] < 0 or l["right"] > width for l in there) or page.evaluate(
            "() => document.documentElement.scrollWidth > innerWidth"
        ):
            problems.append(f"{where}: the page is wider than the window")
        here, elsewhere = [shown(l) for l in lines], [shown(l) for l in there]
        if here != elsewhere:
            one, other = next(
                ((a, b) for a, b in zip(here, elsewhere) if a != b),
                (f"{len(here)} lines", f"{len(elsewhere)} lines"),
            )
            problems.append(f"{where}: the text is not the same: {one!r} is {other!r} there")
    show(page, "Document", 1100, "light")
    problems += check_closing(page, from_lean)
    if not is_quick:
        problems += check_hovers(page) + check_goals(page)
    problems = list(dict.fromkeys(problems))
    print(f"{path.name}: {len(lines)} lines, {len(problems)} problems", flush=True)
    return [f"{path.name}: {problem}" for problem in problems]


def main() -> int:
    is_quick = "--quick" in sys.argv
    names = [a for a in sys.argv[1:] if not a.startswith("--")]
    known = [p for p in ROOT.glob("**/*.lean") if ".lake" not in p.parts] if names else []
    files = [] if names else sorted(GALLERY.glob("*.lean"))
    for name in names:
        # A path, or the end of one that no other file has
        found = [p for p in known if p == Path(name).resolve()] or [p for p in known if str(p).endswith(f"/{name}")]
        if len(found) != 1:
            sys.exit(f"{len(found) or 'No'} files in this repository are {name}.")
        files += found
    problems = []
    with running_servers("display") as url, suite.sync_playwright() as p:
        browser = suite.launch_browser(p)
        # Tall enough for all of a file, since the editor only draws what is in view.
        page = browser.new_page(viewport={"width": 1100, "height": 12000})
        page.goto(url, wait_until="networkidle")
        suite.wait_answer(page)
        for file in files:
            problems += check_file(page, file, is_quick)
        problems += check_suggestions(page)
        browser.close()
    print("\n".join(problems))
    print("PASS" if not problems else f"FAIL: {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
