/**
 * Maps a glyph inside a rendered KaTeX formula back to the symbol or variable it shows.
 *
 * Lean reports what each symbol means; KaTeX only leaves anonymous spans behind. Rendering every
 * active notation once gives the text it appears as, which is then matched under the pointer.
 */
import { getActiveNotations, getNotationRegistryVersion } from './notationRegistry.ts';
import { typeset } from './typeset.ts';

const SUBSCRIPTS = '₀₁₂₃₄₅₆₇₈₉';

/** Signs that a formula shows as another character than the one that is typed. */
const TYPESET_AS: Record<string, string> = { '*': '⋅', '-': '−' };

/** Text as KaTeX shows it: subscripts become plain digits and invisible characters disappear. */
export function displayedText(text: string): string {
	return text
		.replace(/[\s\u200b\u2061_]/g, '')
		.replace(/[₀-₉]/g, (c) => String(SUBSCRIPTS.indexOf(c)))
		.replace(/'/g, '′');
}

function renderedText(latex: string): string {
	const span = document.createElement('span');
	typeset(latex, span, { output: 'html' });
	return displayedText(span.textContent ?? '');
}

let glyphs = new Map<string, string>();
let glyphsVersion = -1;

/** Rendered text of each active notation, e.g. `⇒` for the Lean symbol `→`. */
function notationGlyphs(): Map<string, string> {
	if (glyphsVersion === getNotationRegistryVersion()) return glyphs;
	glyphs = new Map();
	glyphsVersion = getNotationRegistryVersion();
	for (const n of getActiveNotations()) {
		const text = renderedText(n.latex.replace(/#\d/g, ''));
		if (text && n.symbol && !glyphs.has(text)) glyphs.set(text, n.symbol);
	}
	return glyphs;
}

/**
 * The symbol or variable shown at `target`, with the element that displays all of it. A name can
 * span several elements (`x₁`), so the longest match among the enclosing elements wins.
 */
export function symbolAtGlyph(
	target: Element,
	variables: Iterable<string>
): { symbol: string; element: Element } | null {
	const known = new Map(notationGlyphs());
	for (const name of variables) known.set(TYPESET_AS[name] ?? displayedText(name), name);
	const root = target.closest('.katex-html');
	const matches: Array<{ symbol: string; element: Element }> = [];
	for (let el: Element | null = target; el && el !== root; el = el.parentElement) {
		const symbol = known.get(displayedText(el.textContent ?? ''));
		if (symbol && symbol !== matches.at(-1)?.symbol) matches.push({ symbol, element: el });
	}
	return matches.at(-1) ?? null;
}

/** The symbol or variable written at `offset` in source text (a formula being edited). */
export function symbolInText(
	text: string,
	offset: number,
	variables: Iterable<string>
): { symbol: string; from: number; to: number } | null {
	const symbols = [...getActiveNotations().map((n) => n.symbol), ...variables]
		.filter((s) => s.length > 0)
		.sort((a, b) => b.length - a.length);
	const isWordChar = (c: string | undefined) => c !== undefined && /[\p{L}\p{N}_'₀-₉]/u.test(c);
	for (const symbol of symbols) {
		for (let from = Math.max(0, offset - symbol.length); from <= offset; from++) {
			const to = from + symbol.length;
			if (offset >= to || !text.startsWith(symbol, from)) continue;
			const partOfWord =
				(isWordChar(symbol[0]) && isWordChar(text[from - 1])) ||
				(isWordChar(symbol.at(-1)) && isWordChar(text[to]));
			if (!partOfWord) return { symbol, from, to };
		}
	}
	return null;
}
