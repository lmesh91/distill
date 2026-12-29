/**
 * Thin frontend bridge for Lean-provided math spans and notation metadata.
 *
 * Math span positions (`mathSpans`) and elaborated LaTeX (`exprToLatex`, including
 * `#1`/`#2` templates and precedence parenthesization) are computed authoritatively
 * in Lean (`Distill.inspect`). This module stores those spans for CodeMirror live
 * preview and retains only a minimal simple-symbol fallback for offline/pre-RPC
 * rendering and reverse `latexToUnicode` conversion.
 */

import type { AtomInfo, TextPart } from '../lean/client.ts';
import type { Segment } from '../richText/parse.ts';

export type NotationEntry = {
	declName: string;
	symbol: string;
	latex: string;
	fixity: string;
	precedence: number;
	headConst?: string | null;
	isTemplate?: boolean;
};

export type MathSpan = {
	startLine: number;
	startCol: number;
	endLine: number;
	endCol: number;
	raw: string;
	latex: string;
	/** Symbols and variables in the formula, as indices into the inspection's `symbolAtoms`. */
	symbols?: Array<{ symbol: string; atom: number }>;
};

/** Words that the author wrote for a concept, with the index of its explanation in `symbolAtoms`. */
export type WordSpan = {
	line: number;
	startCol: number;
	endCol: number;
	raw: string;
	atom: number;
};

/** A formula in a line of text, at the columns `from` to `to`. */
export type LineFormula = { from: number; to: number; raw: string; latex?: string };

/** Words in a line of text that can be explained. */
export type LineWords = { from: number; to: number; atom: AtomInfo };

/**
 * Minimal bootstrap entries used ONLY before the first `Distill.inspect` RPC response
 * arrives from Lean. Replaced wholesale as soon as `setActiveNotations` is called.
 */
const BOOTSTRAP_NOTATIONS: NotationEntry[] = [
	{ declName: 'Membership.mem', symbol: '∈', latex: '\\in', fixity: 'infix', precedence: 50 },
	{ declName: 'NotMem', symbol: '∉', latex: '\\notin', fixity: 'infix', precedence: 50 },
	{
		declName: 'HasSubset.Subset',
		symbol: '⊆',
		latex: '\\subseteq',
		fixity: 'infix',
		precedence: 50
	},
	{ declName: 'Inter.inter', symbol: '∩', latex: '\\cap', fixity: 'infix', precedence: 70 },
	{ declName: 'Union.union', symbol: '∪', latex: '\\cup', fixity: 'infix', precedence: 65 },
	{
		declName: 'EmptyCollection.emptyCollection',
		symbol: '∅',
		latex: '\\emptyset',
		fixity: 'constant',
		precedence: 100
	},
	{ declName: 'SDiff.sdiff', symbol: '\\', latex: '\\setminus', fixity: 'infix', precedence: 70 },
	{ declName: 'SDiff.sdiff', symbol: '∖', latex: '\\setminus', fixity: 'infix', precedence: 70 },
	{ declName: 'Forall', symbol: '∀', latex: '\\forall', fixity: 'prefix', precedence: 10 },
	{ declName: 'Exists', symbol: '∃', latex: '\\exists', fixity: 'prefix', precedence: 10 },
	{ declName: 'Imp', symbol: '→', latex: '\\Rightarrow', fixity: 'infix', precedence: 25 },
	{ declName: 'Iff', symbol: '↔', latex: '\\iff', fixity: 'infix', precedence: 20 },
	{ declName: 'And', symbol: '∧', latex: '\\land', fixity: 'infix', precedence: 35 },
	{ declName: 'Or', symbol: '∨', latex: '\\lor', fixity: 'infix', precedence: 30 },
	{ declName: 'Not', symbol: '¬', latex: '\\neg', fixity: 'prefix', precedence: 40 },
	{ declName: 'Ne', symbol: '≠', latex: '\\neq', fixity: 'infix', precedence: 50 },
	{ declName: 'LE.le', symbol: '≤', latex: '\\le', fixity: 'infix', precedence: 50 },
	{ declName: 'GE.ge', symbol: '≥', latex: '\\ge', fixity: 'infix', precedence: 50 },
	{ declName: 'Prod', symbol: '×', latex: '\\times', fixity: 'infix', precedence: 35 },
	{ declName: 'Function.comp', symbol: '∘', latex: '\\circ', fixity: 'infix', precedence: 90 }
];

let activeNotations: NotationEntry[] = BOOTSTRAP_NOTATIONS;
let activeMathSpansByLine = new Map<number, MathSpan[]>();
let activeWordSpans: WordSpan[] = [];
let activeSymbolAtoms: AtomInfo[] = [];
let hasLeanInspection = false;
let registryVersion = 0;

function escapeRegex(s: string): string {
	return s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

/** Replace the active notation table used by LaTeX/math rendering and bump the registry version. */
export function setActiveNotations(entries: NotationEntry[] | null | undefined): void {
	if (!entries || entries.length === 0) return;
	activeNotations = entries;
	registryVersion++;
}

/** Store the formulas and the words of concepts that Lean found in the source. */
export function setActiveMathSpans(
	spans: MathSpan[] | null | undefined,
	symbolAtoms: AtomInfo[] = [],
	wordSpans: WordSpan[] = []
): void {
	activeSymbolAtoms = symbolAtoms;
	activeWordSpans = wordSpans;
	const next = new Map<number, MathSpan[]>();
	if (spans !== null && spans !== undefined) {
		hasLeanInspection = true;
	}
	if (spans) {
		for (const sp of spans) {
			if (sp.startLine !== sp.endLine || sp.endCol <= sp.startCol) continue;
			// Lean `MathSpan.startLine` is 0-based; index by 1-based line number for `getMathSpansForLine`.
			const line1 = sp.startLine + 1;
			const list = next.get(line1) ?? [];
			list.push(sp);
			next.set(line1, list);
		}
		for (const list of next.values()) {
			list.sort((a, b) => a.startCol - b.startCol);
		}
	}
	activeMathSpansByLine = next;
	registryVersion++;
}

export const getActiveNotations = (): NotationEntry[] => activeNotations;

/**
 * What each symbol and variable means at a 1-based line, looking no further than its own
 * declaration (`firstLine`..`lastLine`). Nearer lines win, so a rebound name is explained correctly.
 */
export function symbolMeanings(
	line: number,
	firstLine: number,
	lastLine: number
): Map<string, AtomInfo> {
	const meanings = new Map<string, AtomInfo>();
	const reach = Math.max(line - firstLine, lastLine - line, 0);
	for (let d = 0; d <= reach; d++) {
		for (const l of d === 0 ? [line] : [line - d, line + d]) {
			if (l < firstLine || l > lastLine) continue;
			for (const span of activeMathSpansByLine.get(l) ?? []) {
				for (const { symbol, atom } of span.symbols ?? []) {
					const info = activeSymbolAtoms[atom];
					if (info && !meanings.has(symbol)) meanings.set(symbol, info);
				}
			}
		}
	}
	return meanings;
}

/** Monotonic counter incremented whenever active notations or math spans change. */
export function getNotationRegistryVersion(): number {
	return registryVersion;
}

/** `2 ^ (k + 1)` with all of `k + 1` raised, and not only its first parenthesis. */
function withPowers(formula: string): string {
	const start = formula.search(/\^\s*\(/);
	if (start < 0) return formula;
	const open = formula.indexOf('(', start);
	let depth = 0;
	for (let i = open; i < formula.length; i++) {
		if (formula[i] === '(') depth++;
		else if (formula[i] === ')' && --depth === 0) {
			const inside = withPowers(formula.slice(open + 1, i).trim());
			const rest = formula.slice(i + 1);
			// `2 ^ (k + 1) ^ 2` is a power of a power, and TeX wants to know of what.
			if (/^\s*['^]/.test(rest)) return formula;
			return `${formula.slice(0, start)}^{${inside}}${withPowers(rest)}`;
		}
	}
	return formula;
}

/**
 * Simple 1-to-1 symbol-to-LaTeX fallback for offline/pre-RPC snippets.
 * Template and structural expression formatting (`#1`/`#2`, precedence) is performed
 * in Lean (`Distill.Core.exprToLatex`) and returned via `DocumentInspection.mathSpans`.
 */
export function unicodeToLatex(expr: string, entries: NotationEntry[] = activeNotations): string {
	let out = expr.replace(/(?<!\\)\{/g, '\\{').replace(/(?<!\\)\}/g, '\\}');
	// `a ≡ b (mod n)`
	out = out.replace(/\(mod\s+((?:[^()]|\([^()]*\))+)\)/g, '\\pmod{$1}');

	// Handle template entries (#1 / #2) for custom infix/prefix notations (e.g. `a ⊞ b` -> `a \boxplus b`)
	for (const entry of entries) {
		if (
			!entry.symbol ||
			!(entry.isTemplate || entry.latex.includes('#1') || entry.latex.includes('#2'))
		)
			continue;
		if (entry.latex.includes('#1') && entry.latex.includes('#2')) {
			const symPat = escapeRegex(entry.symbol);
			const re = new RegExp(
				`([A-Za-z0-9_.'\\\\]+|\\([^()]+\\))\\s*${symPat}\\s*([A-Za-z0-9_.'\\\\]+|\\([^()]+\\))`,
				'g'
			);
			out = out.replace(re, (_m, a: string, b: string) =>
				entry.latex.replace('#1', a).replace('#2', b)
			);
		}
	}

	const simpleEntries = entries
		.filter((e) => e.symbol && !(e.isTemplate || e.latex.includes('#1') || e.latex.includes('#2')))
		.sort((a, b) => b.symbol.length - a.symbol.length);

	const backslashEntry = simpleEntries.find((e) => e.symbol === '\\');
	if (backslashEntry) {
		out = out.replace(/(?<=\S)\s+\\\s+(?=\S)/g, () => ` ${backslashEntry.latex} `);
	}

	for (const entry of simpleEntries) {
		if (entry.symbol === '\\') continue;
		const isWord = /^[A-Za-z0-9_]+$/.test(entry.symbol);
		const pat = isWord ? `\\b${escapeRegex(entry.symbol)}\\b` : escapeRegex(entry.symbol);
		const re = new RegExp(`(\\\\[A-Za-z]+)|${pat}`, 'g');
		// Before Lean has read it, `Nat → Nat` and `P → Q` look the same, and `\to` is right for both.
		const latex = entry.symbol === '→' ? '\\to' : entry.latex;
		out = out.replace(re, (m, cmd?: string) => (cmd ? m : ` ${latex} `));
	}

	// Preserve type-directed \to vs \Rightarrow; normalize \leftrightarrow to \iff
	out = out.replace(/\\leftrightarrow\b/g, '\\iff');

	// Mathlib-style subscripts (A1 -> A_{1}, x_1 -> x_{1}) and multi-char identifiers in \mathrm{...}
	out = out.replace(
		/(\\[A-Za-z]+)|\b([A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*)\b/g,
		(m, cmd?: string, ident?: string) => {
			if (cmd || !ident) return m;
			if (ident.length <= 1) return ident;
			const subMatch = ident.match(/^([A-Za-z])_?([0-9]+)('*)$/);
			if (subMatch) return `${subMatch[1]}_{${subMatch[2]}}${subMatch[3]}`;
			return `\\mathrm{${ident.replace(/_/g, '\\_')}}`;
		}
	);

	return (
		withPowers(out)
			.replace(/\s+/g, ' ')
			// The bar in a set, and the one that says "divides"
			.replace(/ \| /g, ' \\mid ')
			.replace(/(\\mathrm\{[^{}]+\}) (?=\\mathrm\{|[A-Za-z])/g, '$1\\,')
			.replaceAll('\\{ ', '\\{')
			.replaceAll(' \\}', '\\}')
			.trim()
	);
}

/**
 * Convert LaTeX commands back to registered Unicode symbols using the active notation registry.
 */
export function latexToUnicode(src: string, entries: NotationEntry[] = activeNotations): string {
	let out = src;
	const simpleEntries = entries
		.filter((e) => e.symbol && e.latex.startsWith('\\') && !e.isTemplate)
		.sort((a, b) => b.latex.length - a.latex.length);

	for (const entry of simpleEntries) {
		const bnd = /[A-Za-z0-9_]$/.test(entry.latex) ? '\\b' : '';
		const re = new RegExp(`${escapeRegex(entry.latex)}${bnd}`, 'g');
		out = out.replace(re, () => entry.symbol);
	}
	return out
		.replace(/\\alpha\b/g, 'α')
		.replace(/\\beta\b/g, 'β')
		.replace(/\\gamma\b/g, 'γ')
		.replace(/\\langle\b/g, '⟨')
		.replace(/\\rangle\b/g, '⟩')
		.replace(/\\\{/g, '{')
		.replace(/\\\}/g, '}')
		.replace(/\s+/g, ' ')
		.trim();
}

/**
 * What stands between the parts of a formula that Lean has read, as in `{n ∈ ℤ | n is even and n > 0}`. Words of two letters or more
 * are English there, and so is "a" before one. Any other letter can be a variable that Lean has not read yet, and names with a dot or a
 * digit are not words.
 */
function betweenParts(text: string): string {
	const word = String.raw`(?<![\w.'\\])(?:a(?=\s+[A-Za-z]{2})|[A-Za-z]{2,}(?![\w.'(]))`;
	return text
		.split(new RegExp(String.raw`(\s*${word}(?:\s+${word})*\s*)`))
		.map((piece, i) =>
			i % 2 === 1 ? `\\text{${piece.replace(/\s+/g, ' ')}}` : unicodeToLatex(piece)
		)
		.filter(Boolean)
		.join(' ');
}

/**
 * Whether the letter at `from` is the word "a", as in "form a triple": after a word that asks for one, and before one that could be its noun. In
 * "a is even", "that a divides b" and "a times b" it is a letter.
 */
function isArticle(text: string, from: number, raw: string): boolean {
	if (raw !== 'a' && raw !== 'A') return false;
	const next = /^\s+([A-Za-z]{2,})/.exec(text.slice(from + 1))?.[1];
	const before = /([A-Za-z]+)\s+$/.exec(text.slice(0, from))?.[1];
	const asks = 'form forms is be are called as has have define choose such'.split(' ');
	return (
		next !== undefined &&
		before !== undefined &&
		asks.includes(before) &&
		!`${PROSE_WORDS} plus minus times over divides divided does equals`.split(' ').includes(next)
	);
}

/** English words that join formulas, and so are never part of one. */
const PROSE_WORDS =
	'for every all any some each there exists such that if then and or not iff is are be since because thus so hence therefore by we have let suppose assume case holds';

/**
 * Minimal offline/pre-RPC fallback matching only spans containing registered non-ASCII
 * math symbols or set difference (`\`). No ASCII prose heuristics; live editor spans
 * come from Lean via `getMathSpansForLine`.
 */
export function findMathSpans(
	text: string,
	entries: NotationEntry[] = activeNotations
): Array<{ from: number; to: number; raw: string; latex?: string }> {
	// Never math-render inside quoted notation/LaTeX declarations
	if (/^\s*(?:prefix\s+|postfix\s+)?(?:notation|symbol|LaTeX)\s+"/.test(text)) return [];

	const infixSyms: string[] = [
		'=',
		'≠',
		'∈',
		'∉',
		'⊆',
		'⊂',
		'⊊',
		'∩',
		'∪',
		'≤',
		'≥',
		'∧',
		'∨',
		'→',
		'↔'
	];
	const constSyms: string[] = [];
	const prefixSyms: string[] = [];
	for (const e of entries) {
		if (!e.symbol) continue;
		if (e.fixity === 'constant') constSyms.push(e.symbol);
		else if (e.fixity === 'prefix' && !/^[A-Za-z0-9_]+$/.test(e.symbol)) prefixSyms.push(e.symbol);
		else if (!/^[A-Za-z0-9_]+$/.test(e.symbol) && !infixSyms.includes(e.symbol))
			infixSyms.push(e.symbol);
	}
	if (infixSyms.length === 0 && constSyms.length === 0) return [];

	const opAlt = infixSyms
		.sort((a, b) => b.length - a.length)
		.map(escapeRegex)
		.join('|');
	const constAlt = constSyms
		.sort((a, b) => b.length - a.length)
		.map(escapeRegex)
		.join('|');
	const prefAlt = prefixSyms
		.sort((a, b) => b.length - a.length)
		.map(escapeRegex)
		.join('|');
	const name = `(?<![A-Za-z0-9_'₀-₉])(?!(?:${PROSE_WORDS.replaceAll(' ', '|')})(?![A-Za-z0-9_'₀-₉]))[A-Za-z0-9_'₀-₉]+(?:\\.[A-Za-z0-9_'₀-₉]+)*`;
	const baseAtom = constAlt ? `(?:\\{[^{}]*\\}|${constAlt}|${name})` : `(?:\\{[^{}]*\\}|${name})`;
	const prefPrefix = prefAlt ? `(?:(?:${prefAlt})\\s*)?` : '';
	// Support 1 level of parenthesized subexpressions like `A ∩ (A ∪ B) = A` or `(A ∩ B) ∪ (A ∩ C)`
	const parenAtom = `\\(${prefPrefix}${baseAtom}(?:\\s*(?:${opAlt})\\s*${prefPrefix}${baseAtom})*\\)`;
	const atom = `${prefPrefix}(?:${parenAtom}|${baseAtom})`;
	const parts: string[] = [];
	if (opAlt) parts.push(`${atom}(?:\\s*(?:${opAlt})\\s*${atom})+`);
	if (constAlt) parts.push(constAlt);

	const re = new RegExp(parts.join('|'), 'gi');
	const spans: Array<{ from: number; to: number; raw: string; latex?: string }> = [];
	let m: RegExpExecArray | null;
	while ((m = re.exec(text)) !== null) {
		const raw = m[0].trim();
		if (!raw) continue;
		const lead = m[0].length - m[0].trimStart().length;
		const from = m.index + lead;
		const to = from + raw.length;
		// Skip matches inside double-quoted string literals
		const quotesBefore = (text.slice(0, from).match(/"/g) ?? []).length;
		if (quotesBefore % 2 === 1) continue;
		spans.push({ from, to, raw });
	}
	return spans;
}

/**
 * Return math spans for a 1-based editor line.
 * `findMathSpans` is ONLY used before the first Lean inspection arrives; once Lean
 * `mathSpans` exist, Lean is the sole authoritative source for math rendering.
 */
function findBoundedIndex(text: string, needle: string, start: number): number {
	const needL = /^[A-Za-z0-9_₀-₉]/.test(needle);
	const needR = /[A-Za-z0-9_₀-₉]$/.test(needle);
	let pos = start;
	while (pos <= text.length - needle.length) {
		const idx = text.indexOf(needle, pos);
		if (idx < 0) return -1;
		const okL = !needL || idx === 0 || !/[A-Za-z0-9_'₀-₉]/.test(text[idx - 1]);
		const okR =
			!needR ||
			idx + needle.length >= text.length ||
			!/[A-Za-z0-9_'₀-₉]/.test(text[idx + needle.length]);
		if (okL && okR) return idx;
		pos = idx + 1;
	}
	return -1;
}

/** What Lean said as plain text, with the places of its formulas and explained words. */
function layOut(richText: TextPart[]): {
	said: string;
	formulas: LineFormula[];
	words: LineWords[];
} {
	let said = '';
	const formulas: LineFormula[] = [];
	const words: LineWords[] = [];
	const walk = (parts: TextPart[]) => {
		for (const part of parts) {
			const from = said.length;
			if (part.kind === 'atom') {
				walk(part.children);
				words.push({ from, to: said.length, atom: part.atom });
				continue;
			}
			said += part.text;
			if (part.kind === 'math' && part.text)
				formulas.push({ from, to: said.length, raw: part.text, latex: part.latex ?? undefined });
		}
	};
	walk(richText);
	return { said, formulas, words };
}

/** What lies between `start` and `end`, moved by `shift`. */
const between = <T extends { from: number; to: number }>(
	found: T[],
	start: number,
	end: number,
	shift: number
): T[] =>
	found
		.filter((f) => f.from >= start && f.to <= end)
		.map((f) => ({ ...f, from: f.from + shift, to: f.to + shift }));

/** Where `part` is in `whole`, if it is there once and not in the middle of a word or formula. */
function onlyIndexOf(whole: string, part: string): number {
	const at = part ? whole.indexOf(part) : -1;
	const isOnly = at >= 0 && whole.indexOf(part, at + 1) < 0;
	return isOnly && !/\S/.test(whole[at - 1] ?? ' ') ? at : -1;
}

/**
 * The formulas and the explained words of `lineText` if it is part of what Lean said, which marks
 * them all. Returns null if the line says something else, as it does while it is being edited.
 */
function locateInRichText(
	lineText: string,
	richText: TextPart[]
): { formulas: LineFormula[]; words: LineWords[] } | null {
	const { said, formulas, words } = layOut(richText);
	const line = lineText.trim();
	const start = onlyIndexOf(said, line);
	if (start < 0) return null;
	const end = start + line.length;
	const isCut = formulas.some(
		(f) => (f.from < start && start < f.to) || (f.from < end && end < f.to)
	);
	if (isCut) return null;
	const shift = lineText.indexOf(line) - start;
	return {
		formulas: between(formulas, start, end, shift),
		words: between(words, start, end, shift)
	};
}

/** The explained words of a line on which the author put several steps, one after the other. */
function wordsOfSteps(lineText: string, richText: TextPart[]): LineWords[] {
	const { said, words } = layOut(richText);
	const out: LineWords[] = [];
	let start = 0;
	for (const step of said.split('\n')) {
		const at = onlyIndexOf(lineText, step);
		if (at >= 0) out.push(...between(words, start, start + step.length, at - start));
		start += step.length + 1;
	}
	return out;
}

/**
 * The words of a line that name a definition or a theorem. Lean says where they are: in the source
 * for what the author wrote (`hybridLine1Based`, if the line is there), and in `richText` for what
 * Lean wrote.
 */
export function getWordsForLine(
	lineText: string,
	hybridLine1Based: number | undefined,
	richText?: TextPart[]
): LineWords[] {
	const out: LineWords[] = activeWordSpans
		.filter(
			(w) =>
				w.line + 1 === hybridLine1Based &&
				activeSymbolAtoms[w.atom] &&
				lineText.slice(w.startCol, w.endCol) === w.raw
		)
		.map((w) => ({ from: w.startCol, to: w.endCol, atom: activeSymbolAtoms[w.atom] }));
	const said =
		richText && (locateInRichText(lineText, richText)?.words ?? wordsOfSteps(lineText, richText));
	for (const w of said ?? []) {
		if (w.atom.kind === 'variable' || w.atom.kind === 'hypothesis') continue;
		if (!out.some((o) => o.from < w.to && w.from < o.to)) out.push(w);
	}
	return out.sort((a, b) => a.from - b.from);
}

/** Every formula of `parts`, with Lean's LaTeX if it sent some. */
function formulasIn(parts: TextPart[]): Array<{ raw: string; latex?: string }> {
	return parts.flatMap((p) => {
		if (p.kind === 'atom') return formulasIn(p.children);
		const raw = p.kind === 'math' ? p.text.trim() : '';
		return p.kind === 'math' && raw ? [{ raw, latex: p.latex ?? undefined }] : [];
	});
}

const SIGN = '[=<>≤≥≠≡∈∉⊆⊊∪∩×+-]';
/** What can stand between two parts of one formula: a sign, with numbers and brackets around it */
const JOINS = new RegExp(String.raw`^[\s\d()]*${SIGN}[\s\d()]*(?:${SIGN}[\s\d()]*)*$`);
/** `->` and `==` are one sign each, and none of these. */
const joins = (text: string) => JOINS.test(text) && !/[=<>+-]{2}/.test(text);
/** The end of a formula after its last part, as in `n = 0 + 1` */
const REST = new RegExp(String.raw`^(?:\)|\s*${SIGN}\s*\d+(?![\w(/^]|[.,]\d))*`);

/** How many brackets stay open, or `NaN` if one closes that was not opened */
function openBrackets(text: string): number {
	let open = 0;
	for (const c of text) {
		if (c === '(') open++;
		if (c === ')' && --open < 0) return Number.NaN;
	}
	return open;
}

/** `next` without what `before` ends with already, which is `shared` in the text. Nothing if it is typeset in two ways. */
export function withoutShared(before: string, next: string, shared: string): string | undefined {
	const said = (text: string) => text.replace(/\\[A-Za-z]+/g, '').replace(/[^\p{L}\p{N}]/gu, '');
	for (let length = Math.min(before.length, next.length); length > 0; length--) {
		const common = next.slice(0, length);
		if (before.endsWith(common) && said(common) === said(shared)) return next.slice(length);
	}
	return undefined;
}

/** The LaTeX of a part inside of a larger formula. `(a + b)` by itself needs no brackets on paper, and in `c - (a + b)` it does. */
function latexInside({ raw, latex = unicodeToLatex(raw) }: LineFormula): string {
	const isBracketed = raw.startsWith('(') && openBrackets(raw.slice(1, -1)) === 0;
	return isBracketed && !(/^\(.*\)$/.test(latex) && openBrackets(latex.slice(1, -1)) === 0)
		? `(${latex})`
		: latex;
}

/**
 * Lean reads `a = b = c` link by link, and in `x, y ∈ A` each letter by itself, so it tells the parts of these formulas and not the whole.
 * Parts with nothing but signs, numbers and brackets between them are one formula.
 */
function joinParts(lineText: string, parts: LineFormula[]): LineFormula[] {
	const out: LineFormula[] = [];
	for (let i = 0; i < parts.length;) {
		let end = i + 1;
		while (end < parts.length && joins(lineText.slice(parts[end - 1].to, parts[end].from))) end++;
		const run = parts.slice(i, end);
		i = end;
		// `4(a + b) = 4a + 4b` begins before its first part.
		const before =
			/(?<![\w.^)])\d*\($/.exec(lineText.slice(out.at(-1)?.to ?? 0, run[0].from))?.[0] ?? '';
		const from = run[0].from - before.length;
		const to = run[run.length - 1].to;
		const rest = REST.exec(lineText.slice(to))![0];
		// A sentence can be in brackets, too.
		const ways = [
			[run[0].from, to + rest.length],
			[from, to + rest.length],
			[run[0].from, to],
			[from, to]
		];
		const way = ways.find(([a, b]) => openBrackets(lineText.slice(a, b)) === 0);
		if (!way || (run.length === 1 && way[0] === run[0].from && way[1] === to)) {
			out.push(...run);
			continue;
		}
		const latex: string[] = [];
		let at = way[0];
		for (const part of run) {
			latex.push(unicodeToLatex(lineText.slice(at, part.from)), latexInside(part));
			at = part.to;
		}
		latex.push(unicodeToLatex(lineText.slice(at, way[1])));
		out.push({
			from: way[0],
			to: way[1],
			raw: lineText.slice(way[0], way[1]),
			latex: latex.filter(Boolean).join(' ')
		});
	}
	return out;
}

/** Return all active Lean-reported math spans intersecting a 1-based source line. */
export function getMathSpansForLine(
	line1Based: number,
	lineText: string,
	hybridLine1Based?: number,
	richText?: TextPart[]
): LineFormula[] {
	if (line1Based < 1 && (hybridLine1Based === undefined || hybridLine1Based < 1)) {
		return [];
	}
	if (!hasLeanInspection) {
		return findMathSpans(lineText).filter((sp) => !/\bsorry(?:Ax)?\b/.test(sp.raw));
	}
	const leanSpans =
		(hybridLine1Based !== undefined ? activeMathSpansByLine.get(hybridLine1Based) : undefined) ??
		activeMathSpansByLine.get(line1Based);

	const isPlaceholder = (text?: string) => /\bsorry(?:Ax)?\b/.test(text ?? '');
	const usable = (leanSpans ?? []).filter(
		(sp) => sp.raw.trim() && !isPlaceholder(sp.raw) && !isPlaceholder(sp.latex)
	);
	const verified: LineFormula[] = [];
	const isFree = (from: number, to: number) => !verified.some((v) => v.from < to && from < v.to);
	/** Claim the first free occurrence of `raw` at or after `start`, returning where it ends. */
	const claim = (raw: string, latex?: string, start = 0): number | null => {
		let from = findBoundedIndex(lineText, raw, start);
		while (from >= 0 && (!isFree(from, from + raw.length) || isArticle(lineText, from, raw)))
			from = findBoundedIndex(lineText, raw, from + raw.length);
		if (from < 0) return null;
		verified.push({ from, to: from + raw.length, raw, latex });
		return from + raw.length;
	};

	/** Lean's LaTeX for a formula, or for the parts of it that Lean reported by themselves. */
	const latexOf = (f: LineFormula): string | undefined => {
		if (f.latex) return f.latex;
		const whole = usable.find((sp) => sp.raw === f.raw);
		if (whole) return whole.latex;
		const parts = usable.filter(
			(sp) =>
				sp.startCol >= f.from &&
				sp.endCol <= f.to &&
				lineText.slice(sp.startCol, sp.endCol) === sp.raw
		);
		if (parts.length === 0) return undefined;
		const out: string[] = [];
		let at = f.from;
		for (const sp of parts) {
			// In `a = b = c`, Lean reads `a = b` and `b = c`.
			if (sp.startCol < at) {
				if (sp.endCol <= at) continue;
				const rest = withoutShared(out.at(-1)!, sp.latex, lineText.slice(sp.startCol, at));
				if (rest === undefined) return unicodeToLatex(f.raw);
				out.push(rest);
			} else out.push(betweenParts(lineText.slice(at, sp.startCol)), sp.latex);
			at = sp.endCol;
		}
		out.push(betweenParts(lineText.slice(at, f.to)));
		return out.filter(Boolean).join(' ');
	};

	const said = richText ? locateInRichText(lineText, richText) : null;
	if (said) {
		return said.formulas
			.filter((f) => f.raw.trim() && !isPlaceholder(f.raw))
			.map((f) => ({ ...f, latex: latexOf(f) }));
	}

	// Spans still at the exact position Lean reported.
	const moved = usable.filter((sp) => {
		if (lineText.slice(sp.startCol, sp.endCol) !== sp.raw) return true;
		if (isFree(sp.startCol, sp.endCol))
			verified.push({ from: sp.startCol, to: sp.endCol, raw: sp.raw, latex: sp.latex });
		return false;
	});
	// Whole formulas from the informalized text, longest first, before any of their variables.
	const formulas = formulasIn(richText ?? []).sort((a, b) => b.raw.length - a.raw.length);
	// Those that have their place already are not looked for again: in "R is a relation and a is an
	// element", only the second "a" is a variable.
	const placed = verified.map((v) => v.raw);
	for (const { raw, latex } of formulas)
		if (placed.includes(raw)) placed.splice(placed.indexOf(raw), 1);
		else if (!isPlaceholder(raw)) claim(raw, latex ?? usable.find((sp) => sp.raw === raw)?.latex);
	// Spans that shifted because the line is being edited.
	let searchFrom = 0;
	for (const sp of moved) searchFrom = claim(sp.raw, sp.latex, searchFrom) ?? searchFrom;

	// Live fallback for unfinished or newly typed math not yet covered by Lean's mathSpans
	for (const sp of findMathSpans(lineText)) {
		if (!isPlaceholder(sp.raw) && isFree(sp.from, sp.to)) verified.push(sp);
	}
	verified.sort((a, b) => a.from - b.from);
	return joinParts(lineText, verified);
}

/** A line as the document shows it: words, and the formulas that Lean or the notation tells apart. */
export function segmentsOfLine(text: string, line1Based: number): Segment[] {
	const out: Segment[] = [];
	let at = 0;
	const words = (to: number) => {
		if (to > at) out.push({ kind: 'text', text: text.slice(at, to) });
	};
	for (const f of getMathSpansForLine(line1Based, text)) {
		words(f.from);
		out.push({ kind: 'math', tex: f.latex ?? unicodeToLatex(f.raw), display: false });
		at = f.to;
	}
	words(text.length);
	return out;
}
