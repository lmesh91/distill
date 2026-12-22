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

/** Store Lean-reported math spans for the current document so live preview avoids heuristic parsing. */
export function setActiveMathSpans(
	spans: MathSpan[] | null | undefined,
	symbolAtoms: AtomInfo[] = []
): void {
	activeSymbolAtoms = symbolAtoms;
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

/**
 * Simple 1-to-1 symbol-to-LaTeX fallback for offline/pre-RPC snippets.
 * Template and structural expression formatting (`#1`/`#2`, precedence) is performed
 * in Lean (`Distill.Core.exprToLatex`) and returned via `DocumentInspection.mathSpans`.
 */
export function unicodeToLatex(expr: string, entries: NotationEntry[] = activeNotations): string {
	let out = expr.replace(/(?<!\\)\{/g, '\\{').replace(/(?<!\\)\}/g, '\\}');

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
		out = out.replace(re, (m, cmd?: string) => (cmd ? m : ` ${entry.latex} `));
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

	return out
		.replace(/\s+/g, ' ')
		.replace(/(\\mathrm\{[^{}]+\}) (?=\\mathrm\{|[A-Za-z])/g, '$1\\,')
		.replaceAll('\\{ ', '\\{')
		.replaceAll(' \\}', '\\}')
		.trim();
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

/**
 * The formulas of `lineText` if it is part of what Lean said, which marks every formula. Returns
 * null if the line says something else, as it does while it is being edited.
 */
function spansFromRichText(
	lineText: string,
	richText: TextPart[]
): Array<{ from: number; to: number; raw: string }> | null {
	let said = '';
	const formulas: Array<{ from: number; to: number; raw: string }> = [];
	const walk = (parts: TextPart[]) => {
		for (const part of parts) {
			if (part.kind === 'atom') {
				walk(part.children);
				continue;
			}
			if (part.kind === 'math' && part.text)
				formulas.push({ from: said.length, to: said.length + part.text.length, raw: part.text });
			said += part.text;
		}
	};
	walk(richText);
	const line = lineText.trim();
	const start = line ? said.indexOf(line) : -1;
	if (start < 0 || said.indexOf(line, start + 1) >= 0) return null;
	const end = start + line.length;
	const isCut = formulas.some(
		(f) => (f.from < start && start < f.to) || (f.from < end && end < f.to)
	);
	if (isCut || /\S/.test(said[start - 1] ?? ' ')) return null;
	const shift = lineText.indexOf(line) - start;
	return formulas
		.filter((f) => f.from >= start && f.to <= end)
		.map((f) => ({ from: f.from + shift, to: f.to + shift, raw: f.raw }));
}

function collectRichTextMathStrings(parts: TextPart[], out: string[]) {
	for (const p of parts) {
		if (p.kind === 'math' && p.text.trim()) {
			out.push(p.text.trim());
		} else if (p.kind === 'atom') {
			collectRichTextMathStrings(p.children, out);
		}
	}
}

/** Return all active Lean-reported math spans intersecting a 1-based source line. */
export function getMathSpansForLine(
	line1Based: number,
	lineText: string,
	hybridLine1Based?: number,
	richText?: TextPart[]
): Array<{ from: number; to: number; raw: string; latex?: string }> {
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
	const verified: Array<{ from: number; to: number; raw: string; latex?: string }> = [];
	const isFree = (from: number, to: number) => !verified.some((v) => v.from < to && from < v.to);
	/** Claim the first free occurrence of `raw` at or after `start`, returning where it ends. */
	const claim = (raw: string, latex?: string, start = 0): number | null => {
		let from = findBoundedIndex(lineText, raw, start);
		while (from >= 0 && !isFree(from, from + raw.length))
			from = findBoundedIndex(lineText, raw, from + raw.length);
		if (from < 0) return null;
		verified.push({ from, to: from + raw.length, raw, latex });
		return from + raw.length;
	};

	/** Lean's LaTeX for a formula, or for the parts of it that Lean reported by themselves. */
	const latexOf = (f: { from: number; to: number; raw: string }): string | undefined => {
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
			out.push(unicodeToLatex(lineText.slice(at, sp.startCol)), sp.latex);
			at = sp.endCol;
		}
		out.push(unicodeToLatex(lineText.slice(at, f.to)));
		return out.filter(Boolean).join(' ');
	};

	const said = richText ? spansFromRichText(lineText, richText) : null;
	if (said) {
		return said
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
	const mathStrs: string[] = [];
	if (richText) collectRichTextMathStrings(richText, mathStrs);
	mathStrs.sort((a, b) => b.length - a.length);
	for (const raw of mathStrs)
		if (!isPlaceholder(raw)) claim(raw, usable.find((sp) => sp.raw === raw)?.latex);
	// Spans that shifted because the line is being edited.
	let searchFrom = 0;
	for (const sp of moved) searchFrom = claim(sp.raw, sp.latex, searchFrom) ?? searchFrom;

	// Live fallback for unfinished or newly typed math not yet covered by Lean's mathSpans
	for (const sp of findMathSpans(lineText)) {
		if (!isPlaceholder(sp.raw) && isFree(sp.from, sp.to)) verified.push(sp);
	}
	verified.sort((a, b) => a.from - b.from);
	return verified;
}
