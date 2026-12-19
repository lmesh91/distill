/**
 * Thin frontend bridge for Lean-provided math spans and notation metadata.
 *
 * Math span positions (`mathSpans`) and elaborated LaTeX (`exprToLatex`, including
 * `#1`/`#2` templates and precedence parenthesization) are computed authoritatively
 * in Lean (`Distill.inspect`). This module stores those spans for CodeMirror live
 * preview and retains only a minimal simple-symbol fallback for offline/pre-RPC
 * rendering and reverse `latexToUnicode` conversion.
 */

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
};

/**
 * Minimal bootstrap entries used ONLY before the first `Distill.inspect` RPC response
 * arrives from Lean. Replaced wholesale as soon as `setActiveNotations` is called.
 */
const BOOTSTRAP_NOTATIONS: NotationEntry[] = [
	{ declName: 'Membership.mem', symbol: '∈', latex: '\\in', fixity: 'infix', precedence: 50 },
	{ declName: 'NotMem', symbol: '∉', latex: '\\notin', fixity: 'infix', precedence: 50 },
	{ declName: 'HasSubset.Subset', symbol: '⊆', latex: '\\subseteq', fixity: 'infix', precedence: 50 },
	{ declName: 'Inter.inter', symbol: '∩', latex: '\\cap', fixity: 'infix', precedence: 70 },
	{ declName: 'Union.union', symbol: '∪', latex: '\\cup', fixity: 'infix', precedence: 65 },
	{ declName: 'EmptyCollection.emptyCollection', symbol: '∅', latex: '\\emptyset', fixity: 'constant', precedence: 100 },
	{ declName: 'SDiff.sdiff', symbol: '\\', latex: '\\setminus', fixity: 'infix', precedence: 70 },
	{ declName: 'SDiff.sdiff', symbol: '∖', latex: '\\setminus', fixity: 'infix', precedence: 70 },
	{ declName: 'Forall', symbol: '∀', latex: '\\forall', fixity: 'prefix', precedence: 10 },
	{ declName: 'Exists', symbol: '∃', latex: '\\exists', fixity: 'prefix', precedence: 10 },
	{ declName: 'Imp', symbol: '→', latex: '\\to', fixity: 'infix', precedence: 25 },
	{ declName: 'Iff', symbol: '↔', latex: '\\leftrightarrow', fixity: 'infix', precedence: 20 },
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
let registryVersion = 0;

function escapeRegex(s: string): string {
	return s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

export function setActiveNotations(entries: NotationEntry[] | null | undefined): void {
	if (!entries || entries.length === 0) return;
	activeNotations = entries;
	registryVersion++;
}

export function setActiveMathSpans(spans: MathSpan[] | null | undefined): void {
	const next = new Map<number, MathSpan[]>();
	if (spans) {
		for (const sp of spans) {
			if (sp.startLine !== sp.endLine || sp.endCol <= sp.startCol) continue;
			const list = next.get(sp.startLine) ?? [];
			list.push(sp);
			next.set(sp.startLine, list);
		}
		for (const list of next.values()) {
			list.sort((a, b) => a.startCol - b.startCol);
		}
	}
	activeMathSpansByLine = next;
	registryVersion++;
}

export function getActiveNotations(): NotationEntry[] {
	return activeNotations;
}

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

	return out
		.replace(/\\\{\s+/g, '\\{')
		.replace(/\s+\\\}/g, '\\}')
		.replace(/\s+/g, ' ')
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

/**
 * Minimal offline/pre-RPC fallback matching only spans containing registered non-ASCII
 * math symbols or set difference (`\`). No ASCII prose heuristics; live editor spans
 * come from Lean via `getMathSpansForLine`.
 */
export function findMathSpans(
	text: string,
	entries: NotationEntry[] = activeNotations
): Array<{ from: number; to: number; raw: string; latex?: string }> {
	const infixSyms: string[] = [];
	const constSyms: string[] = [];
	for (const e of entries) {
		if (!e.symbol) continue;
		if (e.fixity === 'constant') constSyms.push(e.symbol);
		else if (!/^[A-Za-z0-9_]+$/.test(e.symbol)) infixSyms.push(e.symbol);
	}
	if (infixSyms.length === 0 && constSyms.length === 0) return [];

	const opAlt = infixSyms.sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const constAlt = constSyms.sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const atom = constAlt
		? `(?:\\{[^{}]*\\}|${constAlt}|[A-Za-z0-9_']+)`
		: `(?:\\{[^{}]*\\}|[A-Za-z0-9_']+)`;
	const parts: string[] = [];
	if (opAlt) parts.push(`${atom}(?:\\s*(?:${opAlt})\\s*${atom})+`);
	if (constAlt) parts.push(constAlt);

	const re = new RegExp(parts.join('|'), 'g');
	const spans: Array<{ from: number; to: number; raw: string; latex?: string }> = [];
	let m: RegExpExecArray | null;
	while ((m = re.exec(text)) !== null) {
		const raw = m[0].trim();
		if (!raw) continue;
		const lead = m[0].length - m[0].trimStart().length;
		spans.push({ from: m.index + lead, to: m.index + lead + raw.length, raw });
	}
	return spans;
}

/**
 * Return math spans for a 1-based editor line, preferring Lean-provided `mathSpans`
 * (with elaborated `latex`) and falling back to `findMathSpans` only when no live
 * Lean spans match the line's current text.
 */
export function getMathSpansForLine(
	line1Based: number,
	lineText: string
): Array<{ from: number; to: number; raw: string; latex?: string }> {
	const leanSpans = activeMathSpansByLine.get(line1Based);
	if (leanSpans && leanSpans.length > 0) {
		const verified: Array<{ from: number; to: number; raw: string; latex?: string }> = [];
		for (const sp of leanSpans) {
			if (
				sp.startCol >= 0 &&
				sp.endCol <= lineText.length &&
				lineText.slice(sp.startCol, sp.endCol) === sp.raw
			) {
				verified.push({ from: sp.startCol, to: sp.endCol, raw: sp.raw, latex: sp.latex });
			}
		}
		if (verified.length > 0) return verified;
	}
	return findMathSpans(lineText);
}
