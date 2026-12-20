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

	// Handle template entries (#1 / #2) for custom infix/prefix notations (e.g. `a ⊞ b` -> `a \boxplus b`)
	for (const entry of entries) {
		if (!entry.symbol || !(entry.isTemplate || entry.latex.includes('#1') || entry.latex.includes('#2'))) continue;
		if (entry.latex.includes('#1') && entry.latex.includes('#2')) {
			const symPat = escapeRegex(entry.symbol);
			const re = new RegExp(`([A-Za-z0-9_.'\\\\]+|\\([^()]+\\))\\s*${symPat}\\s*([A-Za-z0-9_.'\\\\]+|\\([^()]+\\))`, 'g');
			out = out.replace(re, (_m, a: string, b: string) => entry.latex.replace('#1', a).replace('#2', b));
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

	// Ensure arrows render as textbook \iff and \Rightarrow
	out = out.replace(/\leftrightarrow\b/g, '\\iff').replace(/\to\b/g, '\\Rightarrow');

	// Wrap multi-character Lean identifiers (e.g. peano.zero, peano_add, False) in \mathrm{...}
	out = out.replace(/(\\[A-Za-z]+)|\b([A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*)\b/g, (m, cmd?: string, ident?: string) => {
		if (cmd || !ident) return m;
		if (ident.length <= 1) return ident;
		return `\\mathrm{${ident.replace(/_/g, '\\_')}}`;
	});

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
	// Never math-render inside quoted notation/LaTeX declarations
	if (/^\s*(?:prefix\s+|postfix\s+)?(?:notation|symbol|LaTeX)\s+"/.test(text)) return [];

	const infixSyms: string[] = ['=', '≠'];
	const constSyms: string[] = [];
	const prefixSyms: string[] = [];
	for (const e of entries) {
		if (!e.symbol) continue;
		if (e.fixity === 'constant') constSyms.push(e.symbol);
		else if (e.fixity === 'prefix' && !/^[A-Za-z0-9_]+$/.test(e.symbol)) prefixSyms.push(e.symbol);
		else if (!/^[A-Za-z0-9_]+$/.test(e.symbol) && !infixSyms.includes(e.symbol)) infixSyms.push(e.symbol);
	}
	if (infixSyms.length === 0 && constSyms.length === 0) return [];

	const opAlt = infixSyms.sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const constAlt = constSyms.sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const prefAlt = prefixSyms.sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const baseAtom = constAlt
		? `(?:\\{[^{}]*\\}|${constAlt}|[A-Za-z0-9_']+(?:\\.[A-Za-z0-9_']+)*)`
		: `(?:\\{[^{}]*\\}|[A-Za-z0-9_']+(?:\\.[A-Za-z0-9_']+)*)`;
	const prefPrefix = prefAlt ? `(?:(?:${prefAlt})\\s*)?` : '';
	// Support 1 level of parenthesized subexpressions like `A ∩ (A ∪ B) = A` or `(A ∩ B) ∪ (A ∩ C)`
	const parenAtom = `\\(${prefPrefix}${baseAtom}(?:\\s*(?:${opAlt})\\s*${prefPrefix}${baseAtom})*\\)`;
	const atom = `${prefPrefix}(?:${parenAtom}|${baseAtom})`;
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
 * Return math spans for a 1-based editor line, preferring Lean-provided `mathSpans`
 * (indexed by 1-based hybrid `.lean` line) and falling back to `findMathSpans` only
 * when no live Lean spans match the line's current text.
 */
const MATH_SYM_RE = /[∈∉⊆⊂⊇⊃∩∪∅=≠≤≥<>→↔⇒⇔∀∃∧∨¬±×÷·⊞+\-*/^_{}()\[\]|\\]/;

export function getMathSpansForLine(
	line1Based: number,
	lineText: string,
	hybridLine1Based?: number
): Array<{ from: number; to: number; raw: string; latex?: string }> {
	const fallback = findMathSpans(lineText);
	const leanSpans =
		(hybridLine1Based !== undefined ? activeMathSpansByLine.get(hybridLine1Based) : undefined) ??
		activeMathSpansByLine.get(line1Based);
	if (!leanSpans || leanSpans.length === 0) return fallback;

	const verified: Array<{ from: number; to: number; raw: string; latex?: string }> = [];
	let searchFrom = 0;
	for (const sp of leanSpans) {
		const rawTrim = sp.raw.trim();
		if (!rawTrim) continue;
		// Reject English-prose citation phrases (e.g. `by the definition of subset` -> `Distill.Set.Subset`)
		if (
			/^(?:by|the|of|definition|since|because|therefore|hence|thus|clearly|let|suppose|then)/i.test(rawTrim) &&
			!MATH_SYM_RE.test(rawTrim)
		) {
			continue;
		}
		if (/\s/.test(rawTrim) && !MATH_SYM_RE.test(rawTrim)) continue;
		let from = -1;
		let to = -1;
		if (
			sp.startCol >= 0 &&
			sp.endCol <= lineText.length &&
			lineText.slice(sp.startCol, sp.endCol) === sp.raw
		) {
			from = sp.startCol;
			to = sp.endCol;
			searchFrom = sp.endCol;
		} else {
			const idx = lineText.indexOf(sp.raw, searchFrom);
			if (idx >= 0) {
				from = idx;
				to = idx + sp.raw.length;
				searchFrom = to;
			}
		}
		if (from >= 0) {
			verified.push({ from, to, raw: sp.raw, latex: sp.latex });
		}
	}

	if (verified.length === 0) return fallback;

	const merged: Array<{ from: number; to: number; raw: string; latex?: string }> = [];
	const usedLean = new Set<number>();

	for (const fb of fallback) {
		const overlappingLeanIdx: number[] = [];
		for (let i = 0; i < verified.length; i++) {
			const ls = verified[i];
			if (ls.from < fb.to && fb.from < ls.to) overlappingLeanIdx.push(i);
		}
		if (overlappingLeanIdx.length === 0) {
			merged.push(fb);
		} else {
			const allStrictlyInside = overlappingLeanIdx.every(
				(i) =>
					verified[i].from >= fb.from &&
					verified[i].to <= fb.to &&
					(verified[i].from > fb.from || verified[i].to < fb.to)
			);
			if (allStrictlyInside) {
				merged.push(fb);
				for (const i of overlappingLeanIdx) usedLean.add(i);
			}
		}
	}
	for (let i = 0; i < verified.length; i++) {
		if (!usedLean.has(i)) {
			const ls = verified[i];
			if (!merged.some((m) => m.from < ls.to && ls.from < m.to)) {
				merged.push(ls);
			}
		}
	}
	merged.sort((a, b) => a.from - b.from);
	return merged;
}
