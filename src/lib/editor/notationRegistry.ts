/**
 * Registry-driven Unicode ↔ LaTeX rendering engine.
 *
 * Populated dynamically from Lean's `DocumentInspection.notations` RPC field
 * (which collects built-in Lean logic notations, `distill def` inline notations,
 * `@[distill_latex "..."]` template overrides, and detected `notation`/`infix`/
 * `instance` declarations). Zero hardcoded symbol tables are required when new
 * mathematical definitions or notations are added in Lean.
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
let registryVersion = 0;

function escapeRegex(s: string): string {
	return s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

export function setActiveNotations(entries: NotationEntry[] | null | undefined): void {
	if (!entries || entries.length === 0) return;
	activeNotations = entries;
	registryVersion++;
}

export function getActiveNotations(): NotationEntry[] {
	return activeNotations;
}

export function getNotationRegistryVersion(): number {
	return registryVersion;
}

/**
 * Convert a Lean/Distill math expression to LaTeX using the active notation registry.
 * Supports both symbol-level mappings (`∩ → \cap`) and argument-placeholder templates
 * (`#1 \cap #2`, `\overline{#1}`, `\frac{#1}{#2}`).
 */
export function unicodeToLatex(expr: string, entries: NotationEntry[] = activeNotations): string {
	// 1. Escape set-builder braces (`{`, `}`) BEFORE inserting LaTeX templates/commands with `{...}`
	let out = expr.replace(/(?<!\\)\{/g, '\\{').replace(/(?<!\\)\}/g, '\\}');

	// 2. Apply template overrides (`#1`, `#2`)
	const argPat = '(\\([^()]+\\)|\\{[^{}]*\\}|[A-Za-z0-9_\']+)';
	for (const entry of entries) {
		const isTpl = entry.isTemplate || entry.latex.includes('#1') || entry.latex.includes('#2');
		if (!isTpl) continue;
		const tpl = entry.latex;
		if (entry.symbol) {
			const esc = escapeRegex(entry.symbol);
			if (entry.fixity === 'infix' && tpl.includes('#1') && tpl.includes('#2')) {
				const re = new RegExp(`${argPat}\\s*${esc}\\s*${argPat}`, 'g');
				out = out.replace(re, (_m, a1: string, a2: string) =>
					tpl.replace(/#1/g, a1).replace(/#2/g, a2)
				);
			} else if (entry.fixity === 'prefix' && tpl.includes('#1')) {
				const re = new RegExp(`${esc}\\s*${argPat}`, 'g');
				out = out.replace(re, (_m, a1: string) => tpl.replace(/#1/g, a1));
			} else if (entry.fixity === 'postfix' && tpl.includes('#1')) {
				const re = new RegExp(`${argPat}\\s*${esc}`, 'g');
				out = out.replace(re, (_m, a1: string) => tpl.replace(/#1/g, a1));
			}
		} else if (entry.declName && tpl.includes('#1')) {
			// Named function with `@[distill_latex "\overline{#1}"]` (match short or full name)
			const shortName = entry.declName.split('.').pop() || entry.declName;
			const nameEsc = escapeRegex(shortName);
			if (tpl.includes('#2')) {
				const re = new RegExp(`\\b${nameEsc}\\s+${argPat}\\s+${argPat}`, 'g');
				out = out.replace(re, (_m, a1: string, a2: string) =>
					tpl.replace(/#1/g, a1).replace(/#2/g, a2)
				);
			} else {
				const re = new RegExp(`\\b${nameEsc}(?:\\s+${argPat}|\\(${argPat}\\))`, 'g');
				out = out.replace(re, (_m, a1: string, a2: string) =>
					tpl.replace(/#1/g, a1 ?? a2 ?? '')
				);
			}
		}
	}



	// 3. Apply non-template symbol -> LaTeX replacements (longest symbol first; `\` handled before `\` cmds)
	const simpleEntries = entries
		.filter((e) => e.symbol && !(e.isTemplate || e.latex.includes('#1') || e.latex.includes('#2')))
		.sort((a, b) => b.symbol.length - a.symbol.length);

	// Handle literal backslash `\` (set difference) ONLY when surrounded by spaces so LaTeX commands stay intact
	const backslashEntry = simpleEntries.find((e) => e.symbol === '\\');
	if (backslashEntry) {
		out = out.replace(/(?<=\S)\s+\\\s+(?=\S)/g, ` ${backslashEntry.latex} `);
	}

	for (const entry of simpleEntries) {
		if (entry.symbol === '\\') continue;
		const re = new RegExp(escapeRegex(entry.symbol), 'g');
		out = out.replace(re, ` ${entry.latex} `);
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
		const re = new RegExp(`${escapeRegex(entry.latex)}\\b`, 'g');
		out = out.replace(re, entry.symbol);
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
 * Find inline math spans in English prose using the active notation registry.
 * Automatically recognizes any user-defined infix, prefix, postfix, or constant notation symbol.
 */
export function findMathSpans(
	text: string,
	entries: NotationEntry[] = activeNotations
): Array<{ from: number; to: number; raw: string }> {
	const spans: Array<{ from: number; to: number; raw: string }> = [];

	const infixSyms = new Set<string>(['=', '+', '-', '*']);
	const prefixSyms = new Set<string>(['¬']);
	const postfixSyms = new Set<string>();
	const constSyms = new Set<string>();
	const quantSyms = new Set<string>(['∀', '∃']);
	const allNonAsciiSyms: string[] = [];

	for (const e of entries) {
		if (!e.symbol) continue;
		if (e.symbol === '∀' || e.symbol === '∃') {
			quantSyms.add(e.symbol);
		} else if (e.fixity === 'constant') {
			constSyms.add(e.symbol);
		} else if (e.fixity === 'prefix') {
			prefixSyms.add(e.symbol);
		} else if (e.fixity === 'postfix') {
			postfixSyms.add(e.symbol);
		} else {
			infixSyms.add(e.symbol);
		}
		if (!/^[A-Za-z0-9_]+$/.test(e.symbol)) {
			allNonAsciiSyms.push(e.symbol);
		}
	}

	const constAlt = [...constSyms].sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const infixAlt = [...infixSyms].sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const prefixAlt = [...prefixSyms].sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const postfixAlt = [...postfixSyms].sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const quantAlt = [...quantSyms].map(escapeRegex).join('|');

	const innerAtom = constAlt
		? `(?:\\([^()]+\\)|\\{[^{}]*\\}|${constAlt}|[A-Za-z0-9_']+)`
		: `(?:\\([^()]+\\)|\\{[^{}]*\\}|[A-Za-z0-9_']+)`;
	const baseAtom = constAlt
		? `(?:\\([^()]*${innerAtom}[^()]*\\)|\\{[^{}]*\\}|${constAlt}|[A-Za-z0-9_']+)`
		: `(?:\\([^()]*${innerAtom}[^()]*\\)|\\{[^{}]*\\}|[A-Za-z0-9_']+)`;
	const atom = postfixAlt ? `(?:${baseAtom}(?:${postfixAlt})?)` : baseAtom;
	const pref = prefixAlt ? `(?:(?:${prefixAlt})\\s*)?` : '';
	const quant = quantAlt ? `(?:(?:${quantAlt})\\s*[A-Za-z0-9_']+\\s*,\\s*)?` : '';

	const branches: string[] = [
		`${quant}${pref}${atom}(?:\\s*(?:${infixAlt})\\s*${pref}${atom})+`
	];
	if (prefixAlt) {
		const nonNegPref = [...prefixSyms].filter((s) => s !== '-' && s !== '¬');
		if (nonNegPref.length > 0) {
			branches.push(`(?:${nonNegPref.map(escapeRegex).join('|')})\\s*${atom}`);
		}
	}
	if (postfixAlt) {
		branches.push(`${baseAtom}(?:${postfixAlt})`);
	}
	if (constAlt) {
		branches.push(constAlt);
	}

	const re = new RegExp(branches.join('|'), 'g');
	const symCheckRe = allNonAsciiSyms.length > 0
		? new RegExp(allNonAsciiSyms.sort((a, b) => b.length - a.length).map(escapeRegex).join('|'))
		: /[=+\-*]/;

	let m: RegExpExecArray | null;
	while ((m = re.exec(text)) !== null) {
		const raw = m[0].trim();
		if (!raw) continue;
		if (symCheckRe.test(raw) || raw.includes('=') || raw.includes('+')) {
			const lead = m[0].length - m[0].trimStart().length;
			spans.push({ from: m.index + lead, to: m.index + lead + raw.length, raw });
		}
	}
	return spans;
}
