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
function substituteTemplate(tpl: string, a1: string, a2 = ''): string {
	return tpl.replace(/#([12])/g, (_m, d: string) => (d === '1' ? a1 : a2));
}

export function unicodeToLatex(expr: string, entries: NotationEntry[] = activeNotations): string {
	// 1. Escape set-builder braces (`{`, `}`) BEFORE inserting LaTeX templates/commands with `{...}`
	let out = expr.replace(/(?<!\\)\{/g, '\\{').replace(/(?<!\\)\}/g, '\\}');

	// 2. Apply non-template symbol -> LaTeX replacements FIRST so template outputs (e.g. `#1 + #2`)
	//    are never corrupted by later simple symbol replacements.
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

	// 3. Apply template overrides (`#1`, `#2`) iteratively until fixed point so nested, chained,
	//    braced (`\{x\}`), and composite prefix+postfix expressions all expand cleanly.
	const templateEntries = entries.filter(
		(e) => e.isTemplate || e.latex.includes('#1') || e.latex.includes('#2')
	);
	if (templateEntries.length > 0) {
		const paren2 = '\\((?:[^()]|\\([^()]*\\))+\\)';
		const escBrace = '\\\\\\{(?:[^{}]|\\\\[{}])*\\\\\\}';
		const latexCmd = '\\\\[A-Za-z]+(?:\\{[^{}]*\\}|\\([^()]*\\))+';
		const identTok = '[A-Za-z0-9_\'.#]+';
		const argPat = `(${paren2}|${escBrace}|${latexCmd}|${identTok})`;

		const allTplSyms = templateEntries.map((e) => e.symbol).filter(Boolean);
		for (let pass = 0; pass < 16; pass++) {
			const prev = out;
			for (const entry of templateEntries) {
				const tpl = entry.latex;
				if (pass > 0 && entry.symbol && allTplSyms.some((s) => tpl.includes(s))) continue;
				if (entry.symbol) {
					const esc = escapeRegex(entry.symbol);
					if (entry.fixity === 'infix' && tpl.includes('#1') && tpl.includes('#2')) {
						// Fold chained infix occurrences left-associatively in one pass
						const chainRe = new RegExp(`${argPat}(?:\\s*${esc}\\s*${argPat})+`);
						out = out.replace(chainRe, (full) => {
							const parts: string[] = [];
							let depth = 0;
							let start = 0;
							for (let i = 0; i < full.length; i++) {
								const ch = full[i];
								if (ch === '(' || ch === '{') depth++;
								else if (ch === ')' || ch === '}') depth = Math.max(0, depth - 1);
								else if (depth === 0 && full.slice(i).startsWith(entry.symbol)) {
									parts.push(full.slice(start, i).trim());
									i += entry.symbol.length - 1;
									start = i + 1;
								}
							}
							parts.push(full.slice(start).trim());
							return parts.reduce((acc, next) => substituteTemplate(tpl, acc, next));
						});
					} else if (entry.fixity === 'prefix' && tpl.includes('#1')) {
						const re = new RegExp(`${esc}\\s*${argPat}`);
						out = out.replace(re, (_m, a1: string) => substituteTemplate(tpl, a1));
					} else if (entry.fixity === 'postfix' && tpl.includes('#1')) {
						const re = new RegExp(`${argPat}\\s*${esc}`);
						out = out.replace(re, (_m, a1: string) => substituteTemplate(tpl, a1));
					}
				} else if (entry.declName && tpl.includes('#1')) {
					const shortName = entry.declName.split('.').pop() || entry.declName;
					const nameEsc = escapeRegex(shortName);
					if (tpl.includes('#2')) {
						const re = new RegExp(`\\b${nameEsc}\\s+${argPat}\\s+${argPat}`);
						out = out.replace(re, (_m, a1: string, a2: string) =>
							substituteTemplate(tpl, a1, a2)
						);
					} else {
						const re = new RegExp(`\\b${nameEsc}(?:\\s+${argPat}|\\(${argPat}\\))`);
						out = out.replace(re, (_m, a1: string, a2: string) =>
							substituteTemplate(tpl, a1 ?? a2 ?? '')
						);
					}
				}
			}
			if (out === prev) break;
		}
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
 * Find inline math spans in English prose using the active notation registry.
 * Automatically recognizes any user-defined infix, prefix, postfix, or constant notation symbol.
 */
export function findMathSpans(
	text: string,
	entries: NotationEntry[] = activeNotations
): Array<{ from: number; to: number; raw: string }> {
	const spans: Array<{ from: number; to: number; raw: string }> = [];

	const infixSyms = new Set<string>(['=', '+', '*']);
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
	const infixParts = [...infixSyms].sort((a, b) => b.length - a.length).map(escapeRegex);
	const infixAlt = [...infixParts, '(?<=\\s)-(?=\\s)'].join('|');
	const prefixAlt = [...prefixSyms].sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const postfixAlt = [...postfixSyms].sort((a, b) => b.length - a.length).map(escapeRegex).join('|');
	const quantAlt = [...quantSyms].map(escapeRegex).join('|');

	const idAtom = `[A-Za-z0-9_']+(?:\\.[A-Za-z0-9_']+)*`;
	const paren1 = `\\([^()]+\\)`;
	const paren2 = `\\((?:[^()]|${paren1})+\\)`;
	const baseAtom = constAlt
		? `(?:${paren2}|${paren1}|\\{[^{}]*\\}|${constAlt}|${idAtom})`
		: `(?:${paren2}|${paren1}|\\{[^{}]*\\}|${idAtom})`;
	const atom = postfixAlt ? `(?:${baseAtom}(?:${postfixAlt})?)` : baseAtom;
	const pref = prefixAlt ? `(?:(?:${prefixAlt}|-(?=[A-Za-z0-9_(]))\\s*)?` : '(?:-(?=[A-Za-z0-9_(]))?';
	const quant = quantAlt ? `(?:(?:${quantAlt})\\s*[A-Za-z0-9_']+\\s*,\\s*)?` : '';

	const branches: string[] = [
		`${quant}${pref}${atom}(?:\\s*(?:${infixAlt})\\s*${pref}${atom})+`,
		`\\((?:[^()]|${paren1})*(?:${infixAlt})(?:[^()]|${paren1})*\\)`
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
		if (symCheckRe.test(raw) || /[=+*]/.test(raw) || /\s-\s/.test(raw)) {
			const lead = m[0].length - m[0].trimStart().length;
			spans.push({ from: m.index + lead, to: m.index + lead + raw.length, raw });
		}
	}
	return spans;
}
