import { Facet, Prec, type EditorState, type Extension } from '@codemirror/state';
import { EditorView, keymap, showTooltip, type Tooltip } from '@codemirror/view';

/**
 * Standard Lean 4 Unicode backslash abbreviations (modeled on vscode-lean4's abbreviations.json).
 * Typing `\` followed by an abbreviation and pressing Space, Tab, Enter, or a delimiter character
 * replaces the sequence with the corresponding Unicode symbol.
 */
export const LEAN_ABBREVIATIONS: Record<string, string> = {
	// Arrows & logic
	to: '→',
	r: '→',
	'->': '→',
	imp: '→',
	gets: '←',
	l: '←',
	'<-': '←',
	iff: '↔',
	lr: '↔',
	'<->': '↔',
	Rightarrow: '⇒',
	'=>': '⇒',
	mapsto: '↦',
	'|->': '↦',
	forall: '∀',
	all: '∀',
	exists: '∃',
	ex: '∃',
	nexists: '∄',
	and: '∧',
	wedge: '∧',
	or: '∨',
	vee: '∨',
	not: '¬',
	neg: '¬',
	lnot: '¬',
	top: '⊤',
	bot: '⊥',
	vdash: '⊢',
	'|-': '⊢',
	models: '⊨',
	fun: 'λ',
	lambda: 'λ',
	la: 'λ',

	// Sets & relations
	in: '∈',
	mem: '∈',
	notin: '∉',
	sub: '⊆',
	subseteq: '⊆',
	ssub: '⊂',
	subsetneq: '⊊',
	ssubset: '⊊',
	subset: '⊂',
	sup: '⊇',
	supseteq: '⊇',
	cap: '∩',
	inter: '∩',
	i: '∩',
	cup: '∪',
	union: '∪',
	un: '∪',
	empty: '∅',
	emptyset: '∅',
	setminus: '\\',
	compl: 'ᶜ',
	ne: '≠',
	neq: '≠',
	le: '≤',
	leq: '≤',
	ge: '≥',
	geq: '≥',
	approx: '≈',
	equiv: '≡',
	sim: '∼',
	simeq: '≃',
	cong: '≅',
	mid: '∣',
	dvd: '∣',
	times: '×',
	x: '×',
	cdot: '·',
	'.': '·',
	circ: '∘',
	comp: '∘',
	o: '∘',
	bullet: '•',
	oplus: '⊕',
	otimes: '⊗',
	pm: '±',
	mp: '∓',
	infty: '∞',
	inf: '∞',

	// Delimiters & brackets
	'<': '⟨',
	langle: '⟨',
	'>': '⟩',
	rangle: '⟩',
	'<<': '«',
	'>>': '»',
	'[[': '⟦',
	']]': '⟧',

	// Blackboard bold
	N: 'ℕ',
	nat: 'ℕ',
	Z: 'ℤ',
	int: 'ℤ',
	Q: 'ℚ',
	rat: 'ℚ',
	R: 'ℝ',
	real: 'ℝ',
	C: 'ℂ',
	complex: 'ℂ',
	F: '𝔽',
	P: 'ℙ',

	// Lowercase Greek
	alpha: 'α',
	a: 'α',
	beta: 'β',
	b: 'β',
	gamma: 'γ',
	g: 'γ',
	delta: 'δ',
	d: 'δ',
	// As in LaTeX, where these are two letters. `latex.test.ts` compares both.
	epsilon: 'ϵ',
	varepsilon: 'ε',
	eps: 'ε',
	e: 'ε',
	zeta: 'ζ',
	z: 'ζ',
	eta: 'η',
	theta: 'θ',
	vartheta: 'ϑ',
	th: 'θ',
	iota: 'ι',
	kappa: 'κ',
	k: 'κ',
	mu: 'μ',
	m: 'μ',
	nu: 'ν',
	n: 'ν',
	xi: 'ξ',
	pi: 'π',
	p: 'π',
	rho: 'ρ',
	varrho: 'ϱ',
	sigma: 'σ',
	varsigma: 'ς',
	s: 'σ',
	tau: 'τ',
	t: 'τ',
	upsilon: 'υ',
	phi: 'ϕ',
	varphi: 'φ',
	chi: 'χ',
	psi: 'ψ',
	omega: 'ω',
	w: 'ω',

	// Uppercase Greek
	Gamma: 'Γ',
	G: 'Γ',
	Delta: 'Δ',
	D: 'Δ',
	Theta: 'Θ',
	Lambda: 'Λ',
	Xi: 'Ξ',
	Pi: 'Π',
	Sigma: 'Σ',
	Phi: 'Φ',
	Psi: 'Ψ',
	Omega: 'Ω',

	// Subscripts & superscripts
	_0: '₀',
	_1: '₁',
	_2: '₂',
	_3: '₃',
	_4: '₄',
	_5: '₅',
	_6: '₆',
	_7: '₇',
	_8: '₈',
	_9: '₉',
	_i: 'ᵢ',
	_j: 'ⱼ',
	_k: 'ₖ',
	_n: 'ₙ',
	_m: 'ₘ',
	_x: 'ₓ',
	'^0': '⁰',
	'^1': '¹',
	'^2': '²',
	'^3': '³',
	'^4': '⁴',
	'^5': '⁵',
	'^6': '⁶',
	'^7': '⁷',
	'^8': '⁸',
	'^9': '⁹',
	'^-1': '⁻¹',
	inv: '⁻¹',

	// Operators & misc
	sum: '∑',
	prod: '∏',
	integral: '∫',
	partial: '∂',
	nabla: '∇',
	sqrt: '√',
	deg: '°'
};

export interface AbbreviationMatch {
	/** Offset of the leading `\` in the line/document. */
	from: number;
	/** Offset right after the abbreviation (cursor position). */
	to: number;
	/** Text after `\`. */
	query: string;
	/** Exact Unicode replacement if `query` matches a known abbreviation. */
	exact: string | null;
}

const ABBREV_CHARS = /^[A-Za-z0-9_^<>|-]+$/;
const TRIGGER_CHARS = new Set([
	' ',
	'\t',
	'(',
	')',
	'[',
	']',
	'{',
	'}',
	',',
	';',
	':',
	'.',
	'!',
	'?',
	'=',
	'<',
	'>',
	'+',
	'-',
	'/',
	'*'
]);

/**
 * Inspects the text immediately before `pos` on the current line to detect an active `\...`
 * abbreviation sequence.
 */
export function findAbbreviationAt(
	lineText: string,
	lineFrom: number,
	pos: number
): AbbreviationMatch | null {
	const rel = pos - lineFrom;
	if (rel <= 0 || rel > lineText.length) return null;
	// Walk backwards from cursor to find the nearest `\` on this line
	let idx = rel - 1;
	while (idx >= 0 && lineText[idx] !== '\\') {
		if (/\s/.test(lineText[idx])) return null;
		idx--;
	}
	if (idx < 0 || lineText[idx] !== '\\') return null;
	// Ignore escaped backslash `\\`
	if (idx > 0 && lineText[idx - 1] === '\\') return null;
	const query = lineText.slice(idx + 1, rel);
	if (query.length > 0 && !ABBREV_CHARS.test(query) && query !== '.') return null;
	return {
		from: lineFrom + idx,
		to: pos,
		query,
		exact: query.length > 0 ? (LEAN_ABBREVIATIONS[query] ?? null) : null
	};
}

/** Returns up to `limit` abbreviations whose key starts with `query` (exact match first). */
export function matchingAbbreviations(
	query: string,
	limit = 6
): Array<{ key: string; symbol: string }> {
	if (!query) return [];
	const exact: Array<{ key: string; symbol: string }> = [];
	const prefix: Array<{ key: string; symbol: string }> = [];
	for (const [key, symbol] of Object.entries(LEAN_ABBREVIATIONS)) {
		if (key === query) exact.push({ key, symbol });
		else if (key.startsWith(query)) prefix.push({ key, symbol });
	}
	prefix.sort((a, b) => a.key.length - b.key.length || a.key.localeCompare(b.key));
	const seenSym = new Set<string>();
	const dedup: Array<{ key: string; symbol: string }> = [];
	for (const item of [...exact, ...prefix]) {
		if (seenSym.has(item.symbol)) continue;
		seenSym.add(item.symbol);
		dedup.push(item);
		if (dedup.length >= limit) break;
	}
	return dedup;
}

/** Says where text is LaTeX. There, `\\inf` is an infimum and not `∞`, so nothing is replaced. */
export const isLatexAt = Facet.define<(state: EditorState, pos: number) => boolean>();

function matchAt(state: EditorState, pos: number): AbbreviationMatch | null {
	const line = state.doc.lineAt(pos);
	const match = findAbbreviationAt(line.text, line.from, pos);
	return match && !state.facet(isLatexAt).some((is) => is(state, pos)) ? match : null;
}

function activeMatch({ state }: { state: EditorState }): AbbreviationMatch | null {
	const { empty, head } = state.selection.main;
	return empty ? matchAt(state, head) : null;
}

function commitMatch(view: EditorView, append = ''): boolean {
	const match = activeMatch(view);
	if (!match) return false;
	const candidates = match.exact
		? [{ key: match.query, symbol: match.exact }]
		: matchingAbbreviations(match.query, 1);
	const chosen = match.exact ?? candidates[0]?.symbol;
	if (!chosen) return false;
	view.dispatch({
		changes: { from: match.from, to: match.to, insert: chosen + append },
		selection: { anchor: match.from + chosen.length + append.length }
	});
	return true;
}

const unicodeTooltip = showTooltip.compute(['doc', 'selection'], (state): Tooltip | null => {
	const match = activeMatch({ state });
	if (!match || !match.query) return null;
	const items = matchingAbbreviations(match.query, 6);
	if (items.length === 0) return null;

	return {
		pos: match.from,
		above: true,
		strictSide: false,
		create(view) {
			const dom = document.createElement('div');
			dom.className = 'cm-lean-unicode-tooltip';
			dom.setAttribute('role', 'listbox');
			dom.setAttribute('aria-label', 'Unicode symbol completions');
			for (const item of items) {
				const btn = document.createElement('button');
				btn.type = 'button';
				btn.className = 'cm-lean-unicode-item';
				if (item.key === match.query) btn.classList.add('exact');
				const sym = document.createElement('span');
				sym.className = 'cm-lean-unicode-sym';
				sym.style.marginRight = '5px';
				sym.textContent = item.symbol;
				const key = document.createElement('span');
				key.className = 'cm-lean-unicode-key';
				key.style.opacity = '0.72';
				key.textContent = `\\${item.key}`;
				btn.append(sym, key);
				btn.onmousedown = (e) => {
					e.preventDefault();
					view.dispatch({
						changes: { from: match.from, to: match.to, insert: item.symbol },
						selection: { anchor: match.from + item.symbol.length }
					});
					view.focus();
				};
				dom.append(btn);
			}
			return { dom };
		}
	};
});

const unicodeInputHandler = EditorView.inputHandler.of((view, from, to, text) => {
	if (from !== to || text.length !== 1 || !TRIGGER_CHARS.has(text)) return false;
	const match = matchAt(view.state, from);
	if (!match || !match.query || !match.exact) return false;
	// Allow typing `\.` for `·` without triggering on the dot itself
	if (text === '.' && match.query === '') return false;
	// For space, consume the space if the abbreviation is a complete symbol (VS Code Lean 4 style
	// inserts the symbol + space for space, and symbol + delimiter for punctuation).
	const suffix = text === ' ' ? ' ' : text;
	view.dispatch({
		changes: { from: match.from, to: match.to, insert: match.exact + suffix },
		selection: { anchor: match.from + match.exact.length + suffix.length }
	});
	return true;
});

const completeName = (view: EditorView) => Boolean(activeMatch(view)?.query) && commitMatch(view);

/** Tab after the name of a symbol completes it. An editor that has other uses for Tab puts this before them. */
export const symbolOnTab: Extension = Prec.highest(keymap.of([{ key: 'Tab', run: completeName }]));
const unicodeKeymap = [symbolOnTab, Prec.high(keymap.of([{ key: 'Enter', run: completeName }]))];

/** CodeMirror 6 extension enabling VS Code-style `\alpha` → `α` Lean Unicode input. */
export function leanUnicode(): Extension {
	return [unicodeTooltip, unicodeInputHandler, unicodeKeymap];
}
