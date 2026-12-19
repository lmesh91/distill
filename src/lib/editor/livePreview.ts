import {
	Decoration,
	type DecorationSet,
	EditorView,
	hoverTooltip,
	type Tooltip,
	ViewPlugin,
	type ViewUpdate,
	WidgetType
} from '@codemirror/view';
import { Compartment, type Extension, RangeSetBuilder, StateEffect, StateField } from '@codemirror/state';
import katex from 'katex';
import type { AtomInfo, TextPart } from '$lib/lean/client';

/**
 * Obsidian-style Live Preview extension for Distill's English Document editor:
 * - Uses `--font-reading` everywhere (never system fallback).
 * - Renders `distill theorem <title>` blocks as styled callouts, preamble as muted comments,
 *   and `proof` as an italic `Proof.` divider.
 * - Inline KaTeX math with cursor-reveal (editing any formula reveals raw Unicode).
 * - Always-on per-step fold/expand disclosure (`▸` / `▾`) for automatic details (folded by default).
 * - Always-on hover tooltips for definitions, theorems, hypotheses, and symbols.
 * - Bidirectional line hover highlighting (used in Split mode and Levels).
 */

export interface StepMeta {
	stepId: string;
	hasDetails: boolean;
	detailCount: number;
	expanded: boolean;
	unresolved: boolean;
	errorMessage?: string;
	atoms: AtomInfo[];
}

export interface LivePreviewMeta {
	/** Map from 0-based view line number -> step metadata (for fold toggle & hover). */
	lineSteps: Map<number, StepMeta>;
	/** Statement atoms keyed by 0-based view line number. */
	statementAtoms: Map<number, AtomInfo[]>;
	/** Callback when user clicks a step's fold/expand disclosure button. */
	onToggleExpand?: (stepId: string) => void;
}

export const setPreviewMetaEffect = StateEffect.define<LivePreviewMeta>();
export const setHighlightLinesEffect = StateEffect.define<number[]>();

const previewMetaField = StateField.define<LivePreviewMeta>({
	create: () => ({ lineSteps: new Map(), statementAtoms: new Map() }),
	update(value, tr) {
		for (const e of tr.effects) {
			if (e.is(setPreviewMetaEffect)) return e.value;
		}
		return value;
	}
});

const highlightLinesField = StateField.define<number[]>({
	create: () => [],
	update(value, tr) {
		for (const e of tr.effects) {
			if (e.is(setHighlightLinesEffect)) return e.value;
		}
		return value;
	}
});

const MATH_CHAR_RE = /[∈⊆∩∪∅∀∃→↔∧∨¬≠≤≥×∘]/;
const ENGLISH_LINE_RE =
	/^\s*(By|Let|Suppose|Assume|Fix|Take|Choose|Because|Since|Similarly|Therefore|Thus|Hence|So|Then|We|Note|Notice|Observe|Recall|Clearly|It\s+suffices|To\s+show|Indeed|In\s+particular|First|Next|Case|For\s+the|Combining|Applying|Unfolding|This\s+holds|Which)\b/;
const IMPLICIT_DETAIL_RE = /^(\s*)(--\s*\[(?:implicit|detail)\]\s*)(.*)$/i;
const UNRESOLVED_LINE_RE = /^(\s*)(⋯\s*\[unresolved\]\s*)(.*)$/i;

export function unicodeToLatex(expr: string): string {
	return expr
		.replace(/\\/g, ' \\setminus ')
		.replace(/∖/g, ' \\setminus ')
		.replace(/\{/g, '\\{ ')
		.replace(/\}/g, ' \\}')
		.replace(/\|/g, ' \\mid ')
		.replace(/⊆/g, ' \\subseteq ')
		.replace(/∈/g, ' \\in ')
		.replace(/∉/g, ' \\notin ')
		.replace(/∩/g, ' \\cap ')
		.replace(/∪/g, ' \\cup ')
		.replace(/∅/g, ' \\emptyset ')
		.replace(/∀/g, ' \\forall ')
		.replace(/∃/g, ' \\exists ')
		.replace(/→/g, ' \\to ')
		.replace(/↔/g, ' \\leftrightarrow ')
		.replace(/∧/g, ' \\land ')
		.replace(/∨/g, ' \\lor ')
		.replace(/¬/g, ' \\neg ')
		.replace(/≠/g, ' \\neq ')
		.replace(/≤/g, ' \\le ')
		.replace(/≥/g, ' \\ge ')
		.replace(/×/g, ' \\times ')
		.replace(/∘/g, ' \\circ ')
		.replace(/\s+/g, ' ')
		.trim();
}

/** Render markdown inline code (`...`) and inline KaTeX ($...$) safely into a DOM fragment for hover cards. */
export function renderRichTooltipContent(text: string): DocumentFragment {
	const frag = document.createDocumentFragment();
	const tokenRe = /(\$[^$]+\$|`[^`]+`)/g;
	let lastIdx = 0;
	let m: RegExpExecArray | null;
	while ((m = tokenRe.exec(text)) !== null) {
		if (m.index > lastIdx) {
			frag.appendChild(document.createTextNode(text.slice(lastIdx, m.index)));
		}
		const tok = m[0];
		if (tok.startsWith('$') && tok.endsWith('$')) {
			const span = document.createElement('span');
			span.className = 'cm-distill-katex';
			const rawMath = tok.slice(1, -1);
			// If already LaTeX (contains \cmd), render directly; otherwise convert Unicode
			const tex = /\\[a-zA-Z]+/.test(rawMath) ? rawMath : unicodeToLatex(rawMath);
			try {
				katex.render(tex, span, { throwOnError: false, displayMode: false, strict: false });
			} catch {
				span.textContent = rawMath;
			}
			frag.appendChild(span);
		} else if (tok.startsWith('`') && tok.endsWith('`')) {
			const inner = tok.slice(1, -1);
			if (inner.startsWith('$') && inner.endsWith('$') && inner.length > 2) {
				const span = document.createElement('span');
				span.className = 'cm-distill-katex';
				const rawMath = inner.slice(1, -1);
				const tex = /\\[a-zA-Z]+/.test(rawMath) ? rawMath : unicodeToLatex(rawMath);
				try {
					katex.render(tex, span, { throwOnError: false, displayMode: false, strict: false });
				} catch {
					span.textContent = rawMath;
				}
				frag.appendChild(span);
			} else {
				const code = document.createElement('code');
				code.className = 'cm-distill-hover-inline-code';
				code.textContent = inner;
				frag.appendChild(code);
			}
		}
		lastIdx = m.index + tok.length;
	}
	if (lastIdx < text.length) {
		frag.appendChild(document.createTextNode(text.slice(lastIdx)));
	}
	return frag;
}

export function findMathSpans(text: string): Array<{ from: number; to: number; raw: string }> {
	const spans: Array<{ from: number; to: number; raw: string }> = [];
	const innerAtom = "(?:\\([^()]+\\)|\\{[^{}]*\\}|[A-Za-z0-9_'∅]+)";
	const atom = `(?:\\([^()]*${innerAtom}[^()]*\\)|\\{[^{}]*\\}|[A-Za-z0-9_'∅]+)`;
	const op = "[∈∉⊆∩∪\\\\∖=≠≤≥→↔∧∨×∘+]";
	const quant = "(?:[∀∃]\\s*[A-Za-z0-9_']+\\s*,\\s*)";
	const re = new RegExp(
		`(?:${quant})?(?:¬\\s*)?${atom}(?:\\s*${op}\\s*(?:¬\\s*)?${atom})+|∅`,
		'g'
	);
	let m: RegExpExecArray | null;
	while ((m = re.exec(text)) !== null) {
		const raw = m[0].trim();
		if (!raw) continue;
		if (MATH_CHAR_RE.test(raw) || raw.includes('=') || raw.includes('\\') || raw.includes('∖') || raw.includes('∉') || raw.includes('+')) {
			const lead = m[0].length - m[0].trimStart().length;
			spans.push({ from: m.index + lead, to: m.index + lead + raw.length, raw });
		}
	}
	return spans;
}

class KaTeXInlineWidget extends WidgetType {
	constructor(readonly raw: string) {
		super();
	}
	eq(other: KaTeXInlineWidget): boolean {
		return other.raw === this.raw;
	}
	toDOM(): HTMLElement {
		const span = document.createElement('span');
		span.className = 'cm-distill-katex';
		try {
			katex.render(unicodeToLatex(this.raw), span, {
				throwOnError: false,
				displayMode: false,
				strict: false
			});
		} catch {
			span.textContent = this.raw;
		}
		return span;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class TheoremHeaderWidget extends WidgetType {
	constructor(readonly title: string) {
		super();
	}
	eq(other: TheoremHeaderWidget): boolean {
		return other.title === this.title;
	}
	toDOM(): HTMLElement {
		const wrap = document.createElement('span');
		wrap.className = 'cm-distill-theorem-title';
		const badge = document.createElement('span');
		badge.className = 'cm-distill-callout-badge';
		badge.textContent = 'Theorem';
		const titleEl = document.createElement('strong');
		titleEl.textContent = this.title;
		wrap.append(badge, titleEl);
		return wrap;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class ProofHeadingWidget extends WidgetType {
	eq(): boolean {
		return true;
	}
	toDOM(): HTMLElement {
		const span = document.createElement('span');
		span.className = 'cm-distill-proof-heading';
		span.textContent = 'Proof.';
		return span;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class DetailPrefixWidget extends WidgetType {
	eq(): boolean {
		return true;
	}
	toDOM(): HTMLElement {
		const span = document.createElement('span');
		span.className = 'cm-distill-implicit-badge';
		span.textContent = 'detail';
		return span;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class StepFoldWidget extends WidgetType {
	constructor(
		readonly stepId: string,
		readonly expanded: boolean,
		readonly count: number,
		readonly onToggle?: (stepId: string) => void
	) {
		super();
	}
	eq(other: StepFoldWidget): boolean {
		return (
			other.stepId === this.stepId &&
			other.expanded === this.expanded &&
			other.count === this.count
		);
	}
	toDOM(): HTMLElement {
		const btn = document.createElement('button');
		btn.type = 'button';
		btn.className = 'cm-distill-fold-btn';
		btn.setAttribute('aria-expanded', String(this.expanded));
		btn.setAttribute('data-step-id', this.stepId);
		btn.title = this.expanded
			? 'Fold step details'
			: `Expand ${this.count} detail${this.count === 1 ? '' : 's'}`;
		btn.textContent = this.expanded ? '▾' : '▸';
		btn.addEventListener('mousedown', (e) => {
			e.preventDefault();
			e.stopPropagation();
			this.onToggle?.(this.stepId);
		});
		return btn;
	}
	ignoreEvent(): boolean {
		return true;
	}
}

function cursorInRange(view: EditorView, from: number, to: number): boolean {
	if (!view.hasFocus) return false;
	for (const range of view.state.selection.ranges) {
		if (range.from <= to && range.to >= from) return true;
	}
	return false;
}

function buildLivePreviewDecorations(view: EditorView): DecorationSet {
	const builder = new RangeSetBuilder<Decoration>();
	const doc = view.state.doc;
	const meta = view.state.field(previewMetaField);
	const hlLines = new Set(view.state.field(highlightLinesField));
	let inTheoremBlock = false;
	let inProofBlock = false;

	for (let ln = 1; ln <= doc.lines; ln++) {
		const line = doc.line(ln);
		const zeroLine = ln - 1;
		const text = line.text;
		const trimmed = text.trim();
		const isHighlighted = hlLines.has(zeroLine);
		const hlClass = isHighlighted ? ' cm-distill-hover-hl' : '';

		// `distill theorem <title>`
		const thmMatch = text.match(/^(\s*)distill\s+theorem\s+(.+)$/);
		if (thmMatch) {
			inTheoremBlock = true;
			inProofBlock = false;
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: `cm-distill-callout-header${hlClass}` })
			);
			if (!cursorInRange(view, line.from, line.to)) {
				builder.add(
					line.from,
					line.to,
					Decoration.replace({ widget: new TheoremHeaderWidget(thmMatch[2].trim()) })
				);
			}
			continue;
		}

		// `proof` divider
		if (trimmed === 'proof') {
			inTheoremBlock = false;
			inProofBlock = true;
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: `cm-distill-proof-divider${hlClass}` })
			);
			if (!cursorInRange(view, line.from, line.to)) {
				builder.add(line.from, line.to, Decoration.replace({ widget: new ProofHeadingWidget() }));
			}
			continue;
		}

		// Regular Lean theorem header (including multi-line signatures ending in `:= by`)
		if (/^\s*(?:@\[|theorem\s+|lemma\s+|example\s+)/.test(text) || (!inTheoremBlock && !inProofBlock && /:=\s*by\b/.test(text))) {
			inTheoremBlock = false;
			if (/:=\s*by\b/.test(text)) inProofBlock = true;
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: `cm-distill-step-lean${hlClass}` })
			);
			continue;
		}

		if (trimmed === '') {
			continue;
		}

		// Unresolved placeholder line
		if (UNRESOLVED_LINE_RE.test(text)) {
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: `cm-distill-unresolved-line${hlClass}` })
			);
			continue;
		}

		// Indented detail lines inside a proof block
		const detailMatch = inProofBlock ? text.match(IMPLICIT_DETAIL_RE) : null;
		if (detailMatch) {
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: `cm-distill-implicit-detail${hlClass}` })
			);
			const prefixStart = line.from + detailMatch[1].length;
			const prefixEnd = prefixStart + detailMatch[2].length;
			if (!cursorInRange(view, prefixStart, prefixEnd)) {
				builder.add(prefixStart, prefixEnd, Decoration.replace({ widget: new DetailPrefixWidget() }));
			}
			for (const span of findMathSpans(text)) {
				const from = line.from + span.from;
				const to = line.from + span.to;
				if (from >= prefixEnd && !cursorInRange(view, from, to)) {
					builder.add(from, to, Decoration.replace({ widget: new KaTeXInlineWidget(span.raw) }));
				}
			}
			continue;
		}

		const stepMeta = meta.lineSteps.get(zeroLine);

		if (inTheoremBlock) {
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: `cm-distill-callout-body${hlClass}` })
			);
		} else if (inProofBlock) {
			const isComment = trimmed.startsWith('--');
			const isEng = ENGLISH_LINE_RE.test(text);
			const unresolvedCls = stepMeta?.unresolved ? ' cm-distill-step-unresolved' : '';
			builder.add(
				line.from,
				line.from,
				Decoration.line({
					class:
						(isComment
							? 'cm-distill-preamble-comment'
							: isEng
								? 'cm-distill-step-english'
								: 'cm-distill-step-lean') +
						unresolvedCls +
						hlClass
				})
			);
			// Per-step fold/expand disclosure widget (always on, folded by default!)
			if (stepMeta?.hasDetails) {
				const indentLen = text.length - text.trimStart().length;
				const widgetPos = line.from + indentLen;
				builder.add(
					widgetPos,
					widgetPos,
					Decoration.widget({
						widget: new StepFoldWidget(
							stepMeta.stepId,
							stepMeta.expanded,
							stepMeta.detailCount,
							meta.onToggleExpand
						),
						side: -1
					})
				);
			}
		} else {
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: `cm-distill-preamble-comment${hlClass}` })
			);
		}

		// Inline KaTeX cursor-reveal on English theorem statements & English proof lines
		if (inTheoremBlock || ENGLISH_LINE_RE.test(text)) {
			for (const span of findMathSpans(text)) {
				const from = line.from + span.from;
				const to = line.from + span.to;
				if (!cursorInRange(view, from, to)) {
					builder.add(from, to, Decoration.replace({ widget: new KaTeXInlineWidget(span.raw) }));
				}
			}
		}
	}

	return builder.finish();
}

/** Extract all AtomInfo nodes recursively from a TextPart array. */
export function extractAtomsFromRichText(parts?: TextPart[]): AtomInfo[] {
	if (!parts) return [];
	const out: AtomInfo[] = [];
	const walk = (arr: TextPart[]) => {
		for (const p of arr) {
			if (p.kind === 'atom') {
				out.push(p.atom);
				walk(p.children);
			}
		}
	};
	walk(parts);
	return out;
}

/** Always-on hover tooltip extension for definitions, theorems, hypotheses, and symbols in Distill view. */
const distillAtomHoverExtension = hoverTooltip(
	(view, pos): Tooltip | null => {
		const line = view.state.doc.lineAt(pos);
		const zeroLine = line.number - 1;
		const meta = view.state.field(previewMetaField);
		const stepMeta = meta.lineSteps.get(zeroLine);
		const stmtAtoms = meta.statementAtoms.get(zeroLine) ?? [];
		const atoms = [...(stepMeta?.atoms ?? []), ...stmtAtoms];
		if (atoms.length === 0 && !stepMeta?.errorMessage) return null;

		const lineText = line.text;
		const offset = pos - line.from;
		// Find hovered token or math span
		let wordStart = offset;
		let wordEnd = offset;
		while (wordStart > 0 && /[A-Za-z0-9_'∈⊆∩∪∅\\]/.test(lineText[wordStart - 1])) wordStart--;
		while (wordEnd < lineText.length && /[A-Za-z0-9_'∈⊆∩∪∅\\]/.test(lineText[wordEnd])) wordEnd++;
		const hoveredWord = lineText.slice(wordStart, wordEnd).trim().toLowerCase();

		// Match most specific atom (exact title/phrase match first, otherwise show line's atoms)
		const FILLER_WORDS = new Set([
			'the', 'of', 'a', 'an', 'and', 'or', 'to', 'that', 'it', 'is', 'be', 'in',
			'by', 'we', 'have', 'since', 'because', 'thus', 'therefore', 'hence', 'so',
			'then', 'let', 'suppose', 'assume', 'show', 'suffices', 'for', 'if', 'as'
		]);
		const queryWord = hoveredWord && !FILLER_WORDS.has(hoveredWord) ? hoveredWord : '';
		const matched = queryWord
			? (atoms.find((a) => a.title.toLowerCase() === queryWord) ??
				atoms.find((a) => a.title.toLowerCase().includes(queryWord)) ??
				atoms.find(
					(a) =>
						(a.leanSignature ?? '').toLowerCase().includes(queryWord) ||
						(a.summary ?? '').toLowerCase().includes(queryWord)
				))
			: undefined;

		if (!matched && !stepMeta?.errorMessage) return null;

		return {
			pos: line.from + wordStart,
			end: line.from + Math.max(wordEnd, wordStart + 1),
			above: true,
			create() {
				const dom = document.createElement('div');
				dom.className = 'cm-distill-hover-card';
				if (stepMeta?.errorMessage) {
					const err = document.createElement('div');
					err.className = 'cm-distill-hover-error';
					err.textContent = stepMeta.errorMessage;
					dom.appendChild(err);
				}
				if (matched) {
					const hdr = document.createElement('div');
					hdr.className = 'cm-distill-hover-header';
					const badge = document.createElement('span');
					badge.className = `cm-distill-hover-kind kind-${matched.kind}`;
					badge.textContent = matched.kind;
					const title = document.createElement('strong');
					title.textContent = matched.title;
					hdr.append(badge, title);
					dom.appendChild(hdr);

					if (matched.leanSignature) {
						const sig = document.createElement('pre');
						sig.className = 'cm-distill-hover-sig';
						sig.textContent = matched.leanSignature;
						dom.appendChild(sig);
					}
					if (matched.summary) {
						const sum = document.createElement('div');
						sum.className = 'cm-distill-hover-summary';
						sum.appendChild(renderRichTooltipContent(matched.summary));
						dom.appendChild(sum);
					}
				}
				return { dom };
			}
		};
	},
	{ hoverTime: 180 }
);

const livePreviewPlugin = ViewPlugin.fromClass(
	class {
		decorations: DecorationSet;

		constructor(view: EditorView) {
			this.decorations = buildLivePreviewDecorations(view);
		}

		update(update: ViewUpdate) {
			if (
				update.docChanged ||
				update.selectionSet ||
				update.focusChanged ||
				update.viewportChanged ||
				update.transactions.some((tr) =>
					tr.effects.some((e) => e.is(setPreviewMetaEffect) || e.is(setHighlightLinesEffect))
				)
			) {
				this.decorations = buildLivePreviewDecorations(update.view);
			}
		}
	},
	{
		decorations: (v) => v.decorations
	}
);

const livePreviewTheme = EditorView.theme({
	'&': {
		fontFamily: 'var(--font-reading)'
	},
	'.cm-content': {
		fontFamily: 'var(--font-reading)'
	},
	'.cm-distill-preamble-comment': {
		fontFamily: 'var(--font-mono)',
		fontSize: '0.82em',
		color: 'var(--color-text-subtle)',
		opacity: '0.62',
		fontStyle: 'italic'
	},
	'.cm-distill-callout-header': {
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 9%, transparent)',
		borderLeft: '3px solid var(--color-brand, #2563eb)',
		paddingLeft: '14px',
		paddingTop: '7px',
		paddingBottom: '5px',
		marginTop: '6px',
		borderTopRightRadius: '6px',
		fontFamily: 'var(--font-reading)'
	},
	'.cm-distill-callout-body': {
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 4.5%, transparent)',
		borderLeft: '3px solid var(--color-brand, #2563eb)',
		paddingLeft: '14px',
		paddingTop: '2px',
		paddingBottom: '2px',
		fontFamily: 'var(--font-reading)',
		fontSize: '1.05em',
		lineHeight: '1.7'
	},
	'.cm-distill-theorem-title': {
		display: 'inline-flex',
		flexWrap: 'wrap',
		alignItems: 'center',
		gap: '8px',
		fontFamily: 'var(--font-reading)',
		color: 'var(--color-text)',
		fontSize: '1.05em'
	},
	'.cm-distill-callout-badge': {
		display: 'inline-block',
		whiteSpace: 'nowrap',
		flexShrink: '0',
		padding: '1px 7px',
		borderRadius: '999px',
		fontFamily: 'var(--font-body)',
		fontSize: '0.7rem',
		fontWeight: '700',
		textTransform: 'uppercase',
		letterSpacing: '0.04em',
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 16%, transparent)',
		color: 'var(--color-brand, #2563eb)'
	},
	'.cm-distill-proof-divider': {
		paddingTop: '12px',
		paddingBottom: '4px',
		fontFamily: 'var(--font-reading)'
	},
	'.cm-distill-proof-heading': {
		fontFamily: 'var(--font-reading)',
		fontStyle: 'italic',
		fontWeight: '600',
		fontSize: '1.05em',
		color: 'var(--color-text-muted)'
	},
	'.cm-distill-step-english': {
		fontFamily: 'var(--font-reading)',
		fontSize: '1.05em',
		lineHeight: '1.7',
		paddingLeft: '8px'
	},
	'.cm-distill-step-lean': {
		fontFamily: 'var(--font-mono)',
		fontSize: '0.9em',
		backgroundColor: 'color-mix(in srgb, var(--color-surface-sunken) 45%, transparent)',
		borderRadius: '3px',
		paddingLeft: '8px'
	},
	'.cm-distill-step-unresolved': {
		textDecoration: 'underline wavy var(--color-error, #dc2626)',
		textUnderlineOffset: '3px'
	},
	'.cm-distill-unresolved-line': {
		fontFamily: 'var(--font-reading)',
		fontStyle: 'italic',
		color: 'var(--color-error, #dc2626)',
		backgroundColor: 'color-mix(in srgb, var(--color-error, #dc2626) 8%, transparent)',
		borderLeft: '2px solid var(--color-error, #dc2626)',
		paddingLeft: '8px'
	},
	'.cm-distill-hover-hl': {
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 13%, transparent) !important',
		borderRadius: '3px'
	},
	'.cm-distill-fold-btn': {
		display: 'inline-flex',
		alignItems: 'center',
		justifyContent: 'center',
		width: '18px',
		height: '18px',
		marginRight: '4px',
		padding: '0',
		border: 'none',
		borderRadius: '4px',
		background: 'transparent',
		color: 'var(--color-text-muted)',
		cursor: 'pointer',
		fontSize: '0.8em',
		verticalAlign: 'middle'
	},
	'.cm-distill-fold-btn:hover': {
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 14%, transparent)',
		color: 'var(--color-brand, #2563eb)'
	},
	'.cm-distill-implicit-detail': {
		fontFamily: 'var(--font-reading)',
		fontSize: '0.92em',
		lineHeight: '1.55',
		color: 'var(--color-text-muted)',
		backgroundColor: 'color-mix(in srgb, var(--color-surface-sunken) 65%, transparent)',
		borderLeft: '2px dashed var(--color-border)',
		marginLeft: '22px',
		paddingLeft: '10px',
		paddingTop: '2px',
		paddingBottom: '2px',
		borderRadius: '0 4px 4px 0'
	},
	'.cm-distill-implicit-badge': {
		display: 'inline-block',
		marginRight: '6px',
		padding: '0px 5px',
		borderRadius: '4px',
		fontFamily: 'var(--font-body)',
		fontSize: '0.72em',
		fontWeight: '600',
		textTransform: 'uppercase',
		letterSpacing: '0.03em',
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 14%, transparent)',
		color: 'var(--color-brand, #2563eb)'
	},
	'.cm-distill-katex': {
		display: 'inline-block',
		verticalAlign: 'baseline'
	},
	'.cm-tooltip:has(.cm-distill-hover-card)': {
		border: 'none',
		background: 'transparent',
		boxShadow: 'none'
	},
	'.cm-distill-hover-inline-code': {
		fontFamily: 'var(--font-mono)',
		fontSize: '0.84em',
		padding: '1px 4px',
		borderRadius: '3px',
		backgroundColor: 'var(--color-surface-sunken)'
	},
	'.cm-distill-hover-card': {
		maxWidth: '380px',
		padding: '10px 12px',
		borderRadius: '8px',
		border: '1px solid var(--color-border)',
		backgroundColor: 'var(--color-surface)',
		color: 'var(--color-text)',
		boxShadow: '0 8px 24px rgba(0, 0, 0, 0.14)',
		fontFamily: 'var(--font-reading)',
		fontSize: '0.88rem',
		lineHeight: '1.45'
	},
	'.cm-distill-hover-header': {
		display: 'flex',
		alignItems: 'center',
		gap: '6px',
		marginBottom: '4px'
	},
	'.cm-distill-hover-kind': {
		fontFamily: 'var(--font-body)',
		fontSize: '0.68rem',
		fontWeight: '700',
		textTransform: 'uppercase',
		letterSpacing: '0.04em',
		padding: '1px 6px',
		borderRadius: '999px',
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 14%, transparent)',
		color: 'var(--color-brand, #2563eb)'
	},
	'.cm-distill-hover-sig': {
		margin: '4px 0',
		padding: '5px 7px',
		borderRadius: '4px',
		backgroundColor: 'var(--color-surface-sunken)',
		fontFamily: 'var(--font-mono)',
		fontSize: '0.78rem',
		whiteSpace: 'pre-wrap',
		overflowX: 'auto'
	},
	'.cm-distill-hover-summary': {
		color: 'var(--color-text-muted)',
		fontSize: '0.84rem'
	},
	'.cm-distill-hover-error': {
		color: 'var(--color-error, #dc2626)',
		fontFamily: 'var(--font-mono)',
		fontSize: '0.78rem',
		marginBottom: '4px'
	}
});

export const livePreviewCompartment = new Compartment();

export function livePreviewExtension(enabled = true): Extension {
	return enabled
		? [previewMetaField, highlightLinesField, livePreviewPlugin, distillAtomHoverExtension, livePreviewTheme]
		: [previewMetaField, highlightLinesField];
}
