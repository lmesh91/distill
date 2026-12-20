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
import { findMathSpans, getMathSpansForLine, unicodeToLatex, getNotationRegistryVersion } from './notationRegistry.ts';
export { findMathSpans, unicodeToLatex };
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
	admitted?: boolean;
	verifiedGivenAdmitted?: number[];
	errorMessage?: string;
	atoms: AtomInfo[];
}

export type LineRole =
	| { kind: 'preamble' }
	| { kind: 'callout_header'; title: string }
	| { kind: 'callout_body' }
	| { kind: 'lean_header' }
	| { kind: 'proof_divider' }
	| { kind: 'step_english' }
	| { kind: 'step_lean' }
	| { kind: 'detail' }
	| { kind: 'unresolved' };

export interface LivePreviewMeta {
	/** Structured line roles derived from `hybridDocument` projection (replaces regex line scanning). */
	lineRoles?: Map<number, LineRole>;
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

class KaTeXInlineWidget extends WidgetType {
	readonly version: number;
	constructor(
		readonly raw: string,
		readonly latex?: string
	) {
		super();
		this.version = getNotationRegistryVersion();
	}
	eq(other: KaTeXInlineWidget): boolean {
		return other.raw === this.raw && other.latex === this.latex && other.version === this.version;
	}
	toDOM(): HTMLElement {
		const span = document.createElement('span');
		span.className = 'cm-distill-katex';
		try {
			katex.render(this.latex ?? unicodeToLatex(this.raw), span, {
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


class AdmittedBadgeWidget extends WidgetType {
	constructor(private readonly label: string = 'Admitted (sorry)', private readonly tip: string = 'This claim failed verification and was admitted as sorry so later steps could be checked.') {
		super();
	}
	toDOM(): HTMLElement {
		const span = document.createElement('span');
		span.className = 'cm-distill-admitted-badge';
		span.textContent = this.label;
		span.title = this.tip;
		return span;
	}
	eq(other: AdmittedBadgeWidget): boolean {
		return other.label === this.label;
	}
	ignoreEvent(): boolean {
		return true;
	}
}

class DetailPrefixWidget extends WidgetType {
	constructor(private readonly unavailable = false) {
		super();
	}
	eq(other: DetailPrefixWidget): boolean {
		return other.unavailable === this.unavailable;
	}
	toDOM(): HTMLElement {
		const span = document.createElement('span');
		span.className = this.unavailable
			? 'cm-distill-implicit-badge cm-distill-unavail-badge'
			: 'cm-distill-implicit-badge';
		span.textContent = this.unavailable ? 'explanation unavailable' : 'detail';
		if (this.unavailable) {
			span.title = 'Automatic English detail could not be validated; showing raw Lean evidence.';
		}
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

function addInlineMath(
	builder: RangeSetBuilder<Decoration>,
	view: EditorView,
	line: { number: number; from: number; text: string },
	minFrom = line.from
) {
	for (const span of getMathSpansForLine(line.number, line.text)) {
		const from = line.from + span.from;
		const to = line.from + span.to;
		if (from >= minFrom && !cursorInRange(view, from, to)) {
			builder.add(from, to, Decoration.replace({ widget: new KaTeXInlineWidget(span.raw, span.latex) }));
		}
	}
}

function buildLivePreviewDecorations(view: EditorView): DecorationSet {
	const builder = new RangeSetBuilder<Decoration>();
	const doc = view.state.doc;
	const meta = view.state.field(previewMetaField);
	const hlLines = new Set(view.state.field(highlightLinesField));

	for (let lineNo = 1; lineNo <= doc.lines; lineNo++) {
		const line = doc.line(lineNo);
		const zeroLine = lineNo - 1;
		const text = line.text;
		const trimmed = text.trim();
		const hlClass = hlLines.has(zeroLine) ? ' cm-distill-hover-hl' : '';
		const role = meta.lineRoles?.get(zeroLine);
		const stepMeta = meta.lineSteps.get(zeroLine);

		if (!role || trimmed === '') {
			if (trimmed !== '') {
				builder.add(line.from, line.from, Decoration.line({ class: `cm-distill-preamble-comment${hlClass}` }));
			}
			continue;
		}

		switch (role.kind) {
			case 'callout_header':
				builder.add(line.from, line.from, Decoration.line({ class: `cm-distill-callout-header${hlClass}` }));
				if (!cursorInRange(view, line.from, line.to)) {
					builder.add(line.from, line.to, Decoration.replace({ widget: new TheoremHeaderWidget(role.title) }));
				}
				break;
			case 'callout_body':
				builder.add(line.from, line.from, Decoration.line({ class: `cm-distill-callout-body${hlClass}` }));
				addInlineMath(builder, view, line);
				break;
			case 'proof_divider':
				builder.add(line.from, line.from, Decoration.line({ class: `cm-distill-proof-divider${hlClass}` }));
				if (!cursorInRange(view, line.from, line.to)) {
					builder.add(line.from, line.to, Decoration.replace({ widget: new ProofHeadingWidget() }));
				}
				break;
			case 'lean_header':
				builder.add(line.from, line.from, Decoration.line({ class: `cm-distill-step-lean${hlClass}` }));
				break;
			case 'unresolved':
				builder.add(line.from, line.from, Decoration.line({ class: `cm-distill-unresolved-line${hlClass}` }));
				break;
			case 'detail': {
				const indentLen = text.length - text.trimStart().length;
				const tagEndIdx = text.indexOf(']', indentLen);
				const isUnavail = tagEndIdx >= 0 && text.slice(indentLen, tagEndIdx + 1).includes('explanation unavailable');
				const detailCls = isUnavail ? 'cm-distill-implicit-detail cm-distill-implicit-detail-unavail' : 'cm-distill-implicit-detail';
				builder.add(line.from, line.from, Decoration.line({ class: `${detailCls}${hlClass}` }));
				const prefixStart = line.from + indentLen;
				const prefixEnd = tagEndIdx >= 0 ? line.from + tagEndIdx + 1 : prefixStart;
				if (prefixEnd > prefixStart && !cursorInRange(view, prefixStart, prefixEnd)) {
					builder.add(prefixStart, prefixEnd, Decoration.replace({ widget: new DetailPrefixWidget(isUnavail) }));
				}
				if (!isUnavail) addInlineMath(builder, view, line, prefixEnd);
				break;
			}
			case 'step_english':
			case 'step_lean': {
				const isComment = trimmed.startsWith('--');
				const baseCls = isComment
					? 'cm-distill-preamble-comment'
					: role.kind === 'step_english'
						? 'cm-distill-step-english'
						: 'cm-distill-step-lean';
				const extra = (stepMeta?.unresolved ? ' cm-distill-step-unresolved' : '') + (stepMeta?.admitted ? ' cm-distill-step-admitted' : '');
				builder.add(line.from, line.from, Decoration.line({ class: baseCls + extra + hlClass }));
				if (stepMeta?.hasDetails) {
					const widgetPos = line.from + (text.length - text.trimStart().length);
					builder.add(
						widgetPos,
						widgetPos,
						Decoration.widget({
							widget: new StepFoldWidget(stepMeta.stepId, stepMeta.expanded, stepMeta.detailCount, meta.onToggleExpand),
							side: -1
						})
					);
				}
				if (role.kind === 'step_english') addInlineMath(builder, view, line);
				if (stepMeta?.admitted) {
					builder.add(line.to, line.to, Decoration.widget({ widget: new AdmittedBadgeWidget(), side: 1 }));
				} else if (stepMeta?.verifiedGivenAdmitted && stepMeta.verifiedGivenAdmitted.length > 0) {
					const nums = stepMeta.verifiedGivenAdmitted;
					const lbl = nums.length === 1 ? `verified given admitted step ${nums[0]}` : `verified given admitted steps ${nums.join(', ')}`;
					builder.add(line.to, line.to, Decoration.widget({ widget: new AdmittedBadgeWidget(lbl, 'This step checked only because it relies on an earlier admitted step.'), side: 1 }));
				}
				break;
			}
			default:
				builder.add(line.from, line.from, Decoration.line({ class: `cm-distill-preamble-comment${hlClass}` }));
				break;
		}
	}

	return builder.finish();
}

/** Build structured `LivePreviewMeta` directly from a `HybridDocument` and its projected view. */
export function buildPreviewMeta(
	hybrid: { declarations: Array<{ title?: string; headerOrigin?: string; englishHeaderLines?: string[] | null; statementRichText?: TextPart[]; steps: Array<{ id: string; origin: string; englishLines?: string[] | null; details: unknown[]; expanded: boolean; unresolved: boolean; admitted?: boolean; verifiedGivenAdmitted?: number[]; errorMessage?: string; richText?: TextPart[] }> }> },
	proj: { text: string; owners: Array<{ kind: string; declIdx?: number; stepIdx?: number; stepId?: string }> },
	onToggleExpand?: (stepId: string) => void
): LivePreviewMeta {
	const lineRoles = new Map<number, LineRole>();
	const lineSteps = new Map<number, StepMeta>();
	const statementAtoms = new Map<number, AtomInfo[]>();
	const lines = proj.text.split('\n');

	for (let vl = 0; vl < proj.owners.length; vl++) {
		const owner = proj.owners[vl];
		const text = lines[vl] ?? '';
		if (owner.kind === 'preamble') {
			lineRoles.set(vl, { kind: 'preamble' });
			continue;
		}
		if (owner.kind === 'proof_divider') {
			lineRoles.set(vl, { kind: 'proof_divider' });
			continue;
		}
		if (owner.kind === 'detail') {
			lineRoles.set(vl, { kind: 'detail' });
			continue;
		}
		if (owner.declIdx === undefined) continue;
		const decl = hybrid.declarations[owner.declIdx];
		if (!decl) continue;

		if (owner.kind === 'header') {
			if (decl.statementRichText) statementAtoms.set(vl, extractAtomsFromRichText(decl.statementRichText));
			const isFirstHeaderLine = vl === 0 || proj.owners[vl - 1]?.kind !== 'header' || proj.owners[vl - 1]?.declIdx !== owner.declIdx;
			if (decl.headerOrigin === 'english' || Boolean(decl.englishHeaderLines?.length)) {
				lineRoles.set(vl, text.trim() === 'proof' ? { kind: 'proof_divider' } : isFirstHeaderLine ? { kind: 'callout_header', title: decl.title || text.trim() } : { kind: 'callout_body' });
			} else {
				lineRoles.set(vl, { kind: 'lean_header' });
			}
		} else if (owner.kind === 'step' && owner.stepIdx !== undefined) {
			const st = decl.steps[owner.stepIdx];
			if (!st) continue;
			const isFirstLine = vl === 0 || proj.owners[vl - 1].stepId !== st.id;
			lineSteps.set(vl, {
				stepId: st.id,
				hasDetails: isFirstLine && st.details.length > 0,
				detailCount: st.details.length,
				expanded: st.expanded,
				unresolved: st.unresolved,
				admitted: Boolean(st.admitted),
				verifiedGivenAdmitted: st.verifiedGivenAdmitted,
				errorMessage: st.errorMessage,
				atoms: extractAtomsFromRichText(st.richText)
			});
			if (text.trimStart().startsWith('⋯ [unresolved]')) {
				lineRoles.set(vl, { kind: 'unresolved' });
			} else {
				lineRoles.set(vl, { kind: st.origin === 'english' || Boolean(st.englishLines?.length) ? 'step_english' : 'step_lean' });
			}
		}
	}

	return { lineRoles, lineSteps, statementAtoms, onToggleExpand };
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
		notationVersion: number;

		constructor(view: EditorView) {
			this.notationVersion = getNotationRegistryVersion();
			this.decorations = buildLivePreviewDecorations(view);
		}

		update(update: ViewUpdate) {
			const curVer = getNotationRegistryVersion();
			if (
				curVer !== this.notationVersion ||
				update.docChanged ||
				update.selectionSet ||
				update.focusChanged ||
				update.viewportChanged ||
				update.transactions.some((tr) =>
					tr.effects.some((e) => e.is(setPreviewMetaEffect) || e.is(setHighlightLinesEffect))
				)
			) {
				this.notationVersion = curVer;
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
	'.cm-distill-step-admitted': {
		backgroundColor: 'color-mix(in srgb, #d97706 11%, transparent)',
		borderLeft: '3px solid #d97706',
		paddingLeft: '8px'
	},
	'.cm-distill-admitted-badge': {
		display: 'inline-block',
		marginLeft: '8px',
		padding: '1px 7px',
		borderRadius: '999px',
		fontFamily: 'var(--font-body)',
		fontSize: '0.68rem',
		fontWeight: '700',
		textTransform: 'uppercase',
		letterSpacing: '0.03em',
		backgroundColor: 'color-mix(in srgb, #d97706 18%, transparent)',
		color: '#b45309',
		verticalAlign: 'middle'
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
	'.cm-distill-unavail-badge': {
		backgroundColor: 'color-mix(in srgb, #d97706 16%, transparent)',
		color: '#b45309'
	},
	'.cm-distill-implicit-detail-unavail': {
		fontFamily: 'var(--font-mono)',
		fontSize: '0.84em',
		borderLeft: '2px solid #d97706',
		paddingLeft: '8px'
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
