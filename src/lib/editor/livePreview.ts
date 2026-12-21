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
import {
	Compartment,
	type Extension,
	RangeSetBuilder,
	StateEffect,
	StateField
} from '@codemirror/state';
import katex from 'katex';
import {
	findMathSpans,
	getMathSpansForLine,
	unicodeToLatex,
	getNotationRegistryVersion
} from '../math/notationRegistry.ts';
export { findMathSpans, unicodeToLatex };
import type { AtomInfo, TextPart } from '../lean/client.ts';
import {
	findStepNode,
	getStepAtPath,
	type BlockDocument,
	type ProjectedView
} from '../document/types.ts';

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
	richText?: TextPart[];
}

export type LineRole =
	| { kind: 'preamble' }
	| { kind: 'prose' }
	| { kind: 'remark' }
	| { kind: 'callout_header'; title: string; role?: string; defBody?: string }
	| { kind: 'callout_body'; isDef?: boolean }
	| { kind: 'notation_line'; symbol: string; latex?: string; isDef?: boolean }
	| { kind: 'lean_header' }
	| { kind: 'proof_divider' }
	| { kind: 'step_english' }
	| { kind: 'step_lean' }
	| {
			kind: 'detail';
			stepId?: string;
			detailId?: string;
			depth?: number;
			hasExpansion?: boolean;
			expanded?: boolean;
			isUnavailable?: boolean;
	  }
	| { kind: 'unresolved' };

export interface LivePreviewMeta {
	/** Structured line roles derived from `hybridDocument` projection (replaces regex line scanning). */
	lineRoles?: Map<number, LineRole>;
	/** Map from 0-based view line number -> 0-based hybrid .lean line (for Lean mathSpans lookup). */
	viewToHybridLine?: number[];
	/** Map from 0-based view line number -> step metadata (for fold toggle & hover). */
	lineSteps: Map<number, StepMeta>;
	/** Statement atoms keyed by 0-based view line number. */
	statementAtoms: Map<number, AtomInfo[]>;
	lineRichText?: Map<number, TextPart[]>;
	/** Callback when user clicks a step's fold/expand disclosure button. */
	onToggleExpand?: (stepId: string) => void;
	/** Callback when user clicks a nested detail's fold/expand button. */
	onToggleDetailExpand?: (stepId: string, detailId: string) => void;
	/** Optional live `Distill.resolveAtom` RPC callback for enriching hover tooltips. */
	onResolveAtom?: (atom: AtomInfo) => Promise<AtomInfo | null>;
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
	readonly raw: string;
	readonly latex?: string;
	readonly version: number;
	constructor(raw: string, latex?: string) {
		super();
		this.raw = raw;
		this.latex = latex;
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

function roleLabel(role?: string): { label: string; isDef: boolean } {
	switch (role) {
		case 'definition':
			return { label: 'Definition', isDef: true };
		case 'inductive':
			return { label: 'Inductive', isDef: true };
		case 'structure':
			return { label: 'Structure', isDef: true };
		case 'lemma':
			return { label: 'Lemma', isDef: false };
		case 'example':
			return { label: 'Example', isDef: false };
		default:
			return { label: 'Theorem', isDef: false };
	}
}

class TheoremHeaderWidget extends WidgetType {
	readonly title: string;
	readonly role: string;
	readonly body?: string;
	constructor(title: string, role = 'theorem', body?: string) {
		super();
		this.title = title;
		this.role = role;
		this.body = body;
	}
	eq(other: TheoremHeaderWidget): boolean {
		return other.title === this.title && other.role === this.role && other.body === this.body;
	}
	toDOM(): HTMLElement {
		const { label, isDef } = roleLabel(this.role);
		const wrap = document.createElement('span');
		wrap.className = 'cm-distill-theorem-title';
		const badge = document.createElement('span');
		badge.className = isDef
			? 'cm-distill-callout-badge cm-distill-callout-badge-def'
			: 'cm-distill-callout-badge';
		badge.textContent = label;
		const titleEl = document.createElement('strong');
		titleEl.textContent = this.title;
		wrap.append(badge, titleEl);
		if (this.body) {
			const b = document.createElement('span');
			b.className = 'cm-distill-def-inline-body';
			b.textContent = ' ' + this.body;
			wrap.append(b);
		}
		return wrap;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class RoleBadgeWidget extends WidgetType {
	readonly role: string;
	constructor(role = 'theorem') {
		super();
		this.role = role;
	}
	eq(other: RoleBadgeWidget): boolean {
		return other.role === this.role;
	}
	toDOM(): HTMLElement {
		const { label, isDef } = roleLabel(this.role);
		const badge = document.createElement('span');
		badge.className = isDef
			? 'cm-distill-callout-badge cm-distill-callout-badge-def cm-distill-callout-badge-editing'
			: 'cm-distill-callout-badge cm-distill-callout-badge-editing';
		badge.textContent = label;
		return badge;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class NotationLineWidget extends WidgetType {
	readonly symbol: string;
	readonly latex?: string;
	constructor(symbol: string, latex?: string) {
		super();
		this.symbol = symbol;
		this.latex = latex;
	}
	eq(other: NotationLineWidget): boolean {
		return other.symbol === this.symbol && other.latex === this.latex;
	}
	toDOM(): HTMLElement {
		const wrap = document.createElement('span');
		wrap.className = 'cm-distill-notation-chip';
		const badge = document.createElement('span');
		badge.className = 'cm-distill-notation-badge';
		badge.textContent = 'Notation';
		const sym = document.createElement('span');
		sym.className = 'cm-distill-notation-sym';
		if (this.latex) {
			const sampleTex = this.latex.replace(/#1/g, 'a').replace(/#2/g, 'b');
			try {
				katex.render(sampleTex, sym, { throwOnError: false, displayMode: false, strict: false });
			} catch {
				sym.textContent = this.symbol;
			}
		} else {
			sym.textContent = this.symbol;
		}
		wrap.append(badge, sym);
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
	private readonly label: string;
	private readonly tip: string;
	constructor(
		label = 'Admitted (sorry)',
		tip = 'This claim failed verification and was admitted as sorry so later steps could be checked.'
	) {
		super();
		this.label = label;
		this.tip = tip;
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
	private readonly unavailable: boolean;
	constructor(unavailable = false) {
		super();
		this.unavailable = unavailable;
	}
	eq(other: DetailPrefixWidget): boolean {
		return other.unavailable === this.unavailable;
	}
	toDOM(): HTMLElement {
		const span = document.createElement('span');
		if (this.unavailable) {
			span.className = 'cm-distill-implicit-badge cm-distill-unavail-badge';
			span.textContent = 'explanation unavailable';
			span.title = 'Automatic English detail could not be validated; showing raw Lean evidence.';
		} else {
			span.className = 'cm-distill-implicit-marker';
		}
		return span;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class StepFoldWidget extends WidgetType {
	readonly stepId: string;
	readonly expanded: boolean;
	readonly count: number;
	readonly onToggle?: (stepId: string) => void;
	constructor(
		stepId: string,
		expanded: boolean,
		count: number,
		onToggle?: (stepId: string) => void
	) {
		super();
		this.stepId = stepId;
		this.expanded = expanded;
		this.count = count;
		this.onToggle = onToggle;
	}
	eq(other: StepFoldWidget): boolean {
		return (
			other.stepId === this.stepId && other.expanded === this.expanded && other.count === this.count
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
		let handledDown = false;
		btn.addEventListener('mousedown', (e) => {
			e.preventDefault();
			e.stopPropagation();
			handledDown = true;
			this.onToggle?.(this.stepId);
		});
		btn.addEventListener('click', (e) => {
			e.preventDefault();
			e.stopPropagation();
			if (handledDown) {
				handledDown = false;
				return;
			}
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
	minFrom = line.from,
	hybridLine1Based?: number,
	richText?: TextPart[],
	atoms?: AtomInfo[]
) {
	const decos: Array<{ from: number; to: number; deco: Decoration }> = [];
	const mathRanges: Array<{ from: number; to: number }> = [];
	for (const span of getMathSpansForLine(line.number, line.text, hybridLine1Based, richText)) {
		const from = line.from + span.from;
		const to = line.from + span.to;
		if (from >= minFrom && !cursorInRange(view, from, to)) {
			mathRanges.push({ from, to });
			decos.push({
				from,
				to,
				deco: Decoration.replace({ widget: new KaTeXInlineWidget(span.raw, span.latex) })
			});
		}
	}
	if (atoms && atoms.length > 0) {
		const lowerLine = line.text.toLowerCase();
		const markedRanges: Array<{ from: number; to: number }> = [];
		for (const a of atoms) {
			const probe = a.title.trim().toLowerCase();
			if (probe.length < 2) continue;
			let idx = lowerLine.indexOf(probe);
			while (idx >= 0) {
				const end = idx + probe.length;
				const from = line.from + idx;
				const to = line.from + end;
				const leftOk = idx === 0 || !/[a-z0-9_]/i.test(line.text[idx - 1]);
				const rightOk = end >= line.text.length || !/[a-z0-9_]/i.test(line.text[end]);
				const overlapsMath = mathRanges.some((m) => m.from < to && from < m.to);
				const overlapsMark = markedRanges.some((m) => m.from < to && from < m.to);
				if (leftOk && rightOk && from >= minFrom && !overlapsMath && !overlapsMark) {
					markedRanges.push({ from, to });
					decos.push({ from, to, deco: Decoration.mark({ class: 'cm-distill-hoverable' }) });
				}
				idx = lowerLine.indexOf(probe, idx + 1);
			}
		}
	}
	decos.sort((a, b) => a.from - b.from || a.to - b.to);
	for (const d of decos) {
		builder.add(d.from, d.to, d.deco);
	}
}

function renderProseLineDecorations(
	builder: RangeSetBuilder<Decoration>,
	view: EditorView,
	line: { from: number; to: number; text: string },
	hlClass: string
) {
	const text = line.text;
	const hMatch = text.match(/^(#{1,3})\s+/);
	const cls = hMatch ? `cm-distill-prose-h${hMatch[1].length}` : 'cm-distill-prose-body';
	builder.add(line.from, line.from, Decoration.line({ class: `${cls}${hlClass}` }));
	if (cursorInRange(view, line.from, line.to)) return;
	const decos: Array<{ from: number; to: number; deco: Decoration }> = [];
	let scanStart = 0;
	if (hMatch) {
		decos.push({ from: line.from, to: line.from + hMatch[0].length, deco: Decoration.replace({}) });
		scanStart = hMatch[0].length;
	}
	const sub = text.slice(scanStart);
	const mdRe = /\$([^$\n]+)\$|\*\*([^*\n]+)\*\*|\*([^*\n]+)\*/g;
	let m: RegExpExecArray | null;
	while ((m = mdRe.exec(sub)) !== null) {
		const f = line.from + scanStart + m.index;
		const t = f + m[0].length;
		if (m[1])
			decos.push({
				from: f,
				to: t,
				deco: Decoration.replace({ widget: new KaTeXInlineWidget(m[0], m[1].trim()) })
			});
		else if (m[2]) {
			decos.push({ from: f, to: f + 2, deco: Decoration.replace({}) });
			decos.push({
				from: f + 2,
				to: t - 2,
				deco: Decoration.mark({ class: 'cm-distill-prose-bold' })
			});
			decos.push({ from: t - 2, to: t, deco: Decoration.replace({}) });
		} else if (m[3]) {
			decos.push({ from: f, to: f + 1, deco: Decoration.replace({}) });
			decos.push({
				from: f + 1,
				to: t - 1,
				deco: Decoration.mark({ class: 'cm-distill-prose-italic' })
			});
			decos.push({ from: t - 1, to: t, deco: Decoration.replace({}) });
		}
	}
	decos.sort((a, b) => a.from - b.from || a.to - b.to);
	for (const d of decos) builder.add(d.from, d.to, d.deco);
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
		if (trimmed === '') continue;
		if (!role) {
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: `cm-distill-preamble-comment${hlClass}` })
			);
			if (
				!trimmed.startsWith('--') &&
				!trimmed.startsWith('import ') &&
				!trimmed.startsWith('open ')
			) {
				addInlineMath(builder, view, line, line.from, undefined);
			}
			continue;
		}
		const hybridLine1 =
			meta.viewToHybridLine?.[zeroLine] !== undefined
				? meta.viewToHybridLine[zeroLine] + 1
				: line.number;
		switch (role.kind) {
			case 'prose':
				renderProseLineDecorations(builder, view, line, hlClass);
				break;
			case 'remark':
				builder.add(
					line.from,
					line.from,
					Decoration.line({ class: `cm-distill-remark-line${hlClass}` })
				);
				addInlineMath(
					builder,
					view,
					line,
					line.from,
					hybridLine1,
					stepMeta?.richText ?? meta.lineRichText?.get(zeroLine),
					stepMeta?.atoms
				);
				break;
			case 'callout_header': {
				const isDef = roleLabel(role.role).isDef;
				const hdrCls = isDef ? 'cm-distill-def-header' : 'cm-distill-callout-header';
				builder.add(line.from, line.from, Decoration.line({ class: `${hdrCls}${hlClass}` }));
				if (!cursorInRange(view, line.from, line.to)) {
					builder.add(
						line.from,
						line.to,
						Decoration.replace({
							widget: new TheoremHeaderWidget(role.title, role.role, role.defBody)
						})
					);
				} else {
					builder.add(
						line.from,
						line.from,
						Decoration.widget({ widget: new RoleBadgeWidget(role.role), side: -1 })
					);
				}
				break;
			}
			case 'notation_line': {
				const bodyCls = role.isDef ? 'cm-distill-def-body' : 'cm-distill-callout-body';
				builder.add(line.from, line.from, Decoration.line({ class: `${bodyCls}${hlClass}` }));
				if (!cursorInRange(view, line.from, line.to)) {
					const indentLen = text.length - text.trimStart().length;
					builder.add(
						line.from + indentLen,
						line.to,
						Decoration.replace({ widget: new NotationLineWidget(role.symbol, role.latex) })
					);
				} else {
					addInlineMath(
						builder,
						view,
						line,
						line.from,
						hybridLine1,
						meta.lineRichText?.get(zeroLine),
						meta.statementAtoms.get(zeroLine)
					);
				}
				break;
			}
			case 'callout_body': {
				const bodyCls = role.isDef ? 'cm-distill-def-body' : 'cm-distill-callout-body';
				builder.add(line.from, line.from, Decoration.line({ class: `${bodyCls}${hlClass}` }));
				addInlineMath(
					builder,
					view,
					line,
					line.from,
					hybridLine1,
					meta.lineRichText?.get(zeroLine),
					meta.statementAtoms.get(zeroLine)
				);
				break;
			}
			case 'proof_divider':
				builder.add(
					line.from,
					line.from,
					Decoration.line({ class: `cm-distill-proof-divider${hlClass}` })
				);
				if (!cursorInRange(view, line.from, line.to)) {
					builder.add(line.from, line.to, Decoration.replace({ widget: new ProofHeadingWidget() }));
				}
				break;
			case 'lean_header':
				builder.add(
					line.from,
					line.from,
					Decoration.line({ class: `cm-distill-step-lean${hlClass}` })
				);
				break;
			case 'unresolved':
				builder.add(
					line.from,
					line.from,
					Decoration.line({ class: `cm-distill-unresolved-line${hlClass}` })
				);
				addInlineMath(
					builder,
					view,
					line,
					line.from,
					hybridLine1,
					stepMeta?.richText ?? meta.lineRichText?.get(zeroLine),
					stepMeta?.atoms
				);
				break;
			case 'detail': {
				const indentLen = text.length - text.trimStart().length;
				const isUnavail = Boolean(role.isUnavailable);
				const depthCls = (role.depth ?? 1) > 1 ? ' cm-distill-implicit-detail-nested' : '';
				const detailCls =
					(isUnavail
						? 'cm-distill-implicit-detail cm-distill-implicit-detail-unavail'
						: 'cm-distill-implicit-detail') + depthCls;
				builder.add(line.from, line.from, Decoration.line({ class: `${detailCls}${hlClass}` }));
				const prefixStart = line.from + indentLen;
				if (role.hasExpansion && role.stepId && role.detailId) {
					const sid = role.stepId;
					const did = role.detailId;
					builder.add(
						prefixStart,
						prefixStart,
						Decoration.widget({
							widget: new StepFoldWidget(did, Boolean(role.expanded), 1, () =>
								meta.onToggleDetailExpand?.(sid, did)
							),
							side: -1
						})
					);
				}
				builder.add(
					prefixStart,
					prefixStart,
					Decoration.widget({ widget: new DetailPrefixWidget(isUnavail), side: -1 })
				);
				if (!isUnavail)
					addInlineMath(
						builder,
						view,
						line,
						prefixStart,
						undefined,
						meta.lineRichText?.get(zeroLine),
						meta.statementAtoms.get(zeroLine)
					);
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
				const extra =
					(stepMeta?.unresolved ? ' cm-distill-step-unresolved' : '') +
					(stepMeta?.admitted ? ' cm-distill-step-admitted' : '');
				builder.add(line.from, line.from, Decoration.line({ class: baseCls + extra + hlClass }));
				if (stepMeta?.hasDetails) {
					const widgetPos = line.from + (text.length - text.trimStart().length);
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
				if (role.kind === 'step_english')
					addInlineMath(
						builder,
						view,
						line,
						line.from,
						hybridLine1,
						stepMeta?.richText ?? meta.lineRichText?.get(zeroLine),
						stepMeta?.atoms
					);
				if (stepMeta?.admitted) {
					builder.add(
						line.to,
						line.to,
						Decoration.widget({ widget: new AdmittedBadgeWidget(), side: 1 })
					);
				} else if (stepMeta?.verifiedGivenAdmitted && stepMeta.verifiedGivenAdmitted.length > 0) {
					const nums = stepMeta.verifiedGivenAdmitted;
					const lbl =
						nums.length === 1
							? `verified given admitted step ${nums[0]}`
							: `verified given admitted steps ${nums.join(', ')}`;
					builder.add(
						line.to,
						line.to,
						Decoration.widget({
							widget: new AdmittedBadgeWidget(
								lbl,
								'This step checked only because it relies on an earlier admitted step.'
							),
							side: 1
						})
					);
				}
				break;
			}
			default:
				builder.add(
					line.from,
					line.from,
					Decoration.line({ class: `cm-distill-preamble-comment${hlClass}` })
				);
				break;
		}
	}

	return builder.finish();
}

function readableDeclTitle(decl: { declName?: string; title?: string }): string {
	if (decl.title && decl.title.trim().length > 0) return decl.title.trim();
	if (decl.declName && decl.declName !== '_example') {
		const shortName = decl.declName.split('.').pop() ?? decl.declName;
		return shortName.split('_').join(' ');
	}
	return 'Untitled';
}

function extractDefInlineBody(line: string): string | undefined {
	const parts = line
		.trim()
		.split(' ')
		.filter((p) => p.length > 0);
	let i = 0;
	if (parts[i] === 'distill') i++;
	if (parts[i] === 'def' || parts[i] === 'inductive' || parts[i] === 'structure') {
		i += 2;
		if (i < parts.length) return parts.slice(i).join(' ');
	}
	return undefined;
}

/** Build structured `LivePreviewMeta` directly from a `BlockDocument` and its projected view. */
export function buildPreviewMeta(
	doc: BlockDocument,
	proj: ProjectedView,
	onToggleExpand?: (stepId: string) => void,
	onToggleDetailExpand?: (stepId: string, detailId: string) => void,
	onResolveAtom?: (atom: AtomInfo) => Promise<AtomInfo | null>
): LivePreviewMeta {
	const lineRoles = new Map<number, LineRole>();
	const lineSteps = new Map<number, StepMeta>();
	const statementAtoms = new Map<number, AtomInfo[]>();
	const lineRichText = new Map<number, TextPart[]>();
	const lines = proj.lines;

	for (let vl = 0; vl < proj.owners.length; vl++) {
		const owner = proj.owners[vl];
		const text = lines[vl] ?? '';
		if (owner.kind === 'prose') {
			lineRoles.set(vl, { kind: 'prose' });
			continue;
		}
		if (owner.kind === 'prelude') {
			lineRoles.set(vl, { kind: 'preamble' });
			continue;
		}
		const block = doc.blocks[owner.blockIdx];
		if (!block) continue;
		if (block.kind === 'remark') {
			lineRoles.set(vl, { kind: 'remark' });
			continue;
		}
		if (block.kind !== 'declaration') continue;
		const decl = block;

		if (owner.kind === 'detail') {
			const st = owner.stepPath ? getStepAtPath(decl.steps, owner.stepPath) : undefined;
			const detNode = st && owner.detailId ? findStepNode(st.children, owner.detailId) : undefined;
			if (detNode?.richText) {
				statementAtoms.set(vl, extractAtomsFromRichText(detNode.richText));
				lineRichText.set(vl, detNode.richText);
			}
			lineRoles.set(vl, {
				kind: 'detail',
				stepId: owner.stepId,
				detailId: owner.detailId,
				depth: owner.detailDepth ?? 1,
				hasExpansion: Boolean(
					detNode?.hasExpansion || (detNode?.children && detNode.children.length > 0)
				),
				expanded: Boolean(detNode?.expanded),
				isUnavailable: owner.detailKind === 'explanation_unavailable'
			});
			continue;
		}

		if (owner.kind === 'header') {
			if (decl.statementRichText) {
				statementAtoms.set(vl, extractAtomsFromRichText(decl.statementRichText));
				lineRichText.set(vl, decl.statementRichText);
			}
			const isFirstHeaderLine =
				vl === 0 ||
				proj.owners[vl - 1]?.kind !== 'header' ||
				proj.owners[vl - 1]?.blockId !== owner.blockId;
			if (decl.headerLanguage === 'english' || Boolean(decl.englishHeaderLines?.length)) {
				const dRole = decl.role ?? 'theorem';
				const isDef = roleLabel(dRole).isDef;
				if (text.trim() === 'proof') {
					lineRoles.set(vl, { kind: 'proof_divider' });
				} else if (isFirstHeaderLine) {
					lineRoles.set(vl, {
						kind: 'callout_header',
						title: readableDeclTitle(decl),
						role: dRole,
						defBody: isDef ? extractDefInlineBody(text) : undefined
					});
				} else {
					const matchedNot = decl.attachedNotations?.find((n) => text.includes(`"${n.symbol}"`));
					if (matchedNot) {
						lineRoles.set(vl, {
							kind: 'notation_line',
							symbol: matchedNot.symbol,
							latex: matchedNot.latex,
							isDef
						});
					} else {
						lineRoles.set(vl, { kind: 'callout_body', isDef });
					}
				}
			} else {
				lineRoles.set(vl, { kind: 'lean_header' });
			}
			continue;
		}

		if ((owner.kind === 'step' || owner.kind === 'remark') && owner.stepPath) {
			const st = getStepAtPath(decl.steps, owner.stepPath);
			if (!st) continue;
			const isFirstLine = vl === 0 || proj.owners[vl - 1].stepId !== st.id;
			const generatedDetails = st.children.filter((c) => c.origin === 'generated');
			lineSteps.set(vl, {
				stepId: st.id,
				hasDetails: isFirstLine && (generatedDetails.length > 0 || Boolean(st.hasExpansion)),
				detailCount: Math.max(generatedDetails.length, st.hasExpansion ? 1 : 0),
				expanded: st.expanded,
				unresolved: st.status === 'error' || st.status === 'unresolved',
				admitted: st.status === 'admitted',
				verifiedGivenAdmitted: st.verifiedGivenAdmitted,
				errorMessage: st.errorMessage,
				atoms: extractAtomsFromRichText(st.richText),
				richText: st.richText
			});
			if (owner.kind === 'remark') {
				lineRoles.set(vl, { kind: 'remark' });
			} else if (text.trimStart().startsWith('⋯ [unresolved]')) {
				lineRoles.set(vl, { kind: 'unresolved' });
			} else {
				lineRoles.set(vl, {
					kind:
						st.language === 'english' || Boolean(st.englishLines?.length)
							? 'step_english'
							: 'step_lean'
				});
			}
		} else if (owner.kind === 'step' && decl.inlineTermEnglishLines?.length) {
			// Inline term-proof English summary
			if (decl.inlineTermRichText) {
				statementAtoms.set(vl, extractAtomsFromRichText(decl.inlineTermRichText));
				lineRichText.set(vl, decl.inlineTermRichText);
			}
			lineRoles.set(vl, { kind: 'step_english' });
		}
	}

	return {
		lineRoles,
		viewToHybridLine: proj.viewToHybridLine,
		lineSteps,
		statementAtoms,
		lineRichText,
		onToggleExpand,
		onToggleDetailExpand,
		onResolveAtom
	};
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
		if (atoms.length === 0) return null;
		const lineText = line.text;
		const offset = pos - line.from;
		const lowerLine = lineText.toLowerCase();
		// Token-level matching: check exact atom phrase/symbol occurrences containing `offset` first
		let matched: AtomInfo | undefined;
		let tokStart = offset;
		let tokEnd = offset;
		const candidates: Array<{ atom: AtomInfo; from: number; to: number; score: number }> = [];
		for (const a of atoms) {
			const probes = [a.title, a.leanName?.split('.').pop() ?? ''].filter(
				(s) => s.trim().length > 0
			);
			for (const rawProbe of probes) {
				const probe = rawProbe.trim().toLowerCase();
				let idx = lowerLine.indexOf(probe);
				while (idx >= 0) {
					const end = idx + probe.length;
					const leftOk = idx === 0 || !/[a-z0-9_]/i.test(lineText[idx - 1]);
					const rightOk = end >= lineText.length || !/[a-z0-9_]/i.test(lineText[end]);
					if (leftOk && rightOk && offset >= idx && offset <= end) {
						candidates.push({ atom: a, from: idx, to: end, score: probe.length });
					}
					idx = lowerLine.indexOf(probe, idx + 1);
				}
			}
		}
		if (candidates.length > 0) {
			candidates.sort((a, b) => b.score - a.score);
			matched = candidates[0].atom;
			tokStart = candidates[0].from;
			tokEnd = candidates[0].to;
		} else {
			// KaTeX widget & math symbol fallback: when hovering a KaTeX span, pos may land at its boundary
			const hybridLine1 =
				meta.viewToHybridLine?.[zeroLine] !== undefined
					? meta.viewToHybridLine[zeroLine] + 1
					: line.number;
			const mSpans = getMathSpansForLine(
				line.number,
				lineText,
				hybridLine1,
				stepMeta?.richText ?? meta.lineRichText?.get(zeroLine)
			);
			const hitSpan = mSpans.find((sp) => offset >= sp.from && offset <= sp.to);
			if (hitSpan) {
				const rawSpan = hitSpan.raw;
				matched =
					atoms.find((a) => a.title === rawSpan || (a.leanSignature ?? '').includes(rawSpan)) ??
					atoms.find((a) => rawSpan.includes(a.title) && a.title.length >= 1) ??
					atoms.find(
						(a) => a.kind === 'hypothesis' || a.kind === 'variable' || a.kind === 'definition'
					);
				tokStart = hitSpan.from;
				tokEnd = hitSpan.to;
			}
		}
		if (!matched) return null;
		const resolveAtomCb = meta.onResolveAtom;
		return {
			pos: line.from + tokStart,
			end: line.from + Math.max(tokEnd, tokStart + 1),
			above: false,
			create() {
				const dom = document.createElement('div');
				dom.className = 'cm-distill-hover-card';
				if (matched) {
					const renderAtomBody = (atom: AtomInfo) => {
						const existing = dom.querySelector('.cm-distill-hover-atom-body');
						if (existing) existing.remove();
						const body = document.createElement('div');
						body.className = 'cm-distill-hover-atom-body';
						const hdr = document.createElement('div');
						hdr.className = 'cm-distill-hover-header';
						const badge = document.createElement('span');
						badge.className = `cm-distill-hover-kind kind-${atom.kind}`;
						badge.textContent = atom.kind;
						const title = document.createElement('strong');
						title.textContent = atom.title;
						hdr.append(badge, title);
						body.appendChild(hdr);
						if (atom.leanSignature) {
							const sig = document.createElement('pre');
							sig.className = 'cm-distill-hover-sig';
							sig.textContent = atom.leanSignature;
							body.appendChild(sig);
						}
						if (atom.summary) {
							const sum = document.createElement('div');
							sum.className = 'cm-distill-hover-summary';
							sum.appendChild(renderRichTooltipContent(atom.summary));
							body.appendChild(sum);
						}
						dom.appendChild(body);
					};
					renderAtomBody(matched);
					if (matched.leanName && resolveAtomCb) {
						void resolveAtomCb(matched).then((enriched) => {
							if (enriched && dom.isConnected) renderAtomBody(enriched);
						});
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

const livePreviewTheme = EditorView.theme({});

export const livePreviewCompartment = new Compartment();

/** CodeMirror 6 extension rendering inline KaTeX/math live-preview widgets while keeping raw source editable. */
export function livePreviewExtension(enabled = true): Extension {
	return enabled
		? [
				previewMetaField,
				highlightLinesField,
				livePreviewPlugin,
				distillAtomHoverExtension,
				livePreviewTheme
			]
		: [previewMetaField, highlightLinesField];
}
