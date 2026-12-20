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
	| { kind: 'callout_header'; title: string; role?: string }
	| { kind: 'callout_body'; isDef?: boolean }
	| { kind: 'lean_header' }
	| { kind: 'proof_divider' }
	| { kind: 'step_english' }
	| { kind: 'step_lean' }
	| { kind: 'detail'; stepId?: string; detailId?: string; depth?: number; hasExpansion?: boolean; expanded?: boolean }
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
	constructor(
		readonly title: string,
		readonly role: string = 'theorem'
	) {
		super();
	}
	eq(other: TheoremHeaderWidget): boolean {
		return other.title === this.title && other.role === this.role;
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
		return wrap;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class RoleBadgeWidget extends WidgetType {
	constructor(readonly role: string = 'theorem') {
		super();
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
	constructor(
		readonly symbol: string,
		readonly latex?: string
	) {
		super();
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
	minFrom = line.from,
	hybridLine1Based?: number
) {
	for (const span of getMathSpansForLine(line.number, line.text, hybridLine1Based)) {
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

		const hybridLine1 =
			meta.viewToHybridLine?.[zeroLine] !== undefined
				? meta.viewToHybridLine[zeroLine] + 1
				: line.number;

		switch (role.kind) {
			case 'callout_header': {
				const isDef = roleLabel(role.role).isDef;
				const hdrCls = isDef ? 'cm-distill-def-header' : 'cm-distill-callout-header';
				builder.add(line.from, line.from, Decoration.line({ class: `${hdrCls}${hlClass}` }));
				if (!cursorInRange(view, line.from, line.to)) {
					builder.add(line.from, line.to, Decoration.replace({ widget: new TheoremHeaderWidget(role.title, role.role) }));
				} else {
					builder.add(line.from, line.from, Decoration.widget({ widget: new RoleBadgeWidget(role.role), side: -1 }));
				}
				break;
			}
			case 'callout_body': {
				const bodyCls = role.isDef ? 'cm-distill-def-body' : 'cm-distill-callout-body';
				builder.add(line.from, line.from, Decoration.line({ class: `${bodyCls}${hlClass}` }));
				const notMatch = trimmed.match(/^(?:(?:prefix|postfix)\s+)?(?:notation|symbol)\s+"([^"]+)"(?:.*?in\s+LaTeX\s+"([^"]+)")?/);
				if (notMatch && !cursorInRange(view, line.from, line.to)) {
					const indentLen = text.length - text.trimStart().length;
					builder.add(
						line.from + indentLen,
						line.to,
						Decoration.replace({ widget: new NotationLineWidget(notMatch[1], notMatch[2]) })
					);
				} else {
					addInlineMath(builder, view, line, line.from, hybridLine1);
				}
				break;
			}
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
				const depthCls = (role.depth ?? 1) > 1 ? ' cm-distill-implicit-detail-nested' : '';
				const detailCls = (isUnavail ? 'cm-distill-implicit-detail cm-distill-implicit-detail-unavail' : 'cm-distill-implicit-detail') + depthCls;
				builder.add(line.from, line.from, Decoration.line({ class: `${detailCls}${hlClass}` }));
				const prefixStart = line.from + indentLen;
				const prefixEnd = tagEndIdx >= 0 ? line.from + tagEndIdx + 1 : prefixStart;
				if (role.hasExpansion && role.stepId && role.detailId) {
					const sid = role.stepId;
					const did = role.detailId;
					builder.add(
						prefixStart,
						prefixStart,
						Decoration.widget({
							widget: new StepFoldWidget(did, Boolean(role.expanded), 1, () => meta.onToggleDetailExpand?.(sid, did)),
							side: -1
						})
					);
				}
				if (prefixEnd > prefixStart && !cursorInRange(view, prefixStart, prefixEnd)) {
					builder.add(prefixStart, prefixEnd, Decoration.replace({ widget: new DetailPrefixWidget(isUnavail) }));
				}
				if (!isUnavail) addInlineMath(builder, view, line, prefixEnd, hybridLine1);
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
				if (role.kind === 'step_english') addInlineMath(builder, view, line, line.from, hybridLine1);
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
function deriveReadableTitle(
	decl: { declName?: string; title?: string; role?: string },
	rawLine: string
): string {
	if (decl.title && decl.title.trim().length > 0) return decl.title.trim();
	if (decl.declName && decl.declName !== '_example') {
		const shortName = decl.declName.split('.').pop() ?? decl.declName;
		return shortName.replace(/_/g, ' ');
	}
	const stripped = rawLine
		.trim()
		.replace(/^(?:distill\s+)?(?:theorem|lemma|example|def|inductive|structure)\s+/i, '')
		.replace(/\s*(?:\(|\{|:|\bwhere\b).*$/, '')
		.trim();
	return stripped ? stripped.replace(/_/g, ' ') : 'Untitled';
}

function inferDeclRole(decl: { role?: string }, rawLine: string): string {
	if (decl.role) return decl.role;
	const m = rawLine.trim().match(/^(?:distill\s+)?(theorem|lemma|example|def|inductive|structure)\b/i);
	if (!m) return 'theorem';
	const kw = m[1].toLowerCase();
	return kw === 'def' ? 'definition' : kw;
}

type DetailNodeLike = {
	id: string;
	hasExpansion?: boolean;
	expanded?: boolean;
	children?: DetailNodeLike[];
	richText?: TextPart[];
};

function findDetailNode(details: DetailNodeLike[], detailId: string): DetailNodeLike | undefined {
	for (const d of details) {
		if (d.id === detailId) return d;
		if (d.children) {
			const found = findDetailNode(d.children, detailId);
			if (found) return found;
		}
	}
	return undefined;
}

export function buildPreviewMeta(
	hybrid: {
		declarations: Array<{
			declName?: string;
			title?: string;
			role?: string;
			headerOrigin?: string;
			englishHeaderLines?: string[] | null;
			statementRichText?: TextPart[];
			steps: Array<{
				id: string;
				origin: string;
				englishLines?: string[] | null;
				details: DetailNodeLike[];
				expanded: boolean;
				hasExpansion?: boolean;
				unresolved: boolean;
				admitted?: boolean;
				verifiedGivenAdmitted?: number[];
				errorMessage?: string;
				richText?: TextPart[];
			}>;
		}>;
	},
	proj: {
		text: string;
		viewToHybridLine?: number[];
		owners: Array<{
			kind: string;
			declIdx?: number;
			stepIdx?: number;
			stepId?: string;
			detailId?: string;
			detailDepth?: number;
		}>;
	},
	onToggleExpand?: (stepId: string) => void,
	onToggleDetailExpand?: (stepId: string, detailId: string) => void,
	onResolveAtom?: (atom: AtomInfo) => Promise<AtomInfo | null>
): LivePreviewMeta {
	const lineRoles = new Map<number, LineRole>();
	const lineSteps = new Map<number, StepMeta>();
	const statementAtoms = new Map<number, AtomInfo[]>();
	const lines = proj.text.split('\n');

	for (let vl = 0; vl < proj.owners.length; vl++) {
		const owner = proj.owners[vl];
		const text = lines[vl] ?? '';
		if (owner.kind === 'preamble') {
			const t = text.trim();
			if (!t || t.startsWith('import ') || t.startsWith('open ') || t.startsWith('--') || t.startsWith('/-')) {
				lineRoles.set(vl, { kind: 'preamble' });
			}
			continue;
		}
		if (owner.kind === 'proof_divider') {
			lineRoles.set(vl, { kind: 'proof_divider' });
			continue;
		}
		if (owner.kind === 'detail') {
			const decl = owner.declIdx !== undefined ? hybrid.declarations[owner.declIdx] : undefined;
			const st = decl && owner.stepIdx !== undefined ? decl.steps[owner.stepIdx] : undefined;
			const detNode = st && owner.detailId ? findDetailNode(st.details, owner.detailId) : undefined;
			if (detNode?.richText) {
				statementAtoms.set(vl, extractAtomsFromRichText(detNode.richText));
			}
			lineRoles.set(vl, {
				kind: 'detail',
				stepId: owner.stepId,
				detailId: owner.detailId,
				depth: owner.detailDepth ?? 1,
				hasExpansion: Boolean(detNode?.hasExpansion || (detNode?.children && detNode.children.length > 0)),
				expanded: Boolean(detNode?.expanded)
			});
			continue;
		}
		if (owner.declIdx === undefined) continue;
		const decl = hybrid.declarations[owner.declIdx];
		if (!decl) continue;

		if (owner.kind === 'header') {
			if (decl.statementRichText) statementAtoms.set(vl, extractAtomsFromRichText(decl.statementRichText));
			const isFirstHeaderLine = vl === 0 || proj.owners[vl - 1]?.kind !== 'header' || proj.owners[vl - 1]?.declIdx !== owner.declIdx;
			if (decl.headerOrigin === 'english' || Boolean(decl.englishHeaderLines?.length)) {
				const dRole = inferDeclRole(decl, isFirstHeaderLine ? text : lines[vl - 1] ?? text);
				const isDef = roleLabel(dRole).isDef;
				lineRoles.set(
					vl,
					text.trim() === 'proof'
						? { kind: 'proof_divider' }
						: isFirstHeaderLine
							? { kind: 'callout_header', title: deriveReadableTitle(decl, text), role: dRole }
							: { kind: 'callout_body', isDef }
				);
			} else {
				lineRoles.set(vl, { kind: 'lean_header' });
			}
		} else if (owner.kind === 'step' && owner.stepIdx !== undefined) {
			const st = decl.steps[owner.stepIdx];
			if (!st) continue;
			const isFirstLine = vl === 0 || proj.owners[vl - 1].stepId !== st.id;
			lineSteps.set(vl, {
				stepId: st.id,
				hasDetails: isFirstLine && (st.details.length > 0 || Boolean(st.hasExpansion)),
				detailCount: Math.max(st.details.length, st.hasExpansion ? 1 : 0),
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

	return {
		lineRoles,
		viewToHybridLine: proj.viewToHybridLine,
		lineSteps,
		statementAtoms,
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
		if (atoms.length === 0 && !stepMeta?.errorMessage) return null;

		const lineText = line.text;
		const offset = pos - line.from;
		const lowerLine = lineText.toLowerCase();

		// Token-level matching: check exact atom phrase/symbol occurrences containing `offset` first
		let matched: AtomInfo | undefined;
		let tokStart = offset;
		let tokEnd = offset;

		const candidates: Array<{ atom: AtomInfo; from: number; to: number; score: number }> = [];
		for (const a of atoms) {
			const probes = [a.title, a.leanName?.split('.').pop() ?? ''].filter((s) => s.trim().length > 0);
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
			// Single-token fallback for math symbols / variables inside KaTeX spans
			let ws = offset;
			let we = offset;
			while (ws > 0 && /[A-Za-z0-9_'∈⊆∩∪∅⊞\\]/.test(lineText[ws - 1])) ws--;
			while (we < lineText.length && /[A-Za-z0-9_'∈⊆∩∪∅⊞\\]/.test(lineText[we])) we++;
			const hoveredWord = lineText.slice(ws, we).trim().toLowerCase();
			const FILLER_WORDS = new Set([
				'the', 'of', 'a', 'an', 'and', 'or', 'to', 'that', 'it', 'is', 'be', 'in',
				'by', 'we', 'have', 'since', 'because', 'thus', 'therefore', 'hence', 'so',
				'then', 'let', 'suppose', 'assume', 'show', 'suffices', 'for', 'if', 'as'
			]);
			if (hoveredWord && !FILLER_WORDS.has(hoveredWord)) {
				matched =
					atoms.find((a) => a.title.toLowerCase() === hoveredWord) ??
					atoms.find((a) => (a.leanName?.split('.').pop() ?? '').toLowerCase() === hoveredWord) ??
					atoms.find((a) => a.title.toLowerCase().split(/\s+/).includes(hoveredWord));
				tokStart = ws;
				tokEnd = we;
			}
		}

		if (!matched && !stepMeta?.errorMessage) return null;

		const resolveAtomCb = meta.onResolveAtom;
		return {
			pos: line.from + tokStart,
			end: line.from + Math.max(tokEnd, tokStart + 1),
			above: false,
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
	'.cm-distill-def-header': {
		backgroundColor: 'color-mix(in srgb, #0d9488 10%, transparent)',
		borderLeft: '3px solid #0d9488',
		paddingLeft: '14px',
		paddingTop: '7px',
		paddingBottom: '5px',
		marginTop: '6px',
		borderTopRightRadius: '6px',
		fontFamily: 'var(--font-reading)'
	},
	'.cm-distill-def-body': {
		backgroundColor: 'color-mix(in srgb, #0d9488 4.5%, transparent)',
		borderLeft: '3px solid #0d9488',
		paddingLeft: '14px',
		paddingTop: '2px',
		paddingBottom: '2px',
		fontFamily: 'var(--font-mono)',
		fontSize: '0.9em',
		lineHeight: '1.65'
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
	'.cm-distill-callout-badge-def': {
		backgroundColor: 'color-mix(in srgb, #0d9488 18%, transparent)',
		color: '#0d9488'
	},
	'.cm-distill-notation-chip': {
		display: 'inline-flex',
		alignItems: 'center',
		gap: '6px',
		padding: '1px 8px 1px 4px',
		borderRadius: '999px',
		backgroundColor: 'color-mix(in srgb, #0d9488 12%, transparent)',
		fontFamily: 'var(--font-reading)',
		fontSize: '0.88em'
	},
	'.cm-distill-notation-badge': {
		fontFamily: 'var(--font-body)',
		fontSize: '0.68rem',
		fontWeight: '700',
		textTransform: 'uppercase',
		letterSpacing: '0.04em',
		color: '#0d9488',
		padding: '0 4px'
	},
	'.cm-distill-notation-sym': {
		color: 'var(--color-text)'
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
		lineHeight: '1.6',
		color: 'var(--color-text-muted)',
		backgroundColor: 'color-mix(in srgb, var(--color-surface-sunken) 65%, transparent)',
		borderLeft: '2px solid color-mix(in srgb, var(--color-brand, #2563eb) 38%, var(--color-border))',
		marginLeft: '22px',
		paddingLeft: '10px',
		paddingTop: '3px',
		paddingBottom: '3px',
		borderRadius: '0'
	},
	'.cm-distill-implicit-detail-nested': {
		marginLeft: '40px',
		borderLeftColor: 'color-mix(in srgb, #0d9488 45%, var(--color-border))'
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
	'.cm-distill-callout-badge-editing': {
		marginRight: '8px',
		verticalAlign: 'middle'
	},
	'.cm-distill-katex': {
		display: 'inline',
		verticalAlign: 'baseline',
		margin: '0',
		padding: '0'
	},
	'.cm-distill-katex .katex': {
		fontSize: '1.05em',
		lineHeight: '1'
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
		pointerEvents: 'none',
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
