import {
	Decoration,
	type DecorationSet,
	EditorView,
	ViewPlugin,
	type ViewUpdate,
	WidgetType
} from '@codemirror/view';
import {
	Compartment,
	type Extension,
	RangeSetBuilder,
	StateEffect,
	StateField,
	type Text as DocText
} from '@codemirror/state';
import {
	findMathSpans,
	getMathSpansForLine,
	getWordsForLine,
	unicodeToLatex,
	getNotationRegistryVersion
} from '../math/notationRegistry.ts';
import { typeset } from '../math/typeset.ts';
export { findMathSpans, unicodeToLatex };
import type { AtomInfo, TextPart } from '../lean/client.ts';
import {
	findStepNode,
	getStepAtPath,
	isOpenAt,
	leadingWhitespace,
	lineOfDetail,
	type BlockDocument,
	type DeclBlock,
	type ProjectedView
} from '../document/types.ts';
import {
	codeDefinition,
	frameEnglish,
	headerKeywords,
	writtenTitle,
	type EnglishLine
} from '../document/serialize.ts';
import { leanBelow, type ProofLevels } from '../document/levels.ts';
import { changeKeepsLines } from '../levels/lockedLines.ts';
import { richComments, type ShownComment } from './comments.ts';
import { placeholdersIn } from './templates.ts';
import { segmentsFromParts } from '../richText/parse.ts';
import { renderSegments } from '../richText/render.ts';

/**
 * Obsidian-style Live Preview extension for Distill's English Document editor:
 * - Uses `--font-reading` everywhere (never system fallback).
 * - Renders `distill theorem <title>` blocks as styled callouts, preamble as muted comments,
 *   and `proof` as an italic `Proof.` divider.
 * - Inline KaTeX math with cursor-reveal (editing any formula reveals raw Unicode).
 * - Always-on per-step fold/expand disclosure (`▸` / `▾`) for automatic details (folded by default).
 * - Bidirectional line hover highlighting (used in Split mode and Levels).
 */

export interface StepMeta {
	stepId: string;
	/** Which line of the step it is, from 0. */
	line: number;
	hasDetails: boolean;
	/** Where its triangle is, if the line does not begin with it: after the heading of a part. */
	foldAt?: number;
	detailCount: number;
	expanded: boolean;
	unresolved: boolean;
	admitted?: boolean;
	verifiedGivenAdmitted?: number[];
	errorMessage?: string;
}

export type LineRole =
	| { kind: 'preamble' }
	| { kind: 'prose'; blockId: string }
	| { kind: 'remark' }
	| {
			kind: 'callout_header';
			title: string;
			role?: string;
			defBody?: string;
			/** The statement of an axiom, which is on the line of its name. */
			below?: TextPart[];
			/** Nobody could check that the sentences below say what the Lean does. */
			isUnread?: boolean;
	  }
	| {
			kind: 'callout_body';
			isDef?: boolean;
			isCode?: boolean;
			said?: TextPart[];
			/** The sentence that this line and the ones below it complete, on a row above it. */
			intro?: TextPart[];
	  }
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
			/** What Lean did, if nothing else is below it. */
			lean?: string;
	  }
	| { kind: 'unresolved' };

export interface LivePreviewMeta {
	/** Structured line roles derived from `hybridDocument` projection (replaces regex line scanning). */
	lineRoles?: Map<number, LineRole>;
	/** The text that all of this is about. While an author types, the editor can have another one for a moment. */
	lines?: string[];
	/** Map from 0-based view line number -> 0-based hybrid .lean line (for Lean mathSpans lookup). */
	viewToHybridLine?: number[];
	/** Map from 0-based view line number -> step metadata (for fold toggle & hover). */
	lineSteps: Map<number, StepMeta>;
	/** What Lean said on each 0-based view line, with its formulas and explained words. */
	lineRichText?: Map<number, TextPart[]>;
	/** Statements that can only be changed in Lean: the 0-based lines of each, below that of its title. */
	lockedLines?: [title: number, last: number][];
	/** Callback when user clicks a step's fold/expand disclosure button. */
	onToggleExpand?: (stepId: string, line: number) => void;
	/** Callback when user clicks a nested detail's fold/expand button. */
	onToggleDetailExpand?: (stepId: string, detailId: string) => void;
	/** Block line ranges (0-based hybrid lines) that symbol hovers may take meanings from. */
	blockLines?: Map<number, [first: number, last: number]>;
	/** Optional live `Distill.resolveAtom` RPC callback for enriching hover tooltips. */
	onResolveAtom?: (atom: AtomInfo) => Promise<AtomInfo | null>;
}

/** Whether a change leaves the statements alone that can only be changed in Lean. They can be removed with their title. */
export function keepsStatements(
	{ lockedLines = [] }: LivePreviewMeta,
	doc: DocText,
	change: { from: number; to: number; inserted: string }
): boolean {
	return lockedLines.every(([title, last]) => {
		if (last === title || last >= doc.lines) return true;
		const [start, end] = [doc.line(title + 1).from, doc.line(last + 1).to];
		if (change.from <= start && change.to >= end) return true;
		return changeKeepsLines(change, [{ from: doc.line(title + 2).from, to: end }], doc.toString());
	});
}

export const setPreviewMetaEffect = StateEffect.define<LivePreviewMeta>();
export const setHighlightLinesEffect = StateEffect.define<number[]>();

export const previewMetaField = StateField.define<LivePreviewMeta>({
	create: () => ({ lineSteps: new Map() }),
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

/** Punctuation that belongs to what is before it. */
const CLOSING = /^[.,;:)]/;

/** Formulas of up to this many characters are never broken into two rows. */
const SHORT_FORMULA = 16;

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
			typeset(this.latex ?? unicodeToLatex(this.raw), span);
			allowBreaks(span);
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
		case 'instance':
			return { label: 'Instance', isDef: true };
		case 'axiom':
			return { label: 'Axiom', isDef: false };
		case 'lemma':
			return { label: 'Lemma', isDef: false };
		case 'example':
			return { label: 'Example', isDef: false };
		default:
			return { label: 'Theorem', isDef: false };
	}
}

/** The atoms of `parts` that a reader can point at. */
export const namedAtoms = (parts: TextPart[]): AtomInfo[] =>
	extractAtomsFromRichText(parts).filter((a) => a.kind !== 'variable' && a.kind !== 'hypothesis');

/** A long formula can go on in the next row after a relation or an operation, and nowhere else. */
function allowBreaks(formula: HTMLElement) {
	const length = formula.querySelector('.katex-html')?.textContent?.length ?? 0;
	if (length <= SHORT_FORMULA) return;
	for (const part of formula.querySelectorAll('.katex-html > .katex-base:not(:last-child)'))
		part.after(document.createElement('wbr'));
}

/** Puts the punctuation after each formula in one piece with it, so that no row starts with a full stop. */
function keepPunctuation(root: HTMLElement) {
	for (const formula of root.querySelectorAll<HTMLElement>('.cm-distill-katex')) {
		allowBreaks(formula);
		const next = formula.nextSibling;
		if (!(next instanceof Text) || !CLOSING.test(next.data)) continue;
		next.splitText(1);
		const both = document.createElement('span');
		both.className = 'cm-distill-keep';
		formula.replaceWith(both);
		both.append(formula, next);
	}
}

/** What Lean says about a line, in place of the line. */
class SaidWidget extends WidgetType {
	readonly parts: TextPart[];
	readonly key: string;
	readonly isIntro: boolean;
	constructor(parts: TextPart[], isIntro = false) {
		super();
		this.parts = parts;
		this.isIntro = isIntro;
		this.key = JSON.stringify(parts);
	}
	eq(other: SaidWidget): boolean {
		return other.key === this.key && other.isIntro === this.isIntro;
	}
	toDOM(): HTMLElement {
		const span = document.createElement('span');
		span.className = this.isIntro ? 'cm-distill-said cm-distill-said-intro' : 'cm-distill-said';
		let count = 0;
		span.append(
			renderSegments(segmentsFromParts(this.parts), (element, { kind }) => {
				if (kind === 'variable' || kind === 'hypothesis') return;
				element.className = 'cm-distill-hoverable';
				element.dataset.atom = String(count++);
			})
		);
		keepPunctuation(span);
		if (!this.isIntro) return span;
		// The row below the sentence starts left of the ones that it wraps to.
		const above = document.createElement('span');
		const start = document.createElement('span');
		start.className = 'cm-distill-row-start';
		above.append(span, start);
		return above;
	}
	ignoreEvent(): boolean {
		return false;
	}
}

class TheoremHeaderWidget extends WidgetType {
	readonly title: string;
	readonly role: string;
	readonly body?: string;
	/** A statement that is on the line of the title, for a row of its own. */
	readonly below?: SaidWidget;
	readonly isUnread: boolean;
	constructor(
		title: string,
		role = 'theorem',
		body?: string,
		below?: SaidWidget,
		isUnread = false
	) {
		super();
		this.isUnread = isUnread;
		this.below = below;
		this.title = title;
		this.role = role;
		this.body = body;
	}
	eq(other: TheoremHeaderWidget): boolean {
		return (
			other.title === this.title &&
			other.role === this.role &&
			other.body === this.body &&
			other.isUnread === this.isUnread &&
			other.below?.key === this.below?.key
		);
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
		// A title that is still to be filled in is shown without its brackets.
		const isToFill = placeholdersIn(this.title).some((p) => p.to - p.from === this.title.length);
		titleEl.textContent = isToFill ? this.title.slice(1, -1) : this.title;
		if (isToFill) titleEl.className = 'cm-distill-placeholder';
		wrap.append(badge, titleEl);
		if (this.body) {
			const b = document.createElement('span');
			b.className = 'cm-distill-def-inline-body';
			b.textContent = ' ' + this.body;
			wrap.append(b);
		}
		if (this.isUnread) {
			const mark = document.createElement('span');
			mark.className = 'cm-distill-unread';
			mark.textContent = 'not checked';
			mark.title =
				'Distill wrote these sentences for the Lean and cannot read them itself, so nothing has checked that they ' +
				'say the same. What is proved is what Code view shows.';
			wrap.append(mark);
		}
		if (this.below) {
			const row = document.createElement('span');
			row.className = 'cm-distill-title-below';
			row.append(this.below.toDOM());
			wrap.append(row);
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
				typeset(sampleTex, sym);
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
		label = 'Not shown',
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

/** The bottom of the tree: what Lean did. It is not in the text, since Document view cannot change it. */
class LeanWidget extends WidgetType {
	readonly lean: string;
	constructor(lean: string) {
		super();
		this.lean = lean;
	}
	eq(other: LeanWidget): boolean {
		return other.lean === this.lean;
	}
	toDOM(): HTMLElement {
		const code = document.createElement('code');
		code.className = 'cm-distill-lean-below';
		code.textContent = this.lean;
		return code;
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
	builder: Pick<RangeSetBuilder<Decoration>, 'add'>,
	view: EditorView,
	line: { number: number; from: number; text: string },
	minFrom = line.from,
	hybridLine1Based?: number,
	richText?: TextPart[]
) {
	const decos: Array<{ from: number; to: number; deco: Decoration }> = [];
	const placeholders = placeholdersIn(line.text);
	for (const span of getMathSpansForLine(line.number, line.text, hybridLine1Based, richText)) {
		const from = line.from + span.from;
		const to = line.from + span.to;
		const isToFill = placeholders.some((p) => p.from < span.to && span.from < p.to);
		if (from >= minFrom && !isToFill && !cursorInRange(view, from, to)) {
			decos.push({
				from,
				to,
				deco: Decoration.replace({ widget: new KaTeXInlineWidget(span.raw, span.latex) })
			});
			if (CLOSING.test(line.text.slice(span.to)))
				decos.push({
					from,
					to: to + 1,
					deco: Decoration.mark({ class: 'cm-distill-keep', inclusiveStart: true })
				});
		}
	}
	for (const words of getWordsForLine(line.text, hybridLine1Based, richText)) {
		const from = line.from + words.from;
		const to = line.from + words.to;
		if (from >= minFrom)
			decos.push({ from, to, deco: Decoration.mark({ class: 'cm-distill-hoverable' }) });
	}
	decos.sort((a, b) => a.from - b.from || a.deco.startSide - b.deco.startSide);
	for (const d of decos) {
		builder.add(d.from, d.to, d.deco);
	}
}

/**
 * A line with its class. Its indentation gets a width that does not depend on the font, and the rows
 * that the line wraps to start a little right of its text (see `.cm-distill-hang`). `depth` is how far a
 * detail is inside the others.
 */
function addHangingLine(
	builder: RangeSetBuilder<Decoration>,
	line: { from: number; text: string },
	cls: string,
	{ above, depth }: { above?: WidgetType; depth?: number } = {}
) {
	const indent = leadingWhitespace(line.text).length;
	builder.add(
		line.from,
		line.from,
		Decoration.line({
			class: `${cls} cm-distill-hang`,
			attributes: { style: `--indent: ${indent}${depth ? `; --depth: ${depth}` : ''}` }
		})
	);
	if (above) builder.add(line.from, line.from, Decoration.widget({ widget: above, side: -1 }));
	if (indent > 0)
		builder.add(line.from, line.from + indent, Decoration.mark({ class: 'cm-distill-indent' }));
}

function buildLivePreviewDecorations(view: EditorView): DecorationSet {
	const builder = new RangeSetBuilder<Decoration>();
	const doc = view.state.doc;
	const meta = view.state.field(previewMetaField);
	const hlLines = new Set(view.state.field(highlightLinesField));

	let lastKind: string | undefined;
	for (let lineNo = 1; lineNo <= doc.lines; lineNo++) {
		const line = doc.line(lineNo);
		const zeroLine = lineNo - 1;
		const text = line.text;
		const trimmed = text.trim();
		const hlClass = hlLines.has(zeroLine) ? ' cm-distill-hover-hl' : '';
		const role = meta.lineRoles?.get(zeroLine);
		const stepMeta = meta.lineSteps.get(zeroLine);
		if (trimmed === '') {
			// The next step will begin here, so the cursor waits where its text is going to be.
			const isInProof = [
				'proof_divider',
				'step_english',
				'step_lean',
				'detail',
				'unresolved'
			].includes(lastKind ?? '');
			if (text && isInProof) addHangingLine(builder, line, 'cm-distill-next-step');
			continue;
		}
		lastKind = role?.kind;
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
		// What stands in place of a line has to be about this line.
		const isStill = !meta.lines || meta.lines[zeroLine] === text;
		// A title bar or "Proof." would hide what is there now.
		const hidesLine = ['callout_header', 'proof_divider', 'notation_line'].includes(role.kind);
		if (hidesLine && !isStill && !cursorInRange(view, line.from, line.to)) continue;
		switch (role.kind) {
			case 'prose':
				// `richComments` shows it.
				if (hlClass) builder.add(line.from, line.from, Decoration.line({ class: hlClass.trim() }));
				break;
			case 'remark':
				addHangingLine(builder, line, `cm-distill-remark-line${hlClass}`);
				addInlineMath(
					builder,
					view,
					line,
					line.from,
					hybridLine1,
					meta.lineRichText?.get(zeroLine)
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
							widget: new TheoremHeaderWidget(
								role.title,
								role.role,
								role.defBody,
								role.below && new SaidWidget(role.below),
								role.isUnread
							)
						})
					);
				} else {
					// The badge stands for `distill theorem`, also while the title is edited.
					const keywords = headerKeywords(text).length;
					const badge = new RoleBadgeWidget(role.role);
					builder.add(
						line.from,
						line.from + keywords,
						keywords
							? Decoration.replace({ widget: badge })
							: Decoration.widget({ widget: badge, side: -1 })
					);
				}
				break;
			}
			case 'notation_line': {
				const bodyCls = role.isDef ? 'cm-distill-def-body' : 'cm-distill-callout-body';
				addHangingLine(builder, line, `${bodyCls}${hlClass}`);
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
						meta.lineRichText?.get(zeroLine)
					);
				}
				break;
			}
			case 'callout_body': {
				const bodyCls = role.isDef ? 'cm-distill-def-body' : 'cm-distill-callout-body';
				const isSaid = role.said && isStill && !cursorInRange(view, line.from, line.to);
				const codeCls = role.isCode && !isSaid ? ' cm-distill-code-body' : '';
				const memberCls = role.said
					? leadingWhitespace(text)
						? ' cm-distill-member'
						: ' cm-distill-member-intro'
					: '';
				addHangingLine(builder, line, `${bodyCls}${codeCls}${memberCls}${hlClass}`, {
					above: isStill && role.intro ? new SaidWidget(role.intro, true) : undefined
				});
				if (isSaid) {
					const indentLen = text.length - text.trimStart().length;
					builder.add(
						line.from + indentLen,
						line.to,
						Decoration.replace({ widget: new SaidWidget(role.said!) })
					);
					break;
				}
				addInlineMath(
					builder,
					view,
					line,
					line.from,
					hybridLine1,
					meta.lineRichText?.get(zeroLine)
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
				addHangingLine(builder, line, `cm-distill-unresolved-line${hlClass}`);
				addInlineMath(
					builder,
					view,
					line,
					line.from,
					hybridLine1,
					meta.lineRichText?.get(zeroLine)
				);
				break;
			case 'detail': {
				const indentLen = text.length - text.trimStart().length;
				const isUnavail = Boolean(role.isUnavailable);
				const detailCls = isUnavail
					? 'cm-distill-implicit-detail cm-distill-implicit-detail-unavail'
					: 'cm-distill-implicit-detail';
				addHangingLine(builder, line, `${detailCls}${hlClass}`, { depth: role.depth ?? 1 });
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
				const addLean = () => {
					if (!role.lean || !role.expanded) return;
					const widget = new LeanWidget(role.lean);
					builder.add(line.to, line.to, Decoration.widget({ widget, side: 1 }));
				};
				if (isUnavail) break;
				// Lean says how a sentence of its own is typeset, so nothing has to be found again in the source of it.
				const parts = meta.lineRichText?.get(zeroLine);
				if (
					parts?.length &&
					isStill &&
					prefixStart < line.to &&
					!cursorInRange(view, prefixStart, line.to)
				)
					builder.add(prefixStart, line.to, Decoration.replace({ widget: new SaidWidget(parts) }));
				else addInlineMath(builder, view, line, prefixStart, undefined, parts);
				addLean();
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
				addHangingLine(builder, line, baseCls + extra + hlClass);
				const addTriangle = () => {
					if (!stepMeta?.hasDetails) return;
					const indent = text.length - text.trimStart().length;
					const widgetPos = line.from + Math.min(stepMeta.foldAt ?? indent, text.length);
					builder.add(
						widgetPos,
						widgetPos,
						Decoration.widget({
							widget: new StepFoldWidget(
								stepMeta.stepId,
								stepMeta.expanded,
								stepMeta.detailCount,
								(id) => meta.onToggleExpand?.(id, stepMeta.line)
							),
							side: -1
						})
					);
				};
				const formulas: [number, number, Decoration][] = [];
				if (role.kind === 'step_english')
					addInlineMath(
						{ add: (from, to, deco) => formulas.push([from, to, deco]) },
						view,
						line,
						line.from,
						hybridLine1,
						meta.lineRichText?.get(zeroLine)
					);
				// In the order of the line, as the builder asks for.
				const at = line.from + (stepMeta?.foldAt ?? 0);
				const isAfter = ([from]: [number, number, Decoration]) => from >= at;
				for (const f of formulas) if (!isAfter(f)) builder.add(...f);
				addTriangle();
				for (const f of formulas) if (isAfter(f)) builder.add(...f);
				if (stepMeta?.admitted) {
					builder.add(
						line.to,
						line.to,
						Decoration.widget({ widget: new AdmittedBadgeWidget(), side: 1 })
					);
				} else if (stepMeta?.verifiedGivenAdmitted?.length) {
					builder.add(
						line.to,
						line.to,
						Decoration.widget({
							widget: new AdmittedBadgeWidget(
								'Builds on a step not shown yet',
								'This follows, but from an earlier step that has not been shown yet.'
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

function readableDeclTitle(decl: DeclBlock): string {
	const written = decl.headerLanguage === 'english' ? writtenTitle(decl.rawHeaderLines) : '';
	const title = written || decl.title?.trim();
	if (title) return title;
	// "ordered set" for `OrderedSet`, if that is how its definition is written.
	const defined = decl.role === 'definition' ? writtenTitle(headerLinesOf(decl)) : '';
	if (defined) return defined.split('_').join(' ');
	// Lean makes up a name for an instance that has none.
	if (decl.role === 'instance' && !writtenTitle(headerLinesOf(decl))) return '';
	if (decl.declName && decl.declName !== '_example') {
		const shortName = decl.declName.split('.').pop() ?? decl.declName;
		return shortName.split('_').join(' ');
	}
	// The label before it says "Example" already.
	return decl.declName === '_example' ? '' : 'Untitled';
}

/** The header of a declaration as Document view shows it. */
const headerLinesOf = (decl: DeclBlock): string[] =>
	decl.headerLanguage === 'english' ? decl.rawHeaderLines : (decl.englishHeaderLines ?? []);

/** Build structured `LivePreviewMeta` directly from a `BlockDocument` and its projected view. */
export function buildPreviewMeta(
	doc: BlockDocument,
	proj: ProjectedView,
	onToggleExpand?: (stepId: string, line: number) => void,
	onToggleDetailExpand?: (stepId: string, detailId: string) => void,
	onResolveAtom?: (atom: AtomInfo) => Promise<AtomInfo | null>,
	proofs: ProofLevels[] = []
): LivePreviewMeta {
	/** For a line that a part has its triangle on: where that of the step goes, or that there is none. */
	const headings = new Map<number, number | 'none'>();
	for (const { parts, isMarked } of proofs)
		for (const { said, from, hidden, isClosed } of isMarked ? parts : []) {
			if (said && !said.hasHeading) continue;
			const { line, character } = hidden.from;
			const rest = (proj.lines[line] ?? '').slice(character);
			if (line === from.line)
				headings.set(line, isClosed ? 'none' : character + rest.search(/\S|$/));
		}
	const lineRoles = new Map<number, LineRole>();
	const lineSteps = new Map<number, StepMeta>();
	const lineRichText = new Map<number, TextPart[]>();
	const lockedLines: [title: number, last: number][] = [];
	const lines = proj.lines;
	const rangeOfBlock = new Map<number, [number, number]>();
	for (const { blockIdx, hybridLine } of proj.owners) {
		const range = rangeOfBlock.get(blockIdx);
		if (!range) rangeOfBlock.set(blockIdx, [hybridLine, hybridLine]);
		else {
			range[0] = Math.min(range[0], hybridLine);
			range[1] = Math.max(range[1], hybridLine);
		}
	}

	const unread = frameEnglish(
		lines.map((line, vl) => (proj.owners[vl]?.kind === 'prelude' ? line : '--'))
	);
	const roleOfUnread = (line: EnglishLine | null): LineRole => {
		if (!line) return { kind: 'preamble' };
		if (line.part === 'proof') return { kind: 'proof_divider' };
		if (line.part === 'step') return { kind: 'step_english' };
		const { role, start } = line;
		const header = lines.filter((_, vl) => unread[vl]?.start === start);
		const { isDef } = roleLabel(role);
		const code = isDef ? codeDefinition(header) : null;
		return line.part === 'header'
			? {
					kind: 'callout_header',
					title: writtenTitle(header),
					role,
					defBody: code?.binders || undefined
				}
			: { kind: 'callout_body', isDef, isCode: code !== null };
	};

	for (let vl = 0; vl < proj.owners.length; vl++) {
		const owner = proj.owners[vl];
		const text = lines[vl] ?? '';
		if (owner.kind === 'prose') {
			lineRoles.set(vl, { kind: 'prose', blockId: owner.blockId });
			continue;
		}
		if (owner.kind === 'prelude') {
			lineRoles.set(vl, roleOfUnread(unread[vl]));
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
				lineRichText.set(vl, detNode.richText);
			}
			lineRoles.set(vl, {
				kind: 'detail',
				stepId: owner.stepId,
				detailId: owner.detailId,
				depth: owner.detailDepth ?? 1,
				hasExpansion: Boolean(
					detNode?.hasExpansion || detNode?.children.length || (detNode && leanBelow(detNode))
				),
				lean: detNode && leanBelow(detNode),
				expanded: Boolean(detNode?.expanded),
				isUnavailable: owner.detailKind === 'explanation_unavailable'
			});
			continue;
		}

		if (owner.kind === 'header') {
			if (decl.statementRichText) {
				lineRichText.set(vl, decl.statementRichText);
			}
			const isFirstHeaderLine =
				vl === 0 ||
				proj.owners[vl - 1]?.kind !== 'header' ||
				proj.owners[vl - 1]?.blockId !== owner.blockId;
			if (decl.englishDoubt && text.trim() !== 'proof') {
				if (isFirstHeaderLine) lockedLines.push([vl, vl]);
				else lockedLines[lockedLines.length - 1][1] = vl;
			}
			if (decl.headerLanguage === 'english' || Boolean(decl.englishHeaderLines?.length)) {
				const dRole = decl.role ?? 'theorem';
				const isDef = roleLabel(dRole).isDef;
				const code = isDef ? codeDefinition(headerLinesOf(decl)) : null;
				const memberOn = (line: number) => decl.members?.find((m) => m.line === line)?.text;
				const said = memberOn(owner.lineOffset);
				// `where` can be on the line of the title. The title bar has only the title.
				const intro = owner.lineOffset === 1 ? memberOn(0) : undefined;
				if (text.trim() === 'proof') {
					lineRoles.set(vl, { kind: 'proof_divider' });
				} else if (isFirstHeaderLine) {
					lineRoles.set(vl, {
						kind: 'callout_header',
						title: readableDeclTitle(decl),
						role: dRole,
						...(decl.englishDoubt === 'meaning' && { isUnread: true }),
						// With members, a sentence introduces the parameters.
						defBody: decl.members?.length ? undefined : code?.binders || undefined,
						...(dRole === 'axiom' && {
							below: decl.statementRichText
						})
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
						lineRoles.set(vl, {
							kind: 'callout_body',
							isDef,
							isCode: code !== null,
							...(said && { said }),
							...(intro && { intro })
						});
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
			const line = owner.lineOffset;
			const details = st.children.filter(
				(c) => c.origin === 'generated' && lineOfDetail(st, c) === line
			);
			const heading = headings.get(vl);
			lineSteps.set(vl, {
				stepId: st.id,
				line,
				// Steps that are on the page already are nothing to unfold.
				hasDetails:
					heading !== 'none' &&
					(details.length > 0 ||
						(line === 0 && Boolean(st.hasExpansion) && st.children.length === 0)),
				...(typeof heading === 'number' && { foldAt: heading }),
				detailCount: Math.max(details.length, st.hasExpansion ? 1 : 0),
				expanded: isOpenAt(st, line),
				unresolved: st.status === 'error' || st.status === 'unresolved',
				admitted: st.status === 'admitted',
				verifiedGivenAdmitted: st.verifiedGivenAdmitted,
				errorMessage: st.errorMessage
			});
			if (st.richText) lineRichText.set(vl, st.richText);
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
				lineRichText.set(vl, decl.inlineTermRichText);
			}
			lineRoles.set(vl, { kind: 'step_english' });
		}
	}

	return {
		lineRoles,
		lines,
		viewToHybridLine: proj.viewToHybridLine,
		lineSteps,
		lineRichText,
		lockedLines,
		blockLines: new Map(proj.owners.map((o, vl) => [vl, rangeOfBlock.get(o.blockIdx)!])),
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

/** The keywords of a header are deleted and passed as one, since the reader sees a badge for them. */
const headerIsOnePiece = EditorView.atomicRanges.of((view) => {
	const line = view.state.doc.lineAt(view.state.selection.main.head);
	const role = view.state.field(previewMetaField).lineRoles?.get(line.number - 1);
	const length = role?.kind === 'callout_header' ? headerKeywords(line.text).length : 0;
	return length
		? Decoration.set(Decoration.mark({}).range(line.from, line.from + length))
		: Decoration.none;
});

export const livePreviewCompartment = new Compartment();

/** CodeMirror 6 extension rendering inline KaTeX/math live-preview widgets while keeping raw source editable. */
const proseOf = new WeakMap<LivePreviewMeta, { doc: DocText; comments: ShownComment[] }>();

/** The lines of Document view that are text between the declarations */
const richProse = richComments((state) => {
	const meta = state.field(previewMetaField);
	const { doc } = state;
	const known = proseOf.get(meta);
	if (known?.doc === doc) return known.comments;
	const comments: ShownComment[] = [];
	let last: string | undefined;
	for (let n = 1; n <= doc.lines; n++) {
		const role = meta.lineRoles?.get(n - 1);
		const id = role?.kind === 'prose' ? role.blockId : undefined;
		if (id !== undefined) {
			const { from, to } = doc.line(n);
			if (id !== last) comments.push({ from, to });
			comments[comments.length - 1].to = to;
		}
		last = id;
	}
	proseOf.set(meta, { doc, comments });
	return comments;
});

export function livePreviewExtension(enabled = true): Extension {
	return enabled
		? [previewMetaField, highlightLinesField, livePreviewPlugin, headerIsOnePiece, richProse]
		: [previewMetaField, highlightLinesField];
}
