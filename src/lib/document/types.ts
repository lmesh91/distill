import type {
	Diagnostic,
	DocumentInspection,
	ImplicitDetail,
	InteractiveDecl,
	InteractiveStep,
	TextPart,
	RpcSpan
} from '$lib/lean/client';

export type StepLanguage = 'english' | 'lean';

export interface HybridDetail {
	id: string;
	kind: string;
	summary: string;
	englishText: string;
	leanTactic: string;
	hasExpansion?: boolean;
	expanded?: boolean;
	children?: HybridDetail[];
	richText?: TextPart[];
}

export interface HybridStep {
	id: string;
	/** The language this step was authored in (derived from Lean syntax tree `sourceMode`). */
	origin: StepLanguage;
	/** Exact authored lines stored in the hybrid .lean source. */
	rawLines: string[];
	/** Indentation prefix in the hybrid source (default "  "). */
	indent: string;
	/** Nesting depth from Lean's syntax/InfoTree hierarchy (`0` = top-level proof step). */
	nestingDepth: number;
	/** Generated English lines (populated from Lean inspect when origin === 'lean'). */
	englishLines: string[] | null;
	/** Generated Lean lines (populated from Lean inspect when origin === 'english').
	 *  An empty array `[]` means the step is definitionally implicit in Lean (no tactic needed). */
	leanLines: string[] | null;
	/** True when the authored text failed to parse or elaborate cleanly. */
	unresolved: boolean;
	/** True when this step was admitted via sentence-level error recovery (`sorry -- admitted`). */
	admitted?: boolean;
	/** 1-based step indices of admitted hypotheses this step depends on. */
	verifiedGivenAdmitted?: number[];
	/** Optional error message for unresolved steps. */
	errorMessage?: string;
	/** Expandable detail lines generated automatically for this step (folded by default). */
	details: HybridDetail[];
	/** Whether the user has expanded this step's details in the Distill view. */
	expanded: boolean;
	/** Rich text parts with hoverable atoms from Lean inspect. */
	richText?: TextPart[];
	/** Source spans in the hybrid .lean document (0-based lines). */
	hybridSpan?: RpcSpan;
	/** Step kind from Lean inspect (intro, have, close, step, gap, branch). */
	kind?: string;
	/** Lean-side step ID for `Distill.expandStep` RPC. */
	leanStepId?: string;
	/** Whether Lean reports hierarchical expansion children via `Distill.expandStep`. */
	hasExpansion?: boolean;
}

export interface HybridDecl {
	id: string;
	declName: string;
	title?: string;
	role?: string;
	headerOrigin: StepLanguage;
	/** Exact authored header lines in the hybrid .lean source (from Lean's `headerSpan`). */
	rawHeaderLines: string[];
	/** Generated English header lines (when headerOrigin === 'lean'). */
	englishHeaderLines: string[] | null;
	/** Generated Lean header lines (when headerOrigin === 'english'). */
	leanHeaderLines: string[] | null;
	/** Whether this declaration is a term-mode proof (from Lean's `isTermProof`). */
	isTermProof: boolean;
	/** Statement rich text (for hover atoms in header). */
	statementRichText?: TextPart[];
	/** English lines for single-line term proofs (e.g. `theorem add_zero_eq (n : Nat) : n + 0 = n := rfl`). */
	inlineTermEnglishLines?: string[];
	inlineTermRichText?: TextPart[];
	steps: HybridStep[];
	trailingLines: string[];
}

export interface HybridDocument {
	preambleLines: string[];
	declarations: HybridDecl[];
	/** True once declaration/step boundaries have been populated from Lean's `Distill.inspect` RPC. */
	structuredFromLean: boolean;
}

export interface ViewLineOwner {
	kind: 'preamble' | 'header' | 'step' | 'detail' | 'trailing';
	declIdx?: number;
	stepIdx?: number;
	detailIdx?: number;
	detailId?: string;
	detailDepth?: number;
	/** 0-based line index in the serialized hybrid .lean document. */
	hybridLine: number;
	/** Exact step ID when kind === 'step' or 'detail'. */
	stepId?: string;
}

export interface ProjectedView {
	view: StepLanguage;
	text: string;
	lines: string[];
	owners: ViewLineOwner[];
	/** Map from 0-based view line -> 0-based hybrid line. */
	viewToHybridLine: number[];
	/** Map from 0-based hybrid line -> 0-based view line(s). */
	hybridToViewLines: Map<number, number[]>;
}

export interface HybridHistory {
	past: HybridDocument[];
	present: HybridDocument;
	future: HybridDocument[];
}

let nextStepUid = 1;
export function makeStepId(prefix = 's'): string {
	return `${prefix}_${nextStepUid++}`;
}

export function leadingWhitespace(line: string): string {
	let i = 0;
	while (i < line.length && (line[i] === ' ' || line[i] === '\t')) i++;
	return line.slice(0, i);
}

/** Deep-clone a HybridDocument so undo snapshots are completely immutable. */
export function cloneHybrid(doc: HybridDocument): HybridDocument {
	return {
		preambleLines: [...doc.preambleLines],
		structuredFromLean: doc.structuredFromLean,
		declarations: doc.declarations.map((d) => ({
			...d,
			rawHeaderLines: [...d.rawHeaderLines],
			englishHeaderLines: d.englishHeaderLines ? [...d.englishHeaderLines] : null,
			leanHeaderLines: d.leanHeaderLines ? [...d.leanHeaderLines] : null,
			statementRichText: d.statementRichText ? [...d.statementRichText] : undefined,
			inlineTermEnglishLines: d.inlineTermEnglishLines ? [...d.inlineTermEnglishLines] : undefined,
			inlineTermRichText: d.inlineTermRichText ? [...d.inlineTermRichText] : undefined,
			steps: d.steps.map((s) => ({
				...s,
				rawLines: [...s.rawLines],
				englishLines: s.englishLines ? [...s.englishLines] : null,
				leanLines: s.leanLines ? [...s.leanLines] : null,
				details: s.details.map((det) => ({ ...det })),
				richText: s.richText ? [...s.richText] : undefined,
				verifiedGivenAdmitted: s.verifiedGivenAdmitted ? [...s.verifiedGivenAdmitted] : undefined,
				hybridSpan: s.hybridSpan ? { ...s.hybridSpan } : undefined
			})),
			trailingLines: [...d.trailingLines]
		}))
	};
}

export function createHybridHistory(initial: HybridDocument): HybridHistory {
	return { past: [], present: cloneHybrid(initial), future: [] };
}

export function pushHybridHistory(history: HybridHistory, next: HybridDocument): HybridHistory {
	const past = [...history.past, cloneHybrid(history.present)];
	if (past.length > 200) past.shift();
	return { past, present: cloneHybrid(next), future: [] };
}

export function undoHybridHistory(history: HybridHistory): HybridHistory | null {
	if (history.past.length === 0) return null;
	const previous = history.past[history.past.length - 1];
	return {
		past: history.past.slice(0, -1),
		present: cloneHybrid(previous),
		future: [cloneHybrid(history.present), ...history.future]
	};
}

export function redoHybridHistory(history: HybridHistory): HybridHistory | null {
	if (history.future.length === 0) return null;
	const next = history.future[0];
	return {
		past: [...history.past, cloneHybrid(history.present)],
		present: cloneHybrid(next),
		future: history.future.slice(1)
	};
}

/**
 * Create an initial `HybridDocument` from raw source text before Lean's `Distill.inspect` RPC
 * has returned. Zero regex parsing: declaration boundaries, step boundaries, nesting, and
 * step languages are populated authoritatively by `reconcileInspection` from Lean's syntax tree.
 */
export function parseHybridDocument(source: string): HybridDocument {
	return {
		preambleLines: source.split('\n'),
		declarations: [],
		structuredFromLean: false
	};
}
