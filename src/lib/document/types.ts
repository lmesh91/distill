import type { DocumentInspection, NotationEntry, RpcSpan, TextPart } from '$lib/lean/client';

export type StepLanguage = 'english' | 'lean';

/** Canonical wire values for Lean's `StepOrigin` inductive (checked against Document.lean). */
export const STEP_ORIGINS = ['authored', 'generated'] as const;
export type StepOrigin = (typeof STEP_ORIGINS)[number];

/** Canonical wire values for Lean's `StepKind` inductive (checked against Document.lean). */
export const STEP_KINDS = [
	'intro',
	'have',
	'goal',
	'split',
	'branch',
	'unfold',
	'close',
	'gap',
	'opaque',
	'remark',
	'step',
	'apply',
	'justification',
	'projection',
	'inferred_fact',
	'unpack',
	'lemma',
	'substep',
	'explanation_unavailable',
	'detail'
] as const;
export type StepKind = (typeof STEP_KINDS)[number];

/** Structural path of child indices from `DeclBlock.steps` down to an authored `StepNode`. */
export type StepPath = number[];

export const stepPathKey = (path: StepPath): string => path.join('.');

export function sameStepPath(a?: StepPath, b?: StepPath): boolean {
	if (a === b) return true;
	if (!a || !b || a.length !== b.length) return false;
	for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
	return true;
}

/** Single authoritative verification status per step, taken from Lean. */
export type StepStatus =
	'verified' | 'verified_given_admitted' | 'admitted' | 'unresolved' | 'pending' | 'error';

/** The Lean around the steps of an English section, as `leanFrame` in Lean's answer. */
export interface LeanSection {
	/** The lines before the first step (`have h : P := by`). */
	opener: string[];
	/** The first step is on the line of a `·`. */
	bullet?: boolean;
	/** The lines after the last step (`sorry`). They are shown, but they are not in the document. */
	closer?: string[];
}

/**
 * The language that a line of the source was written in. A line typed in a view stays in the
 * language of that view, whatever Lean makes of it. Otherwise Lean decides, and `language` is only
 * used where Lean cannot read the line.
 */
export interface LineAuthor {
	language: StepLanguage;
	typed: boolean;
}

/** Unified proof step node: authored steps, remarks, sections, and generated details. */
export interface StepNode {
	id: string;
	origin: StepOrigin;
	kind: StepKind;
	/** The view that shows this step as written. The other view shows a translation. */
	language: StepLanguage;
	/** It was typed in that view, so Lean's answer never changes `language`. See `LineAuthor`. */
	typed?: boolean;
	/** The language that Lean read the step as. */
	readAs?: StepLanguage;
	status: StepStatus;
	rawLines: string[];
	indent: string;
	nestingDepth: number;
	englishLines: string[] | null;
	leanLines: string[] | null;
	/** The translation from before the step stopped checking. It is shown until it checks again. */
	lastTranslation?: string[];
	/** Lean around the steps of this section, when they are shown and edited one at a time in Code. */
	leanSection?: LeanSection;
	verifiedGivenAdmitted?: number[];
	errorMessage?: string;
	children: StepNode[];
	expanded: boolean;
	hasExpansion?: boolean;
	richText?: TextPart[];
	leanStepId?: string;
	hybridSpan?: RpcSpan;
}

export interface PreludeBlock {
	id: string;
	kind: 'prelude';
	rawLines: string[];
	/** Who wrote each line, for lines that Lean has not placed in a declaration yet. */
	authors?: (LineAuthor | undefined)[];
}

export interface ProseBlock {
	id: string;
	kind: 'prose';
	lines: string[];
	rawLeanLines?: string[];
}

export interface DeclBlock {
	id: string;
	kind: 'declaration';
	declName: string;
	title?: string;
	role?: string;
	headerLanguage: StepLanguage;
	/** As for steps. */
	headerTyped?: boolean;
	headerReadAs?: StepLanguage;
	rawHeaderLines: string[];
	englishHeaderLines: string[] | null;
	leanHeaderLines: string[] | null;
	isTermProof: boolean;
	/** English proof with goals still open at the end: the Lean view closes it with `sorry`. */
	endsUnfinished?: boolean;
	attachedNotations?: NotationEntry[];
	statementRichText?: TextPart[];
	inlineTermEnglishLines?: string[];
	inlineTermRichText?: TextPart[];
	steps: StepNode[];
}

export interface RemarkBlock {
	id: string;
	kind: 'remark';
	rawLines: string[];
	indent: string;
}

export type DocBlock = PreludeBlock | ProseBlock | DeclBlock | RemarkBlock;

export interface BlockDocument {
	blocks: DocBlock[];
	structuredFromLean: boolean;
}

export interface ViewLineOwner {
	kind: 'prelude' | 'prose' | 'header' | 'step' | 'remark' | 'detail';
	blockId: string;
	blockIdx: number;
	lineOffset: number;
	stepPath?: StepPath;
	stepId?: string;
	/** The line shows the whole step, with the steps inside it. */
	coversSubtree?: boolean;
	/** The bullets at the start of the line, in place of the step's indentation. */
	bullets?: { text: string; sectionIds: string[] };
	/** Set on lines that are shown but belong to no step: the end of an unfinished section or proof. */
	closer?: boolean;
	author?: LineAuthor;
	detailId?: string;
	detailDepth?: number;
	detailKind?: StepKind;
	hybridLine: number;
}

export interface ProjectedView {
	view: StepLanguage;
	text: string;
	lines: string[];
	owners: ViewLineOwner[];
	viewToHybridLine: number[];
	hybridToViewLines: Map<number, number[]>;
}

/** Exact line-range change reported by CodeMirror (no full-document diffing). */
export interface ViewChange {
	fromLine: number;
	toLineExclusive: number;
	replacementLines: string[];
	fullText: string;
	oldLineCount?: number;
	/** The text was pasted. Lean then decides its language, unlike for typed text. */
	pasted?: boolean;
}

/** Typed block-level edit operations. Each touches only its target block. */
export type BlockOp =
	| { op: 'replace_prose'; blockId: string; lines: string[] }
	| {
			op: 'replace_prelude';
			blockId: string;
			rawLines: string[];
			authors?: (LineAuthor | undefined)[];
	  }
	| {
			op: 'replace_decl_header';
			blockId: string;
			language: StepLanguage;
			typed?: boolean;
			rawHeaderLines: string[];
	  }
	| {
			op: 'replace_steps';
			blockId: string;
			parentPath?: StepPath;
			startIdx: number;
			deleteCount: number;
			steps: StepNode[];
	  }
	| {
			op: 'delete_steps';
			blockId: string;
			parentPath?: StepPath;
			startIdx: number;
			deleteCount: number;
	  }
	| { op: 'replace_remark'; blockId: string; stepId: string; rawLines: string[] }
	| { op: 'promote_detail'; blockId: string; stepId: string; lines: string[] }
	| { op: 'replace_block_range'; startIdx: number; deleteCount: number; blocks: DocBlock[] }
	| {
			op: 'replace_unstructured';
			rawLines: string[];
			authors?: (LineAuthor | undefined)[];
	  };

export interface BlockHistory {
	past: BlockDocument[];
	present: BlockDocument;
	future: BlockDocument[];
}

let nextUid = 1;
export const makeBlockId = (prefix = 'b'): string => `${prefix}_${nextUid++}`;

/** Return the leading spaces/tabs prefix of a single line. */
export function leadingWhitespace(line: string): string {
	let i = 0;
	while (i < line.length && (line[i] === ' ' || line[i] === '\t')) i++;
	return line.slice(0, i);
}

export const getDeclBlocks = (doc: BlockDocument): DeclBlock[] =>
	doc.blocks.filter((b): b is DeclBlock => b.kind === 'declaration');

/** Look up a `StepNode` by structural `StepPath` inside `DeclBlock.steps`. */
export function getStepAtPath(steps: StepNode[], path: StepPath): StepNode | undefined {
	let list = steps;
	let cur: StepNode | undefined;
	for (const idx of path) {
		cur = list[idx];
		if (!cur) return undefined;
		list = cur.children;
	}
	return cur;
}

/** Return the owning child list and index for a non-empty `StepPath`. */
export function getParentAndIndex(
	steps: StepNode[],
	path: StepPath
): { list: StepNode[]; index: number } | undefined {
	if (path.length === 0) return undefined;
	if (path.length === 1) return { list: steps, index: path[0] };
	const parent = getStepAtPath(steps, path.slice(0, -1));
	return parent ? { list: parent.children, index: path[path.length - 1] } : undefined;
}

/** Depth-first lookup of a `StepNode` by stable `id` across a step tree. */
export function findStepNode(nodes: StepNode[], id: string): StepNode | undefined {
	for (const n of nodes) {
		if (n.id === id) return n;
		const found = findStepNode(n.children, id);
		if (found) return found;
	}
	return undefined;
}

/** Depth-first lookup returning both the matching `StepNode` and its `StepPath`. */
export function findStepWithPath(
	nodes: StepNode[],
	id: string,
	prefix: StepPath = []
): { node: StepNode; path: StepPath } | undefined {
	for (let i = 0; i < nodes.length; i++) {
		const n = nodes[i];
		const path = [...prefix, i];
		if (n.id === id) return { node: n, path };
		const found = findStepWithPath(n.children, id, path);
		if (found) return found;
	}
	return undefined;
}

/** Pre-order traversal over all authored steps in a recursive step tree. */
export function walkAuthoredSteps(
	nodes: StepNode[],
	fn: (node: StepNode, path: StepPath) => void,
	prefix: StepPath = []
): void {
	for (let i = 0; i < nodes.length; i++) {
		const n = nodes[i];
		if (n.origin !== 'authored') continue;
		const path = [...prefix, i];
		fn(n, path);
		walkAuthoredSteps(n.children, fn, path);
	}
}

/** Pre-order flat list of authored steps paired with their structural paths. */
export function flattenAuthoredSteps(nodes: StepNode[]): Array<{ node: StepNode; path: StepPath }> {
	const out: Array<{ node: StepNode; path: StepPath }> = [];
	walkAuthoredSteps(nodes, (node, path) => out.push({ node, path }));
	return out;
}

/** A blank line of a proof. Both views show it, and it has no language. */
export const isBlankStep = (st: StepNode): boolean =>
	st.origin === 'authored' && st.rawLines.length > 0 && st.rawLines.every((l) => !l.trim());

/** Count all authored steps recursively in a step tree. */
export function countAuthoredSteps(nodes: StepNode[]): number {
	let n = 0;
	walkAuthoredSteps(nodes, () => {
		n++;
	});
	return n;
}

/** Return `true` if any authored step in the tree satisfies `pred`. */
export function anyAuthoredStep(nodes: StepNode[], pred: (s: StepNode) => boolean): boolean {
	for (const s of nodes) {
		if (s.origin !== 'authored') continue;
		if ((!isBlankStep(s) && pred(s)) || anyAuthoredStep(s.children, pred)) return true;
	}
	return false;
}

/** Serialize an authored step subtree in document order without duplicating child lines. */
export function serializeStepTree(nodes: StepNode[]): string[] {
	const out: string[] = [];
	walkAuthoredSteps(nodes, (s) => {
		if (s.rawLines.length > 0) out.push(...s.rawLines);
	});
	return out;
}

export const cloneStepNode = (s: StepNode): StepNode => ({
	...s,
	rawLines: [...s.rawLines],
	englishLines: s.englishLines ? [...s.englishLines] : null,
	leanLines: s.leanLines ? [...s.leanLines] : null,
	verifiedGivenAdmitted: s.verifiedGivenAdmitted ? [...s.verifiedGivenAdmitted] : undefined,
	lastTranslation: s.lastTranslation && [...s.lastTranslation],
	leanSection: s.leanSection && { ...s.leanSection },
	children: s.children.map(cloneStepNode),
	richText: s.richText ? [...s.richText] : undefined,
	hybridSpan: s.hybridSpan ? { ...s.hybridSpan } : undefined
});

/** Deep-clone a document block (including theorem step trees and nested children). */
export function cloneBlock(b: DocBlock): DocBlock {
	if (b.kind === 'prelude')
		return { ...b, rawLines: [...b.rawLines], authors: b.authors && [...b.authors] };
	if (b.kind === 'remark') return { ...b, rawLines: [...b.rawLines] };
	if (b.kind === 'prose')
		return {
			...b,
			lines: [...b.lines],
			rawLeanLines: b.rawLeanLines ? [...b.rawLeanLines] : undefined
		};
	return {
		...b,
		rawHeaderLines: [...b.rawHeaderLines],
		englishHeaderLines: b.englishHeaderLines ? [...b.englishHeaderLines] : null,
		leanHeaderLines: b.leanHeaderLines ? [...b.leanHeaderLines] : null,
		attachedNotations: b.attachedNotations?.map((n) => ({ ...n })),
		statementRichText: b.statementRichText ? [...b.statementRichText] : undefined,
		inlineTermEnglishLines: b.inlineTermEnglishLines ? [...b.inlineTermEnglishLines] : undefined,
		inlineTermRichText: b.inlineTermRichText ? [...b.inlineTermRichText] : undefined,
		steps: b.steps.map(cloneStepNode)
	};
}

export const cloneBlockDocument = (doc: BlockDocument): BlockDocument => ({
	structuredFromLean: doc.structuredFromLean,
	blocks: doc.blocks.map(cloneBlock)
});

export const createBlockHistory = (initial: BlockDocument): BlockHistory => ({
	past: [],
	present: cloneBlockDocument(initial),
	future: []
});

/** Record a new document snapshot onto the undo stack and clear the redo stack. */
export function pushBlockHistory(history: BlockHistory, next: BlockDocument): BlockHistory {
	const past = [...history.past, cloneBlockDocument(history.present)];
	if (past.length > 200) past.shift();
	return { past, present: cloneBlockDocument(next), future: [] };
}

/** Step one snapshot backward in block history, or return `null` if at the oldest state. */
export function undoBlockHistory(history: BlockHistory): BlockHistory | null {
	if (history.past.length === 0) return null;
	return {
		past: history.past.slice(0, -1),
		present: cloneBlockDocument(history.past[history.past.length - 1]),
		future: [cloneBlockDocument(history.present), ...history.future]
	};
}

/** Step one snapshot forward in block history, or return `null` if redo is empty. */
export function redoBlockHistory(history: BlockHistory): BlockHistory | null {
	if (history.future.length === 0) return null;
	return {
		past: [...history.past, cloneBlockDocument(history.present)],
		present: cloneBlockDocument(history.future[0]),
		future: history.future.slice(1)
	};
}

export const createUnstructuredDocument = (source: string): BlockDocument => ({
	structuredFromLean: false,
	blocks: [{ id: makeBlockId('pre'), kind: 'prelude', rawLines: source.split('\n') }]
});

export type { DocumentInspection };
