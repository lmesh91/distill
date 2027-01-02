import type { Joined } from './pieces.ts';
import type {
	EnglishDoubt,
	DocumentInspection,
	MemberLine,
	NotationEntry,
	ProofPart,
	RpcSpan,
	TextPart
} from '$lib/lean/client';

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
	'detail',
	'cases'
] as const;
export type StepKind = (typeof STEP_KINDS)[number];

/**
 * The line of `step` that `detail` explains, which has the mark for it. What the author wrote in
 * English is one sentence, however many lines it takes.
 */
export const lineOfDetail = (step: StepNode, detail: StepNode): number =>
	step.language === 'english'
		? 0
		: Math.min(detail.afterLine ?? 0, Math.max(0, (step.englishLines?.length ?? 1) - 1));

/** Structural path of child indices from `DeclBlock.steps` down to an authored `StepNode`. */
export type StepPath = number[];

export function sameStepPath(a?: StepPath, b?: StepPath): boolean {
	if (a === b) return true;
	if (!a || !b || a.length !== b.length) return false;
	for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
	return true;
}

/** Single authoritative verification status per step, taken from Lean. */
export type StepStatus =
	'verified' | 'verified_given_admitted' | 'admitted' | 'unresolved' | 'pending' | 'error';

export interface LeanSection {
	/** The lines before the first step (`have h : P := by`). */
	opener: string[];
	/** The first step is on the line of a `·`. */
	bullet: boolean;
	/** The lines after the last step (`sorry`). They are shown, but they are not in the document. */
	closer: string[];
}

/** One of several steps of Lean that a node says, on its lines `from` to `to`. */
export interface SaidPart {
	from: number;
	to: number;
	/** How far it is inside the first step of the node. */
	depth: number;
	/** It is not proved, or Distill cannot explain it. */
	isOpen: boolean;
}

/** Where a sentence is in the lines of its step, which can have several. */
export interface SentencePlace {
	leanStepId: string;
	from: { line: number; character: number };
	to: { line: number; character: number };
	/** Lean has details for it that it has not sent. */
	canExpand?: boolean;
	/** The author has changed it, and Lean has not answered yet. */
	isChanged?: boolean;
}

/** Unified proof step node: authored steps, remarks, sections, and generated details. */
export interface StepNode {
	id: string;
	origin: StepOrigin;
	kind: StepKind;
	/** The view that shows this step as written. The other view shows a translation. */
	language: StepLanguage;
	status: StepStatus;
	rawLines: string[];
	joined?: Joined;
	indent: string;
	nestingDepth: number;
	englishLines: string[] | null;
	leanLines: string[] | null;
	/** Lean around the steps of this section, when they are shown and edited one at a time in Code. */
	leanSection?: LeanSection;
	verifiedGivenAdmitted?: number[];
	errorMessage?: string;
	children: StepNode[];
	hasExpansion?: boolean;
	/** The steps that this node says, if some of them are inside others. */
	parts?: SaidPart[];
	/** The sentences of the author on these lines. */
	sentences?: SentencePlace[];
	/** For a detail: the step of Lean that it explains. */
	explains?: string;
	/** For a detail: Lean has sent it when the reader opened the explanation, and not with its answer about the text. After another answer it may say what is
	 *  not so any more. Then it stays until the new one is there, so that no line moves. */
	loaded?: 'now' | 'before';
	/** For a detail: Lean has read its English in the place of the sentence, so the author could write it there. */
	isRead?: boolean;
	/** For a detail: its explanation says all that the sentence of the author does, so the author can put it in its place. */
	isCovering?: boolean;
	/** It only announces something, as "We show that P." does, so the proof would seem to stop here without what is below it. */
	announces?: boolean;
	/** For a detail: the line of its step that it explains, if the step has several. */
	afterLine?: number;
	richText?: TextPart[];
	leanStepId?: string;
	hybridSpan?: RpcSpan;
}

export interface PreludeBlock {
	id: string;
	kind: 'prelude';
	rawLines: string[];
	joined?: Joined;
	/** The view that each line was typed in, for lines that Lean has not placed in a proof yet. */
	typedIn?: (LineOrigin | undefined)[];
}

/**
 * The view that a line was typed in. `words` are text that somebody is typing in Document view right now: until they go somewhere else, `theo` can
 * become `theorem`. Any other comment stays one, whatever is written in it. `signs` are a comment that somebody writes as Lean has it, and until Lean
 * answers it is shown as it is typed.
 */
export type LineOrigin = StepLanguage | 'words' | 'signs';

export interface ProseBlock {
	id: string;
	kind: 'prose';
	lines: string[];
	/** How it is written. Without that, these are `words`. */
	rawLeanLines?: string[];
	joined?: Joined;
}

export interface DeclBlock {
	id: string;
	kind: 'declaration';
	declName: string;
	title?: string;
	role?: string;
	headerLanguage: StepLanguage;
	/**
	 * Documentation, attributes and names for Lean, in the lines above an English header. Document view does not
	 * show them, so an edit there cannot change them.
	 */
	preface?: string[];
	rawHeaderLines: string[];
	/** The header goes on in the line where the block above ends. */
	joined?: Joined;
	englishHeaderLines: string[] | null;
	/** Why `englishHeaderLines` cannot take the place of the Lean, which then can only be changed in Lean. */
	englishDoubt?: EnglishDoubt;
	leanHeaderLines: string[] | null;
	/** The `preface` that this header in Lean gets if English takes its place. */
	leanDetails?: string[];
	isTermProof: boolean;
	/** Lean accepts all of it, so its warnings are only about style. */
	isVerified?: boolean;
	/** The first step at the outer level that the author has changed since Lean has looked at it. What is said of the steps from there on may not be so any more. */
	changedAt?: number;
	/** English proof with goals still open at the end: the Lean view closes it with `sorry`. */
	endsUnfinished?: boolean;
	attachedNotations?: NotationEntry[];
	statementRichText?: TextPart[];
	/** For a structure or an inductive type: what to show for each line of the English header. */
	members?: MemberLine[];
	inlineTermEnglishLines?: string[];
	inlineTermRichText?: TextPart[];
	steps: StepNode[];
	/** The directions and cases that the steps go through. */
	parts?: ProofPart[];
}

export interface RemarkBlock {
	id: string;
	kind: 'remark';
	rawLines: string[];
	joined?: Joined;
	indent: string;
}

export type DocBlock = PreludeBlock | ProseBlock | DeclBlock | RemarkBlock;

/** What a reader has opened or closed. It is about the view, and not in the text. */
export interface Folds {
	/** The parts of proofs that are closed. */
	closed: readonly string[];
	/** The explanations that were opened or closed, and whether they are open. The others are as they are at first. */
	opened: Readonly<Record<string, boolean>>;
	/** The explanations that were opened with all that is in them. What Lean sends later is open there, too, unless the reader closes it. */
	whole?: readonly string[];
}

export interface BlockDocument {
	blocks: DocBlock[];
	folds?: Folds;
	structuredFromLean: boolean;
	/** The text was edited after Lean's last answer. What that says of a sentence stays on the page, but nobody knows whether it is still right. */
	isAhead?: boolean;
	/** What Lean says that a command can start with here, also commands that the author has made. */
	commandWords?: readonly string[];
	/** Which of the documents that were opened this is, since undo goes from one to another. */
	openId?: string;
}

export interface ViewLineOwner {
	kind: 'prelude' | 'prose' | 'header' | 'step' | 'remark';
	blockId: string;
	blockIdx: number;
	lineOffset: number;
	stepPath?: StepPath;
	stepId?: string;
	/** The line shows the whole step, with the steps inside it. */
	coversSubtree?: boolean;
	/** The bullet that a section puts over the indentation of its first step. */
	bullet?: string;
	/** The view that a line outside of a proof was typed in. */
	typedIn?: LineOrigin;
	/** The line is the source as it is written. */
	isRaw?: boolean;
	/** What else is on this line: pieces of the source that go on in it. */
	others?: ViewLineOwner[];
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
	/** The text of the view before the change, if it can be another one than the newest. */
	shownText?: string;
	/** The text came from the clipboard, or was dropped here. */
	isPasted?: boolean;
}

/** Typed block-level edit operations. Each touches only its target block. */
export type BlockOp =
	| { op: 'replace_prose'; blockId: string; lines: string[] }
	| {
			op: 'replace_prelude';
			blockId: string;
			rawLines: string[];
			typedIn?: (LineOrigin | undefined)[];
	  }
	/** Only the title. The statement stays as the author wrote it. */
	| { op: 'rename_decl'; blockId: string; title: string; rawHeaderLines: string[] }
	| { op: 'replace_decl_header'; blockId: string; language: StepLanguage; rawHeaderLines: string[] }
	| {
			op: 'replace_steps';
			blockId: string;
			parentPath?: StepPath;
			startIdx: number;
			deleteCount: number;
			steps: StepNode[];
			/** What comes after the declaration, if the last lines of the edit are not part of it. */
			trailing?: DocBlock[];
	  }
	| {
			op: 'insert_steps';
			blockId: string;
			parentPath?: StepPath;
			index: number;
			steps: StepNode[];
			/** They were typed over the `sorry` that closes an unfinished proof or section. */
			overSorry: boolean;
	  }
	| {
			op: 'delete_steps';
			blockId: string;
			parentPath?: StepPath;
			startIdx: number;
			deleteCount: number;
	  }
	| { op: 'replace_remark'; blockId: string; stepId: string; rawLines: string[] }
	| { op: 'insert_block'; index: number; block: DocBlock }
	| { op: 'delete_block'; blockId: string }
	| { op: 'replace_block_range'; startIdx: number; deleteCount: number; blocks: DocBlock[] }
	| {
			op: 'replace_unstructured';
			rawLines: string[];
			typedIn?: (LineOrigin | undefined)[];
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
	leanSection: s.leanSection && { ...s.leanSection },
	children: s.children.map(cloneStepNode),
	richText: s.richText ? [...s.richText] : undefined,
	hybridSpan: s.hybridSpan ? { ...s.hybridSpan } : undefined
});

/** Deep-clone a document block (including theorem step trees and nested children). */
export function cloneBlock(b: DocBlock): DocBlock {
	if (b.kind === 'prelude')
		return { ...b, rawLines: [...b.rawLines], typedIn: b.typedIn && [...b.typedIn] };
	if (b.kind === 'remark') return { ...b, rawLines: [...b.rawLines] };
	if (b.kind === 'prose')
		return {
			...b,
			lines: [...b.lines],
			rawLeanLines: b.rawLeanLines ? [...b.rawLeanLines] : undefined
		};
	return {
		...b,
		...(b.preface && { preface: [...b.preface] }),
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
	blocks: doc.blocks.map(cloneBlock),
	...(doc.isAhead && { isAhead: true }),
	...(doc.folds && { folds: doc.folds }),
	...(doc.commandWords && { commandWords: doc.commandWords }),
	...(doc.openId !== undefined && { openId: doc.openId })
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
