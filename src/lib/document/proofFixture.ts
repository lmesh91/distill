/** Small proofs as Lean returns them, for tests. */
import type { InteractiveDecl, InteractiveStep, VerificationSummary } from '$lib/lean/client';
import { proofTrees, withFold, type Fold, type ProofTree, type Said } from './levels.ts';
import {
	createUnstructuredDocument,
	projectView,
	reconcileInspection,
	type BlockDocument
} from './hybridDocument.ts';

export const checked: VerificationSummary = {
	status: 'verified',
	statementVerified: true,
	proofVerified: true,
	hasSorry: false,
	hasGaps: false,
	skippedPasses: []
};

export const lineSpan = (startLine: number, endLine = startLine) => ({
	startLine,
	startChar: 0,
	endLine,
	endChar: 200
});

/** A step of Lean on some lines, with others inside it. */
export const leanStep = (
	id: string,
	english: string,
	lines: [number, number],
	...children: InteractiveStep[]
): InteractiveStep => ({
	id,
	kind: 'step',
	text: [{ kind: 'text', text: english }],
	leanSpans: [lineSpan(...lines)],
	sourceMode: 'lean',
	origin: 'authored',
	englishSource: english,
	originRelation: 'direct',
	nodeIds: [],
	hasExpansion: children.length > 0,
	children
});

export const detailOf = (step: InteractiveStep): InteractiveStep => ({
	...step,
	origin: 'generated',
	folded: true,
	isRead: true,
	isCovering: true
});

/** The document `lines` with one theorem, whose statement is the first line. */
export const proofDocument = (
	lines: string[],
	steps: InteractiveStep[],
	verification: VerificationSummary = checked,
	before: BlockDocument = createUnstructuredDocument(lines.join('\n')),
	more: Partial<InteractiveDecl> = {}
): BlockDocument =>
	reconcileInspection(
		before,
		{
			schemaVersion: 2,
			semanticTokens: [],
			lines: [],
			declarations: [
				{
					id: 'decl:t',
					declName: 't',
					role: 'theorem',
					span: lineSpan(0, lines.length - 1),
					headerSpan: lineSpan(0),
					bodySpan: lineSpan(1, lines.length - 1),
					headerOrigin: 'lean',
					englishHeader: 'distill theorem t\n  Then P.',
					verification,
					steps,
					...more
				}
			]
		},
		[]
	);

export const treeOf = (doc: BlockDocument): ProofTree => {
	const proj = projectView(doc, 'english');
	const [tree] = proofTrees(doc, proj);
	if (tree) checkMarks(tree, proj.lines);
	return tree;
};

/** No two marks of a proof have nothing between them. */
function checkMarks({ parts, explanations }: ProofTree, lines: string[]): void {
	const marks = [...parts, ...explanations].map((m) => m.from);
	marks.sort((a, b) => a.line - b.line || a.character - b.character);
	marks.forEach((b, i) => {
		const a = marks[i - 1];
		if (a?.line === b.line && !lines[a.line].slice(a.character, b.character).trim())
			throw new Error(`two marks next to each other in "${lines[a.line]}"`);
	});
}

/** The document after the reader has done something. */
export const folded = (doc: BlockDocument, fold: Fold): BlockDocument => ({
	...doc,
	folds: withFold(doc.folds, proofTrees(doc, projectView(doc, 'english')), fold)
});

/** The document after the reader has opened or closed the explanation on a line of the proof, counted from 0. */
export function toggled(doc: BlockDocument, line: number): BlockDocument {
	const tree = treeOf(doc);
	const { id, isOpen } = tree.explanations.find((e) => e.from.line === tree.line + 1 + line)!;
	return folded(doc, { kind: 'explanation', id, isOpen: !isOpen });
}

const sentences = (passage: Said[], indent: string): string[] =>
	passage.flatMap(({ text, below, isOpen }) => [
		indent + text.map((t) => (t.kind === 'atom' ? '' : t.text)).join(''),
		...(isOpen ? sentences(below, `${indent}  `) : [])
	]);

/** The proof as a reader sees it, where each line has one sentence: a passage is below its sentence, and indented. */
export function shownProof(doc: BlockDocument): string[] {
	const { line, explanations } = treeOf(doc);
	return projectView(doc, 'english').lines.flatMap((text, n) => {
		if (n <= line) return [];
		const own = explanations.filter((e) => e.isOpen && e.to.line === n);
		const indent = text.slice(0, text.length - text.trimStart().length);
		return [text, ...own.flatMap((e) => sentences(e.passage, `${indent}  `))];
	});
}
