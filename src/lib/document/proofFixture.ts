/** Small proofs as Lean returns them, for tests. */
import type { InteractiveDecl, InteractiveStep, VerificationSummary } from '$lib/lean/client';
import {
	createUnstructuredDocument,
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
	folded: true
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
