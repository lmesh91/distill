import type { Diagnostic, DocumentInspection, Unchecked } from '$lib/lean/client';
import { isAtWork } from './leanStatus.ts';
import { isFullyVerified, statedDifferently, type Disagreements } from './verification.ts';

export type ViewMode = 'document' | 'code' | 'split';
export type LeanViewStatus = 'idle' | 'checking' | 'verified' | 'error';

export interface DocumentStatusInput {
	leanDiagnostics: Diagnostic[];
	leanViewDiagnostics: Diagnostic[];
	leanStatus: string;
	leanViewStatus: LeanViewStatus;
	structuredFromLean: boolean;
	inspection: DocumentInspection | null;
	/** Whether `inspection` describes the text now in the editor, not an earlier version of it. */
	inspectionIsCurrent: boolean;
	/** What the generated Lean declares, as Lean has read it. */
	leanViewInspection?: DocumentInspection | null;
	hybridSource: string;
	lastEditAt: number;
}

export interface DocumentStatusResult {
	hybridErrorCount: number;
	leanViewErrorCount: number;
	hybridWarningCount: number;
	disallowedAxiomList: string[];
	/** What keeps the document from being verified, although Lean reports no error. */
	unchecked: Unchecked[];
	/** What the author wrote is checked: every statement, every proof and every reason. */
	hybridVerified: boolean;
	/** The Lean that was generated for Code view checks by itself. It can, when the author's reasons do not. */
	leanViewVerified: boolean;
	/** Lean has refused a declaration, whether or not it has said why. */
	isRefused: boolean;
	/** Theorems that the generated Lean states in another way, if both have been checked. */
	disagreements: Disagreements | null;
	docHasErrors: boolean;
	awaitingInitialInspection: boolean;
	hasIncompleteProof: boolean;
	docStatus: string;
	errorCount: number;
	hasErrors: boolean;
	toolbarStatus: string;
}

/**
 * What a page may say of a document. Only `computeDocumentStatus` makes one, so no page has a rule of its own for what is verified: Lean's list of
 * problems does not say it, since `sorry` is a warning and an axiom is nothing at all.
 */
export type Verdict = Pick<DocumentStatusResult, 'toolbarStatus' | 'hasErrors' | 'hybridVerified'>;

/**
 * What is not checked and what Lean says nothing about, as notes for the list of problems: the reader
 * has to learn why a document without errors is not verified.
 */
export function uncheckedNotes(unchecked: Unchecked[], diagnostics: Diagnostic[]): Diagnostic[] {
	const lines = new Set(diagnostics.map((d) => d.range.start.line));
	return unchecked
		.filter((u) => !lines.has(u.line))
		.map((u) => ({
			severity: 2,
			message: `Not checked: ${u.what}. The reason is that ${u.reason}.`,
			range: { start: { line: u.line, character: 0 }, end: { line: u.line, character: 0 } }
		}));
}

/**
 * Pure verification and toolbar status computation driven strictly by Lean's
 * structured `VerificationSummary` fields and diagnostic severities (never by
 * regex matching diagnostic text).
 */
export function computeDocumentStatus(input: DocumentStatusInput): DocumentStatusResult {
	const {
		leanDiagnostics,
		leanViewDiagnostics,
		leanStatus,
		leanViewStatus,
		structuredFromLean,
		inspection,
		inspectionIsCurrent: isOfThisText,
		hybridSource,
		lastEditAt,
		leanViewInspection = null
	} = input;

	// Lean still confirms a draft, and until then it is as if there were no answer.
	const inspectionIsCurrent = isOfThisText && !inspection?.isDraft;

	const hybridErrorCount = leanDiagnostics.filter((d) => d.severity === 1).length;
	const leanViewErrorCount = leanViewDiagnostics.filter((d) => d.severity === 1).length;
	const hybridWarningCount = leanDiagnostics.filter((d) => d.severity === 2).length;

	const declarations = inspection?.declarations ?? [];
	const unchecked = inspection?.accounting?.unchecked ?? [];
	const disallowedAxiomList = declarations.flatMap((d) => d.verification?.disallowedAxioms ?? []);

	const hybridVerified =
		inspectionIsCurrent &&
		hybridErrorCount === 0 &&
		(leanStatus === 'Done' || leanStatus === 'Ready') &&
		structuredFromLean &&
		isFullyVerified(inspection);

	const leanViewVerified =
		inspectionIsCurrent &&
		leanViewErrorCount === 0 &&
		structuredFromLean &&
		leanViewStatus === 'verified';

	const docHasErrors = hybridErrorCount > 0;
	const awaitingInitialInspection =
		!structuredFromLean &&
		inspection === null &&
		// Lean can have answered that it knows nothing about the text, such as when that does not import Distill.
		!inspectionIsCurrent &&
		lastEditAt === 0 &&
		!docHasErrors &&
		hybridSource.trim().length > 0 &&
		isAtWork(leanStatus);

	const hasIncompleteProof =
		unchecked.some((u) => u.status === 'partial') ||
		declarations.some((d) => {
			const v = d.verification;
			if (!v) return false;
			return v.hasSorry || v.status === 'partial';
		});

	const isSettled = leanStatus === 'Done' || leanStatus === 'Ready';
	const docStatus = docHasErrors
		? 'Needs fix'
		: // Nothing more comes, and what Lean has said before can be about another text.
			!isAtWork(leanStatus)
			? leanStatus
			: isSettled && inspection !== null && !inspectionIsCurrent
				? 'Checking…'
				: disallowedAxiomList.length > 0
					? `Disallowed axiom: ${disallowedAxiomList[0]}`
					: hybridVerified
						? 'Verified'
						: hasIncompleteProof
							? 'Incomplete'
							: unchecked.length > 0
								? 'Unchecked'
								: hybridWarningCount > 0
									? 'Warnings'
									: leanStatus === 'Done' || leanStatus === 'Ready'
										? 'Ready'
										: leanStatus;

	// The badge is about the document. Another view of it does not change what is proved, so what the
	// generated Lean does is said beside that Lean, and not here.
	const errorCount = hybridErrorCount;
	const hasErrors = docHasErrors;
	const toolbarStatus = hasErrors ? 'Needs fix' : docStatus;
	const disagreements = leanViewVerified ? statedDifferently(inspection, leanViewInspection) : null;

	return {
		hybridErrorCount,
		leanViewErrorCount,
		hybridWarningCount,
		disallowedAxiomList,
		unchecked,
		hybridVerified,
		leanViewVerified,
		isRefused: isOfThisText && declarations.some((d) => d.verification?.status === 'error'),
		disagreements,
		docHasErrors,
		awaitingInitialInspection,
		hasIncompleteProof,
		docStatus,
		errorCount,
		hasErrors,
		toolbarStatus
	};
}
