import type { Diagnostic, DocumentInspection, Unchecked } from '$lib/lean/client';
import { isFullyVerified } from './verification.ts';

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
	viewMode: ViewMode;
	declCount: number;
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
	hybridVerified: boolean;
	leanViewVerified: boolean;
	docHasErrors: boolean;
	awaitingInitialInspection: boolean;
	hasIncompleteProof: boolean;
	docStatus: string;
	errorCount: number;
	hasErrors: boolean;
	toolbarStatus: string;
}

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
		inspectionIsCurrent,
		viewMode,
		declCount,
		hybridSource,
		lastEditAt
	} = input;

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
		lastEditAt === 0 &&
		!docHasErrors &&
		hybridSource.trim().length > 0 &&
		leanStatus !== 'Disconnected' &&
		leanStatus !== 'Error' &&
		leanStatus !== 'Offline';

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

	const errorCount =
		viewMode === 'document'
			? hybridErrorCount
			: viewMode === 'code'
				? leanViewErrorCount
				: hybridErrorCount + leanViewErrorCount;

	const hasErrors = errorCount > 0 || (viewMode !== 'document' && leanViewStatus === 'error');

	let toolbarStatus: string;
	if (hasErrors) {
		toolbarStatus = 'Needs fix';
	} else if (viewMode === 'document') {
		toolbarStatus = docStatus;
	} else if (viewMode === 'code') {
		if (leanViewVerified) toolbarStatus = 'Verified';
		else if (leanViewStatus === 'checking' || docStatus === 'Checking…')
			toolbarStatus = 'Checking…';
		else if (hasIncompleteProof) toolbarStatus = 'Incomplete';
		else
			toolbarStatus =
				declCount === 0 && (leanStatus === 'Done' || leanStatus === 'Ready')
					? 'Ready'
					: 'Unchecked';
	} else {
		if (hybridVerified && leanViewVerified) toolbarStatus = 'Verified';
		else if (docStatus === 'Checking…' || leanViewStatus === 'checking')
			toolbarStatus = 'Checking…';
		else if (hasIncompleteProof) toolbarStatus = 'Incomplete';
		else
			toolbarStatus =
				declCount === 0 && (leanStatus === 'Done' || leanStatus === 'Ready')
					? 'Ready'
					: 'Unchecked';
	}

	return {
		hybridErrorCount,
		leanViewErrorCount,
		hybridWarningCount,
		disallowedAxiomList,
		unchecked,
		hybridVerified,
		leanViewVerified,
		docHasErrors,
		awaitingInitialInspection,
		hasIncompleteProof,
		docStatus,
		errorCount,
		hasErrors,
		toolbarStatus
	};
}
