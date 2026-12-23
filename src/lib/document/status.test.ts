/* eslint-disable @typescript-eslint/no-explicit-any -- fixtures are partial inspections */
import test from 'node:test';
import assert from 'node:assert/strict';
import { computeDocumentStatus, type DocumentStatusInput } from './status.ts';
import type { DocumentInspection } from '../lean/client.ts';

function makeInspection(
	status: 'verified' | 'partial',
	hasSorry = false,
	disallowedAxioms: string[] = []
): DocumentInspection {
	return {
		declarations: [
			{
				declName: 'foo',
				role: 'theorem',
				statement: [],
				steps: [],
				verification: {
					status,
					hasSorry,
					disallowedAxioms
				}
			} as any
		],
		lines: [],
		notations: [],
		schemaVersion: 2,
		semanticTokens: [],
		accounting: {
			isComplete: true,
			obligations: 1,
			unchecked: [],
			isVerified: status === 'verified' && !hasSorry && disallowedAxioms.length === 0
		}
	};
}

function baseInput(overrides: Partial<DocumentStatusInput> = {}): DocumentStatusInput {
	return {
		leanDiagnostics: [],
		leanViewDiagnostics: [],
		leanStatus: 'Ready',
		leanViewStatus: 'verified',
		structuredFromLean: true,
		inspection: makeInspection('verified'),
		inspectionIsCurrent: true,
		viewMode: 'document',
		declCount: 1,
		hybridSource: 'theorem foo : True := by trivial',
		lastEditAt: 1,
		...overrides
	};
}

test('computeDocumentStatus reports Verified when VerificationSummary is verified and 0 errors', () => {
	const res = computeDocumentStatus(baseInput());
	assert.equal(res.hybridVerified, true);
	assert.equal(res.docStatus, 'Verified');
	assert.equal(res.toolbarStatus, 'Verified');
	assert.equal(res.hasIncompleteProof, false);
});

test('computeDocumentStatus detects Incomplete from VerificationSummary without matching diagnostic text', () => {
	const res = computeDocumentStatus(
		baseInput({
			inspection: makeInspection('partial', true),
			leanDiagnostics: []
		})
	);
	assert.equal(res.hasIncompleteProof, true);
	assert.equal(res.docStatus, 'Incomplete');
	assert.equal(res.hybridVerified, false);

	// A warning mentioning the word "sorry" in a comment or unrelated diagnostic does NOT trigger Incomplete
	const falsePositive = computeDocumentStatus(
		baseInput({
			inspection: makeInspection('verified', false),
			leanDiagnostics: [
				{
					range: { start: { line: 0, character: 0 }, end: { line: 0, character: 5 } },
					severity: 2,
					message: 'unused variable sorry_var'
				}
			]
		})
	);
	assert.equal(falsePositive.hasIncompleteProof, false);
	assert.equal(falsePositive.docStatus, 'Verified');
});

test('computeDocumentStatus surfaces disallowed axioms and split-view verification', () => {
	const ax = computeDocumentStatus(
		baseInput({
			inspection: makeInspection('partial', false, ['myCustomAxiom'])
		})
	);
	assert.equal(ax.docStatus, 'Disallowed axiom: myCustomAxiom');

	const split = computeDocumentStatus(
		baseInput({
			viewMode: 'split',
			leanViewStatus: 'checking'
		})
	);
	assert.equal(split.toolbarStatus, 'Checking…');
});

test('computeDocumentStatus never reports Verified from an inspection of earlier text', () => {
	for (const viewMode of ['document', 'code', 'split'] as const) {
		const res = computeDocumentStatus(baseInput({ inspectionIsCurrent: false, viewMode }));
		assert.equal(res.toolbarStatus, 'Checking…', viewMode);
		assert.equal(res.hybridVerified || res.leanViewVerified, false, viewMode);
	}
});

test('computeDocumentStatus reports an unfinished proof as Incomplete in every view', () => {
	for (const viewMode of ['document', 'code', 'split'] as const) {
		const res = computeDocumentStatus(
			baseInput({ inspection: makeInspection('partial', true), leanViewStatus: 'idle', viewMode })
		);
		assert.equal(res.toolbarStatus, 'Incomplete', viewMode);
	}
});

test('what is not shown can keep a document from being verified', () => {
	const hidden = (over: object) => {
		const inspection = makeInspection('verified');
		inspection.accounting = { ...inspection.accounting!, ...over };
		return computeDocumentStatus(baseInput({ inspection }));
	};
	const sorry = hidden({
		obligations: 2,
		isVerified: false,
		unchecked: [
			{ what: 'theorem missing', line: 5, status: 'partial', reason: 'it depends on sorry' }
		]
	});
	assert.equal(sorry.toolbarStatus, 'Incomplete');
	assert.equal(sorry.unchecked.length, 1);
	const axiom = hidden({
		isVerified: false,
		unchecked: [
			{ what: 'axiom a', line: 5, status: 'unverified', reason: 'it depends on the axiom a' }
		]
	});
	assert.equal(axiom.docStatus, 'Unchecked');
	assert.equal(hidden({ isComplete: false, isVerified: false }).hybridVerified, false);
});

test('without an account of the document nothing is verified', () => {
	const inspection = makeInspection('verified');
	delete inspection.accounting;
	for (const viewMode of ['document', 'code', 'split'] as const) {
		const res = computeDocumentStatus(baseInput({ inspection, viewMode, leanViewStatus: 'idle' }));
		assert.notEqual(res.toolbarStatus, 'Verified');
	}
});
