/* eslint-disable @typescript-eslint/no-explicit-any -- fixtures are partial inspections */
import test from 'node:test';
import assert from 'node:assert/strict';
import { computeDocumentStatus, type DocumentStatusInput } from './status.ts';
import type { DocumentInspection } from '../lean/client.ts';
import { exportNote, UNSAID_STEP } from './verification.ts';

function makeInspection(
	status: 'verified' | 'partial',
	hasSorry = false,
	disallowedAxioms: string[] = []
): DocumentInspection {
	const isVerified = status === 'verified' && !hasSorry && disallowedAxioms.length === 0;
	return {
		isVerified,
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
			isVerified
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

test('an axiom that is not allowed is named', () => {
	const ax = computeDocumentStatus(
		baseInput({ inspection: makeInspection('partial', false, ['myCustomAxiom']) })
	);
	assert.equal(ax.docStatus, 'Disallowed axiom: myCustomAxiom');
});

test('the badge is about what the author wrote, whatever the generated Lean does', () => {
	const documents = {
		Verified: baseInput(),
		Incomplete: baseInput({ inspection: makeInspection('partial') }),
		'Needs fix': baseInput({
			leanDiagnostics: [
				{
					range: { start: { line: 0, character: 0 }, end: { line: 0, character: 5 } },
					severity: 1,
					message: 'no'
				}
			]
		}),
		'Checking…': baseInput({ inspectionIsCurrent: false })
	};
	for (const [badge, input] of Object.entries(documents))
		for (const leanViewStatus of ['idle', 'checking', 'verified', 'error'] as const) {
			const res = computeDocumentStatus({ ...input, leanViewStatus });
			assert.equal(res.toolbarStatus, badge, leanViewStatus);
			if (badge !== 'Verified') assert.equal(res.hybridVerified, false);
		}
	// And the Lean is judged by itself.
	assert.equal(computeDocumentStatus(documents.Incomplete).leanViewVerified, true);
	assert.equal(computeDocumentStatus(documents['Checking…']).leanViewVerified, false);
});

test('Lean that says something else than the document is found', () => {
	const stating = (...types: [string, string | null][]): DocumentInspection => {
		const inspection = makeInspection('verified');
		inspection.declarations = types.map(([declName, meaning]) => ({
			...inspection.declarations[0],
			declName,
			title: undefined,
			meaning
		}));
		return inspection;
	};
	const find = (document: DocumentInspection, generated: DocumentInspection | null) =>
		computeDocumentStatus(baseInput({ inspection: document, leanViewInspection: generated }))
			.disagreements;
	const both = stating(['a', 'P'], ['b', 'Q']);
	const same = { different: [], unknown: [] };
	assert.deepEqual(find(both, both), same);
	assert.deepEqual(find(both, stating(['a', 'P'], ['b', 'P ∨ Q'])), { ...same, different: ['b'] });
	assert.deepEqual(find(both, stating(['b', 'Q'])), { ...same, different: ['a'] });
	// One more is a difference, and what nobody knows is not taken for the same.
	assert.deepEqual(find(stating(['b', 'Q']), both), { ...same, different: ['a'] });
	assert.deepEqual(find(both, stating(['a', 'P'], ['b', null])), { ...same, unknown: ['b'] });
	assert.deepEqual(find(stating(['a', null]), stating(['a', null])), { ...same, unknown: ['a'] });
	const examples = stating(['_example', 'P'], ['_example', 'Q']);
	assert.deepEqual(find(examples, examples), same);
	assert.equal(find(examples, stating(['_example', 'Q'], ['_example', 'P']))?.different.length, 2);
	assert.equal(find(both, null), null);
});

test('computeDocumentStatus never reports Verified from an inspection of earlier text', () => {
	const res = computeDocumentStatus(baseInput({ inspectionIsCurrent: false }));
	assert.equal(res.toolbarStatus, 'Checking…');
	assert.equal(res.hybridVerified || res.leanViewVerified, false);
});

test('a draft is never verified, whatever it says', () => {
	const { inspection } = baseInput();
	const result = computeDocumentStatus({
		...baseInput(),
		inspection: { ...inspection!, isDraft: true }
	});
	assert.equal(result.docStatus, 'Checking…');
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
	assert.notEqual(computeDocumentStatus(baseInput({ inspection })).toolbarStatus, 'Verified');
});

test('a document that Lean has not answered about waits for it, but not once the connection is lost', () => {
	const waits = (leanStatus: string, inspectionIsCurrent = false) =>
		computeDocumentStatus(
			baseInput({
				leanStatus,
				inspection: null,
				inspectionIsCurrent,
				structuredFromLean: false,
				lastEditAt: 0
			})
		).awaitingInitialInspection;
	assert.equal(waits('Checking…'), true);
	assert.equal(waits('Disconnected: Lean exited'), false);
	assert.equal(waits('Disconnected. Is the relay running?'), false);
	// Whatever ends the work of Lean ends the waiting, also in words that nobody here knows.
	for (const end of [
		'Stopped',
		'Lean initialization failed: no memory',
		'Unable to connect to Lean.',
		'Something new'
	])
		assert.equal(waits(end), false, end);
	// Lean is done, and knows nothing about a file that does not import Distill.
	assert.equal(waits('Done', true), false);
});

test('when Lean is gone, the page says so, and not what it said of an earlier text', () => {
	const says = (leanStatus: string) =>
		computeDocumentStatus(
			baseInput({
				leanStatus,
				inspectionIsCurrent: false,
				inspection: makeInspection('partial', true)
			})
		).toolbarStatus;
	assert.equal(
		says('Lean initialization failed: no memory'),
		'Lean initialization failed: no memory'
	);
	assert.equal(says('Done'), 'Checking…');
});

test('whoever exports the Lean hears what is not known about it', () => {
	assert.equal(exportNote({ different: [], unknown: [] }, ''), null);
	// A step that is missing is said first, whatever else is known.
	const lean = `theorem t : P := by\n  ${UNSAID_STEP}Then Q.`;
	assert.match(exportNote({ different: [], unknown: ['c'] }, lean) ?? '', /one step .* as Lean/);
	assert.match(exportNote(null, '') ?? '', /has not compared/);
	assert.match(
		exportNote({ different: ['a', 'b'], unknown: ['c'] }, '') ?? '',
		/not say the same .* a, b\./
	);
	assert.match(exportNote({ different: [], unknown: ['c'] }, '') ?? '', /does not know .* c\./);
});
