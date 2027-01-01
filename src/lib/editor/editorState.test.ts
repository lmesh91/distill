/**
 * Unit tests for the editor document state machine (`editorState.ts`).
 */

import test from 'node:test';
import assert from 'node:assert/strict';
import { createEditorState, inspectionDeferRemainingMs, reduceEditorState } from './editorState.ts';
import { createUnstructuredDocument } from '../document/hybridDocument.ts';
import type { Diagnostic, DocumentInspection } from '../lean/client.ts';

const SAMPLE_SRC = `open Distill\ntheorem demo {A : Set Nat} : A ⊆ A := by\n  intro x hx\n  exact hx\n`;

const SAMPLE_INSPECTION: DocumentInspection = {
	schemaVersion: 2,
	declarations: [
		{
			id: 'decl:demo',
			declName: 'demo',
			role: 'theorem',
			span: { startLine: 1, startChar: 0, endLine: 3, endChar: 10 },
			headerSpan: { startLine: 1, startChar: 0, endLine: 1, endChar: 42 },
			bodySpan: { startLine: 2, startChar: 2, endLine: 3, endChar: 10 },
			headerOrigin: 'lean',
			attachedNotations: [],
			verification: {
				status: 'verified',
				statementVerified: true,
				proofVerified: true,
				hasSorry: false,
				hasGaps: false,
				skippedPasses: []
			},
			steps: []
		}
	],
	semanticTokens: [],
	lines: [],
	notations: [],
	mathSpans: []
};

const ERROR_DIAG: Diagnostic = {
	severity: 1,
	message: 'type mismatch',
	range: { start: { line: 3, character: 2 }, end: { line: 3, character: 10 } }
};

test('initial state is loading with firstPaint=true and no pending author view', () => {
	const s = createEditorState(SAMPLE_SRC);
	assert.equal(s.phase, 'loading');
	assert.equal(s.firstPaint, true);
	assert.equal(s.pendingAuthorView, null);
	assert.equal(s.docVersion, 0);
	assert.equal(s.inspectedVersion, -1);
});

test('first inspection transitions loading/inspecting -> ready and clears firstPaint', () => {
	let s = createEditorState(SAMPLE_SRC);
	s = reduceEditorState(s, { type: 'leanStatusChanged', status: 'Checking…' });
	assert.equal(s.phase, 'inspecting');
	s = reduceEditorState(s, {
		type: 'inspectionArrived',
		inspection: SAMPLE_INSPECTION,
		version: 0
	});
	assert.equal(s.phase, 'ready');
	assert.equal(s.firstPaint, false);
	assert.equal(s.inspectedVersion, 0);
	assert.equal(s.pendingAuthorView, null);
});

test('user edit records pendingAuthorView, increments editSeq, and moves to edited', () => {
	let s = createEditorState(SAMPLE_SRC);
	s = reduceEditorState(s, {
		type: 'inspectionArrived',
		inspection: SAMPLE_INSPECTION,
		version: 0
	});
	const editedDoc = createUnstructuredDocument(SAMPLE_SRC + '  -- note\n');
	s = reduceEditorState(s, {
		type: 'userEdited',
		view: 'english',
		nextDoc: editedDoc,
		now: 1000
	});
	assert.equal(s.phase, 'edited');
	assert.equal(s.pendingAuthorView, 'english');
	assert.equal(s.editSeq, 1);
	assert.equal(s.lastEditAt, 1000);
});

test('stale inspection result arriving during fast typing is rejected', () => {
	let s = createEditorState(SAMPLE_SRC);
	s = reduceEditorState(s, {
		type: 'inspectionArrived',
		inspection: SAMPLE_INSPECTION,
		version: 0
	});

	// Simulate fast typing in Lean view (versions 1, 2, 3)
	s = reduceEditorState(s, {
		type: 'userEdited',
		view: 'lean',
		nextDoc: createUnstructuredDocument(SAMPLE_SRC + '  -- a\n'),
		now: 2000
	});
	s = reduceEditorState(s, {
		type: 'userEdited',
		view: 'lean',
		nextDoc: createUnstructuredDocument(SAMPLE_SRC + '  -- ab\n'),
		now: 2100
	});
	s = reduceEditorState(s, { type: 'sourceSentToLean', version: 5 });
	assert.equal(s.docVersion, 5);
	assert.equal(s.phase, 'edited');

	// In-flight inspection for version 1 arrives late -> MUST be dropped
	const afterStale = reduceEditorState(s, {
		type: 'inspectionArrived',
		inspection: SAMPLE_INSPECTION,
		version: 1
	});
	assert.equal(afterStale, s);
	assert.equal(afterStale.phase, 'edited');
	assert.equal(afterStale.pendingAuthorView, 'lean');
	assert.equal(afterStale.inspectedVersion, 0);

	// Current inspection for version 5 arrives -> MUST be accepted
	const afterFresh = reduceEditorState(afterStale, {
		type: 'inspectionArrived',
		inspection: SAMPLE_INSPECTION,
		version: 5
	});
	assert.equal(afterFresh.phase, 'ready');
	assert.equal(afterFresh.pendingAuthorView, null);
	assert.equal(afterFresh.inspectedVersion, 5);
});

test('inspectionDeferRemainingMs defers during rapid typing and allows after quiet window', () => {
	let s = createEditorState(SAMPLE_SRC);
	assert.equal(inspectionDeferRemainingMs(s, 1000), 0);
	s = reduceEditorState(s, {
		type: 'userEdited',
		view: 'english',
		nextDoc: createUnstructuredDocument(SAMPLE_SRC + '\n'),
		now: 1000
	});
	assert.equal(inspectionDeferRemainingMs(s, 1100, 250), 160);
	assert.equal(inspectionDeferRemainingMs(s, 1300, 250), 0);
});

test('rapid character-by-character typing coalesces undo history', () => {
	let s = createEditorState(SAMPLE_SRC);
	s = reduceEditorState(s, {
		type: 'userEdited',
		view: 'lean',
		nextDoc: createUnstructuredDocument(SAMPLE_SRC + 'a'),
		now: 1000
	});
	const pastAfterFirst = s.history.past.length;
	s = reduceEditorState(s, {
		type: 'userEdited',
		view: 'lean',
		nextDoc: createUnstructuredDocument(SAMPLE_SRC + 'ab'),
		now: 1100
	});
	assert.equal(s.history.past.length, pastAfterFirst);
	assert.equal(s.editSeq, 2);
});

test('undo and redo increment docVersion and move back to edited', () => {
	let s = createEditorState(SAMPLE_SRC);
	s = reduceEditorState(s, {
		type: 'userEdited',
		view: 'english',
		nextDoc: createUnstructuredDocument(SAMPLE_SRC + '-- edit\n'),
		now: 1000
	});
	s = reduceEditorState(s, {
		type: 'inspectionArrived',
		inspection: SAMPLE_INSPECTION,
		version: 1
	});
	assert.equal(s.phase, 'ready');

	s = reduceEditorState(s, { type: 'undo' });
	assert.equal(s.phase, 'edited');
	assert.equal(s.editSeq, 2);

	s = reduceEditorState(s, { type: 'redo' });
	assert.equal(s.phase, 'edited');
	assert.equal(s.editSeq, 3);
});

test('diagnostics and offline transitions update phase cleanly', () => {
	let s = createEditorState(SAMPLE_SRC);
	s = reduceEditorState(s, {
		type: 'inspectionArrived',
		inspection: SAMPLE_INSPECTION,
		version: 0
	});
	assert.equal(s.phase, 'ready');

	s = reduceEditorState(s, { type: 'diagnosticsArrived', diagnostics: [ERROR_DIAG] });
	assert.equal(s.phase, 'error');

	s = reduceEditorState(s, { type: 'diagnosticsArrived', diagnostics: [] });
	assert.equal(s.phase, 'ready');

	s = reduceEditorState(s, { type: 'offline', message: 'server stopped' });
	assert.equal(s.phase, 'offline');
	assert.equal(s.errorMessage, 'server stopped');

	s = reduceEditorState(s, { type: 'sourceLoaded', source: SAMPLE_SRC });
	assert.equal(s.firstPaint, true);
	assert.equal(s.inspection, null);
});

test('all remaining transitions: inspectionStarted, docMutatedLocally, classifyLeanStatus, offline guard', () => {
	let s = createEditorState(SAMPLE_SRC);
	s = reduceEditorState(s, { type: 'inspectionStarted' });
	assert.equal(s.phase, 'inspecting');

	s = reduceEditorState(s, { type: 'leanStatusChanged', status: 'Connecting…' });
	assert.equal(s.phase, 'loading');

	s = reduceEditorState(s, { type: 'leanStatusChanged', status: 'Server offline' });
	assert.equal(s.phase, 'offline');
	// Inspection arriving while offline is ignored
	assert.equal(
		reduceEditorState(s, { type: 'inspectionArrived', inspection: SAMPLE_INSPECTION, version: 0 }),
		s
	);
	// sourceLoaded preserves offline phase & message
	const reloaded = reduceEditorState(s, { type: 'sourceLoaded', source: SAMPLE_SRC });
	assert.equal(reloaded.phase, 'offline');
	assert.equal(reloaded.errorMessage, 'Server offline');

	// Recovery via leanStatusChanged -> Done + inspectionArrived with fatal diag -> error
	s = reduceEditorState(s, { type: 'leanStatusChanged', status: 'Ready' });
	s = reduceEditorState(s, { type: 'diagnosticsArrived', diagnostics: [ERROR_DIAG] });
	s = reduceEditorState(s, {
		type: 'inspectionArrived',
		inspection: SAMPLE_INSPECTION,
		version: 0
	});
	assert.equal(s.phase, 'error');

	// docMutatedLocally updates present document without changing phase
	const mutated = createUnstructuredDocument(SAMPLE_SRC + '-- local\n');
	s = reduceEditorState(s, { type: 'docMutatedLocally', nextDoc: mutated });
	assert.equal(s.history.present, mutated);
});

test('a confirmation changes only the verdict, and an open question stays until it is answered', () => {
	const arrived = (state: ReturnType<typeof createEditorState>, inspection: DocumentInspection) =>
		reduceEditorState(state, { type: 'inspectionArrived', inspection, version: 0 });
	const unchecked = [{ what: 'a', line: 0, status: 'partial', reason: 'b' }] as never[];
	const verdict = { isComplete: true, obligations: 1, unchecked, isVerified: false };
	const first = arrived(createEditorState(SAMPLE_SRC), {
		...SAMPLE_INSPECTION,
		accounting: verdict
	});
	const draft = { ...SAMPLE_INSPECTION, isDraft: true };
	const shown = arrived(first, draft);
	assert.equal(shown.inspection?.isDraft, true);
	assert.deepEqual(shown.inspection?.accounting?.unchecked, unchecked);
	// A note stays with its line, and none is left of a line that has changed, or of another document.
	const noted = (before: string, line: number, after: string) => {
		const start = arrived(createEditorState(before), {
			...SAMPLE_INSPECTION,
			accounting: { ...verdict, unchecked: [{ what: 'a', line } as never] }
		});
		const state = reduceEditorState(start, {
			type: 'docMutatedLocally',
			nextDoc: createUnstructuredDocument(after)
		});
		return arrived(state, draft).inspection!.accounting!.unchecked.map((u) => u.line);
	};
	assert.deepEqual(noted('a\nb\nc\n', 2, 'a\nnew\nb\nc\n'), [3]);
	assert.deepEqual(noted('a\nb\nc\n', 0, 'a\nnew\nb\nc\n'), [0]);
	assert.deepEqual(noted('a\nb\nc\n', 1, 'a\nB\nc\n'), []);
	const done = { ...verdict, unchecked: [], isVerified: true };
	const confirmed = arrived(shown, { ...draft, isDraft: undefined, accounting: done });
	assert.equal(confirmed.inspection?.accounting?.isVerified, true);
	assert.equal(confirmed.history, shown.history);
	// If something reads differently, the document is read again.
	const other = arrived(shown, { ...SAMPLE_INSPECTION, declarations: [], accounting: done });
	assert.notEqual(other.history, shown.history);
});
