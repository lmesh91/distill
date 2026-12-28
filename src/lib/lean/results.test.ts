import assert from 'node:assert/strict';
import { test } from 'node:test';
import { STOPPED } from '../document/leanStatus.ts';
import type { Diagnostic, LeanViewStatus } from './client.ts';
import { summarizeLeanResults } from './results.ts';

const error = {
	severity: 1,
	message: 'type mismatch',
	range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } }
} as Diagnostic;

test('the panel says what came of the check, and not only what Lean has said', () => {
	const said = (status: string, found: Diagnostic[], outcome?: LeanViewStatus) => {
		const { tone, headline } = summarizeLeanResults(status, found, outcome);
		return [tone, headline];
	};
	assert.deepEqual(said('Done', [error], 'error'), ['error', '1 error']);
	assert.deepEqual(said('Done', [], 'verified'), ['success', 'No errors or warnings']);
	assert.deepEqual(said('Done', [error], 'checking'), ['pending', 'Checking your proof…']);
	// Lean has refused something, and there is no message about it.
	assert.equal(said('Done', [], 'error')[0], 'error');
	assert.match(said('Done', [], 'error')[1], /not accept/);
	// Nobody could ask what came of it, or not everything is checked.
	assert.deepEqual(said('Done', [], 'idle'), ['warning', 'Not checked']);
	assert.equal(said('Checking…', [], 'idle')[0], 'pending');
	for (const status of [STOPPED, 'Disconnected', 'Lean initialization failed: x', 'Something new'])
		for (const outcome of [undefined, 'idle', 'error'] as const)
			assert.deepEqual(said(status, [error], outcome), ['offline', status]);
});

test('what is still to be written is no warning', () => {
	const todo = { ...error, severity: 2, message: 'This proof is not finished' } as Diagnostic;
	const doubt = { ...error, severity: 2, message: 'This leaves to the reader why' } as Diagnostic;
	const alone = summarizeLeanResults('Done', [todo]);
	assert.deepEqual(
		[alone.headline, alone.warnings, alone.items[0].label],
		['Not finished', 0, 'To do']
	);
	assert.equal(summarizeLeanResults('Done', [todo, doubt]).headline, '1 warning');
});
