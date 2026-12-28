import assert from 'node:assert/strict';
import { test } from 'node:test';
import { STOPPED } from '../document/leanStatus.ts';
import type { Diagnostic } from './client.ts';
import { statusOfLeanView, summarizeLeanResults } from './results.ts';

const error = {
	severity: 1,
	message: 'type mismatch',
	range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } }
} as Diagnostic;

test('a check that has ended is never said to go on', () => {
	const headline = (status: string, found: Diagnostic[]) =>
		summarizeLeanResults(status, found).headline;
	assert.equal(headline(statusOfLeanView('error'), [error]), '1 error');
	assert.equal(summarizeLeanResults(statusOfLeanView('error'), [error]).tone, 'error');
	assert.equal(headline(statusOfLeanView('verified'), []), 'No errors or warnings');
	assert.equal(
		headline(statusOfLeanView('checking'), [error]),
		'Checking your proof… 1 error so far'
	);
	for (const status of [STOPPED, 'Disconnected', 'Lean initialization failed: x', 'Something new'])
		assert.deepEqual(
			[summarizeLeanResults(status, [error]).tone, headline(status, [error])],
			['offline', status]
		);
});
