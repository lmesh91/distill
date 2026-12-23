import test, { mock } from 'node:test';
import assert from 'node:assert/strict';
import { createLeanViewCheck } from './leanViewCheck.ts';
import type { LeanViewStatus } from '../lean/client.ts';

/** Lean says the result of the text that it has last, also if that is sent again. */
function setup() {
	mock.timers.enable({ apis: ['setTimeout'] });
	let status: LeanViewStatus = 'idle';
	const asked: string[] = [];
	const check = createLeanViewCheck({
		verify: (text) => {
			asked.push(text);
			setTimeout(() => (status = 'verified'), 50);
		},
		setStatus: (s) => (status = s)
	});
	// Step by step, so that a timer can start another one.
	const wait = (ms: number) => {
		for (let t = 0; t < ms; t += 10) mock.timers.tick(10);
	};
	return { check, asked, status: () => status, wait };
}

test('an edit that is taken back at once does not leave "Checking…"', () => {
	try {
		const { check, asked, status, wait } = setup();
		check.show('A', true);
		assert.equal(status(), 'checking');
		wait(200);
		assert.equal(status(), 'verified');
		check.show('B', true);
		wait(100);
		check.show('A', true);
		wait(200);
		assert.equal(status(), 'verified');
		assert.deepEqual(asked, ['A', 'A']);
	} finally {
		mock.timers.reset();
	}
});

test('text that did not change is not checked again', () => {
	try {
		const { check, asked, status, wait } = setup();
		for (const text of ['A', 'A']) {
			check.show(text, true);
			wait(200);
		}
		assert.deepEqual(asked, ['A']);
		// For a while there is a sentence without Lean.
		check.show('A', false);
		assert.equal(status(), 'verified');
		check.show('B', false);
		assert.equal(status(), 'idle');
		check.show('A', true);
		wait(200);
		assert.equal(status(), 'verified');
		check.reset();
		assert.equal(status(), 'idle');
		check.show('A', true);
		wait(200);
		assert.equal(status(), 'verified');
	} finally {
		mock.timers.reset();
	}
});
