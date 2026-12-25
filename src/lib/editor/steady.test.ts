import assert from 'node:assert/strict';
import { test } from 'node:test';
import { createSteady } from './steady.ts';

test('it runs in a pause, and without one at the latest after a while', (t) => {
	t.mock.timers.enable({ apis: ['setTimeout', 'Date'] });
	let runs = 0;
	const steady = createSteady(() => runs++, { quiet: 300, most: 1000 });
	steady.later();
	t.mock.timers.tick(299);
	assert.equal(runs, 0);
	assert.equal(steady.isWaiting(), true);
	t.mock.timers.tick(1);
	assert.equal(runs, 1);
	assert.equal(steady.isWaiting(), false);
	// Someone types for ten seconds, ten times a second.
	for (let i = 0; i < 100; i++) {
		steady.later();
		t.mock.timers.tick(100);
	}
	assert.ok(runs >= 10, String(runs));
	steady.later();
	steady.stop();
	t.mock.timers.tick(5000);
	const before = runs;
	t.mock.timers.tick(5000);
	assert.equal(runs, before);
});
