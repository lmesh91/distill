import assert from 'node:assert/strict';
import { test } from 'node:test';
import { createPause } from './pause.ts';

test('a pause starts some time after the last edit, and ends with the next one', (t) => {
	t.mock.timers.enable({ apis: ['setTimeout'] });
	const seen: boolean[] = [];
	const pause = createPause({ onchange: (isPausing) => seen.push(isPausing), delayMs: 2000 });
	t.mock.timers.tick(10000);
	assert.deepEqual(seen, [], 'nobody has written anything');
	pause.edited();
	t.mock.timers.tick(1500);
	pause.edited();
	t.mock.timers.tick(1500);
	assert.deepEqual(seen, [false, false]);
	t.mock.timers.tick(500);
	assert.deepEqual(seen, [false, false, true]);
	pause.edited();
	pause.dispose();
	t.mock.timers.tick(10000);
	assert.deepEqual(seen, [false, false, true, false]);
});
