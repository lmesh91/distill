import assert from 'node:assert/strict';
import test from 'node:test';
import { rowMeant } from './cursorRow.ts';

const at = (top: number, left = 0) => ({ top, left });

test('a place where a line wraps is in the row that the arrow key goes to', () => {
	// The row at 100 ends where the one at 120 begins.
	assert.equal(rowMeant(100, true, at(100, 600), at(120)), 'start');
	assert.equal(rowMeant(140, false, at(100, 600), at(120)), 'start');
	assert.equal(rowMeant(120, false, at(100, 600), at(120)), 'end');
	assert.equal(rowMeant(80, true, at(100, 600), at(120)), 'end');
});

test('everywhere else there is nothing to choose', () => {
	assert.equal(rowMeant(100, true, at(120, 50), at(120, 50)), undefined);
	assert.equal(rowMeant(100, true, at(121, 50), at(120, 50)), undefined);
	// The last row
	assert.equal(rowMeant(120, true, at(100, 600), at(120)), undefined);
});
