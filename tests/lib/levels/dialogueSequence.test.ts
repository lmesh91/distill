import assert from 'node:assert/strict';
import test from 'node:test';
import {
	createDialogueSequence,
	type DialogueState
} from '../../../src/lib/levels/dialogueSequence.ts';

function fixture(durations = [100, 200]) {
	let now = 0;
	let id = 0;
	const queue = new Map<number, { at: number; callback: () => void }>();
	let state: DialogueState = { index: 0, phase: 'done', paused: false };
	const history: DialogueState[] = [];
	const sequence = createDialogueSequence(
		durations,
		(next) => {
			state = next;
			history.push(next);
		},
		{
			now: () => now,
			set: (callback, delay) => {
				const key = ++id;
				queue.set(key, { at: now + delay, callback });
				return key;
			},
			clear: (key) => {
				queue.delete(key as number);
			}
		}
	);
	return {
		sequence,
		history,
		state: () => state,
		pending: () => queue.size,
		tick(ms: number) {
			const end = now + ms;
			while (true) {
				const next = [...queue.entries()].sort((a, b) => a[1].at - b[1].at)[0];
				if (!next || next[1].at > end) break;
				now = next[1].at;
				queue.delete(next[0]);
				next[1].callback();
			}
			now = end;
		}
	};
}

test('one sequence completes each line before the next and cross-fades only at the end', () => {
	const f = fixture();
	f.sequence.start();
	f.tick(119);
	assert.deepEqual(f.state(), { index: 0, phase: 'typing', paused: false });
	f.tick(1);
	assert.equal(f.state().phase, 'reading');
	f.tick(1600);
	assert.deepEqual(f.state(), { index: 1, phase: 'typing', paused: false });
	f.tick(220 + 1600);
	assert.equal(f.state().phase, 'fading');
	f.tick(260);
	assert.equal(f.state().phase, 'done');
	assert.equal(f.pending(), 0);
});

test('pause preserves remaining time; resume does not restart or skip a line', () => {
	const f = fixture();
	f.sequence.start();
	f.tick(50);
	f.sequence.togglePause();
	f.tick(10000);
	assert.equal(f.state().phase, 'typing');
	assert.equal(f.state().paused, true);
	f.sequence.togglePause();
	f.tick(69);
	assert.equal(f.state().phase, 'typing');
	f.tick(1);
	assert.equal(f.state().phase, 'reading');
});

test('Show line and Next allow keyboard pacing even while paused', () => {
	const f = fixture();
	f.sequence.start();
	f.sequence.togglePause();
	f.sequence.advance();
	assert.deepEqual(f.state(), { index: 0, phase: 'reading', paused: true });
	f.sequence.advance();
	assert.deepEqual(f.state(), { index: 1, phase: 'typing', paused: true });
	f.tick(10000);
	assert.equal(f.state().index, 1);
	assert.equal(f.state().phase, 'typing');
});

test('Skip intro cancels old line timers and finishes after the fade', () => {
	const f = fixture();
	f.sequence.start();
	f.sequence.skip();
	assert.equal(f.state().phase, 'fading');
	f.tick(260);
	assert.equal(f.state().phase, 'done');
	const count = f.history.length;
	f.tick(10000);
	assert.equal(f.history.length, count);
});

test('turning off motion finishes immediately with no pending timers', () => {
	const f = fixture();
	f.sequence.start();
	f.sequence.finish();
	assert.equal(f.state().phase, 'done');
	assert.equal(f.pending(), 0);
	f.tick(10000);
	assert.equal(f.state().phase, 'done');
});

test('leaving a level cancels its sequence', () => {
	const f = fixture();
	f.sequence.start();
	const count = f.history.length;
	f.sequence.destroy();
	f.tick(10000);
	assert.equal(f.history.length, count);
	assert.equal(f.pending(), 0);
});

test('empty introductions finish immediately', () => {
	const f = fixture([]);
	f.sequence.start();
	assert.equal(f.state().phase, 'done');
	assert.equal(f.pending(), 0);
});
