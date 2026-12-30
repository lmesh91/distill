import test from 'node:test';
import assert from 'node:assert/strict';
import { createGoalTracker, type GoalState, type Place } from './goalTracker.ts';
import type { GoalAtResult } from '../lean/client.ts';

const goalAt = ({ line, character }: Place, found = true): GoalAtResult => ({
	found,
	line,
	character,
	goalsBefore: [],
	goalsAfter: []
});

function setup() {
	const asked: { place: Place; answer: (r: GoalAtResult | null) => void }[] = [];
	const doc = { version: 1 };
	let state: GoalState = { goal: null, loading: false };
	const tracker = createGoalTracker({
		ask: (place) => new Promise((answer) => asked.push({ place, answer })),
		version: () => doc.version,
		onchange: (s) => (state = s),
		delayMs: 0
	});
	const settle = () => new Promise((r) => setTimeout(r, 2));
	return { tracker, asked, doc, settle, state: () => state };
}

test('a line without a proof shows no context, and not that of the line before', async () => {
	const { tracker, asked, settle, state } = setup();
	tracker.moved({ line: 3, character: 2 });
	await settle();
	asked[0].answer(goalAt(asked[0].place));
	await settle();
	assert.equal(state().goal?.line, 3);
	// Before Lean answers, the old context is gone already.
	tracker.moved({ line: 6, character: 0 });
	assert.equal(state().goal, null);
	await settle();
	asked[1].answer(goalAt(asked[1].place, false));
	await settle();
	assert.deepEqual(state(), { goal: null, loading: false });
});

test('answers that come late are dropped', async () => {
	const { tracker, asked, settle, state } = setup();
	tracker.moved({ line: 3, character: 2 });
	await settle();
	tracker.moved({ line: 9, character: 2 });
	await settle();
	asked[1].answer(goalAt(asked[1].place));
	await settle();
	asked[0].answer(goalAt(asked[0].place));
	await settle();
	assert.equal(state().goal?.line, 9);
});

test('an answer that arrives after the cursor has moved on is not shown while the next is waited for', async () => {
	const { tracker, asked, settle, state } = setup();
	tracker.moved({ line: 3, character: 2 });
	await settle();
	tracker.moved({ line: 6, character: 0 });
	asked[0].answer(goalAt(asked[0].place));
	await Promise.resolve();
	assert.equal(state().goal, null);
	await settle();
});

test('an edit takes the context away, and an answer about the old text is dropped', async () => {
	const { tracker, asked, doc, settle, state } = setup();
	tracker.moved({ line: 3, character: 2 });
	await settle();
	asked[0].answer(goalAt(asked[0].place));
	await settle();
	tracker.refresh();
	doc.version = 2;
	asked[1].answer(goalAt(asked[1].place));
	await settle();
	assert.equal(state().loading, true);
	tracker.edited();
	assert.equal(state().goal, null);
	tracker.refresh();
	asked[2].answer(goalAt(asked[2].place));
	await settle();
	assert.equal(state().goal?.line, 3);
});

test('moving within a line keeps what is shown until the answer', async () => {
	const { tracker, asked, settle, state } = setup();
	tracker.moved({ line: 3, character: 2 });
	await settle();
	asked[0].answer(goalAt(asked[0].place));
	await settle();
	tracker.moved({ line: 3, character: 5 });
	assert.equal(state().goal?.character, 2);
	await settle();
	asked[1].answer(null);
	await settle();
	assert.deepEqual(state(), { goal: null, loading: false });
});

test('nothing is shown after the page is left', async () => {
	const { tracker, asked, settle, state } = setup();
	tracker.moved({ line: 3, character: 2 });
	await settle();
	tracker.dispose();
	asked[0].answer(goalAt(asked[0].place));
	await settle();
	assert.equal(state().goal, null);
});

test('each tactic of one sentence is a place of its own', async () => {
	const { tracker, asked, settle, state } = setup();
	const inLean = (line: number): Place => ({
		line: 3,
		character: 2,
		inLean: { line, character: 2, text: 'a' }
	});
	tracker.moved(inLean(10));
	await settle();
	asked[0].answer(goalAt(asked[0].place));
	await settle();
	assert.ok(state().goal);
	// The sentence is the same, and the tactic is another one.
	tracker.moved(inLean(11));
	assert.equal(state().goal, null);
	await settle();
	assert.equal(asked.length, 2);
	// Lean has checked it now.
	tracker.refreshInLean();
	assert.equal(asked.length, 3);
	tracker.moved({ line: 3, character: 2 });
	await settle();
	assert.equal(asked.length, 4);
	tracker.refreshInLean();
	assert.equal(asked.length, 4);
});
