import test from 'node:test';
import assert from 'node:assert/strict';
import { createDetailLoader } from './detailLoader.ts';
import type { InteractiveStep } from '../lean/client.ts';

const one = { declName: 't', stepId: 's', leanId: 'step:t:0' };
const step: InteractiveStep = {
	id: 'd',
	kind: 'detail',
	text: [{ kind: 'text', text: 'Since A ⊆ B, x ∈ B.' }],
	leanSpans: [],
	sourceMode: 'lean',
	origin: 'generated',
	englishSource: 'Since A ⊆ B, x ∈ B.',
	nodeIds: [],
	hasExpansion: false,
	children: []
} as unknown as InteractiveStep;

function setup(answers: (InteractiveStep[] | null)[]) {
	const doc = { text: 'first' };
	const asked: string[] = [];
	const loaded: string[] = [];
	const loader = createDetailLoader({
		ask: async (_, leanId) => {
			asked.push(leanId);
			return answers.length > 1 ? answers.shift()! : answers[0];
		},
		version: () => doc.text,
		onload: (stepId, _, details) => loaded.push(`${stepId}:${details.length}`),
		delayMs: 1
	});
	const settle = (ms = 5) => new Promise((r) => setTimeout(r, ms));
	return { doc, asked, loaded, loader, settle };
}

test('an explanation that is open is asked for once', async () => {
	const { loader, asked, loaded, settle } = setup([[step]]);
	loader.load([one]);
	loader.load([one]);
	await settle();
	loader.load([one]);
	await settle();
	assert.deepEqual([asked, loaded], [[one.leanId], ['s:1']]);
});

test('if Lean does not answer, it is asked again', async () => {
	const { loader, asked, loaded, settle } = setup([null, null, [step]]);
	loader.load([one]);
	await settle(40);
	assert.equal(asked.length, 3);
	assert.deepEqual(loaded, ['s:1']);
});

test('what comes for an older text is left, and the new text is asked about', async () => {
	const { loader, doc, asked, loaded, settle } = setup([[step]]);
	loader.load([one]);
	doc.text = 'second';
	await settle();
	assert.deepEqual(loaded, []);
	loader.load([one]);
	await settle();
	assert.deepEqual([asked.length, loaded], [2, ['s:1']]);
});

test('nothing comes to a page that is gone', async () => {
	const { loader, loaded, settle } = setup([null, [step]]);
	loader.load([one]);
	loader.dispose();
	await settle(20);
	assert.deepEqual(loaded, []);
});
