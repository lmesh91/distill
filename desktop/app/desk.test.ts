import assert from 'node:assert/strict';
import { test, mock } from 'node:test';
import { setTimeout as pause } from 'node:timers/promises';
import type { Opening } from '../../src/lib/platform/platform.ts';
import type { Bridge, VersionedState } from '../shell/bridge.ts';
import { createAppDesk } from './desk.ts';

type Put = Parameters<Bridge['desk']['put']>;

/** A page with the program around it. `take` can fail, or wait. */
function setup(take: (...said: Put) => unknown = () => {}) {
	Object.assign(globalThis, {
		addEventListener: () => {},
		HTMLElement: class {},
		document: { documentElement: { inert: false }, activeElement: null }
	});
	mock.method(console, 'error', () => {});
	const taken: Put[] = [];
	const texts = new Map<string, string>();
	let say: (state: VersionedState) => void = () => {};
	let page!: Parameters<Bridge['onClosing']>[0];
	const opened = async (id: string): Promise<Opening | undefined> =>
		texts.has(id) ? { id, source: texts.get(id)! } : undefined;
	const desk = createAppDesk({
		onClosing: (given) => ((page = given), () => {}),
		desk: {
			opening: () => undefined,
			async put(...said) {
				await take(...said);
				taken.push(said);
				texts.set(said[0], said[2]);
			},
			onState: (run) => ((say = run), () => {}),
			dismiss() {},
			list: async () => [...texts].map(([id]) => ({ id, title: `kept ${id}`, savedAt: 1 })),
			openDraft: opened,
			remove: async (id) => void texts.delete(id),
			showDamaged() {},
			open: async () => undefined,
			openFileOf: opened,
			openDropped: async () => undefined,
			save: async () => ({ name: 'a.lean' }),
			export: async () => ({ name: 'a.lean' })
		}
	});
	let state!: Parameters<Parameters<typeof desk.subscribe>[0]>[0];
	desk.subscribe((next) => (state = next));
	return {
		desk,
		taken,
		texts,
		hold: () => page.hold(),
		say: (next: VersionedState) => say(next),
		state: () => state
	};
}

/** Fails for the texts that `isRefused` names, until `heal` is called. */
function failing(isRefused: (source: string) => boolean) {
	let isBroken = true;
	const take = (_id: string, _version: number, source: string) => {
		if (isBroken && isRefused(source)) throw new Error('injected');
	};
	return { take, heal: () => (isBroken = false) };
}

const last = (taken: Put[], id: string) => taken.findLast((said) => said[0] === id)?.[2];

test('a text that could not be sent is sent again, also when another document is open', async () => {
	const { take, heal } = failing((source) => source.includes('LAST'));
	const { desk, taken, texts, state } = setup(take);
	desk.put('A', 'one', false);
	desk.put('A', 'one LAST', false);
	await pause(300);
	assert.equal(state().label, 'Not saved');
	assert.deepEqual(state().notices, [{ kind: 'problem', problem: 'unavailable', isOther: false }]);
	desk.put('B', 'two', false);
	await pause(10);
	assert.equal(texts.get('B'), 'two');
	assert.deepEqual(state().notices, [{ kind: 'problem', problem: 'unavailable', isOther: true }]);
	heal();
	await pause(1100);
	assert.equal(texts.get('A'), 'one LAST');
	assert.equal(last(taken, 'A'), 'one LAST');
	assert.equal(taken.at(-1)![4], false, 'the document that is open stays the one that is open');
	assert.deepEqual(state().notices, []);
});

test('a document that the author goes back to has what they typed last in it', async () => {
	const { take, heal } = failing((source) => source.includes('LAST'));
	const { desk, hold } = setup(take);
	desk.put('A', 'one', false);
	desk.put('A', 'one LAST', false);
	desk.put('B', 'two', false);
	await pause(10);
	const entries = await desk.list();
	assert.equal(entries.filter(({ id }) => id === 'A').length, 1);
	const opening = await desk.openDraft({ id: 'A', title: '', savedAt: 0 });
	assert.equal(opening?.source, 'one LAST');
	heal();
	await hold();
});

test('a document that the program has never heard of is in the list, and can be opened', async () => {
	const { take, heal } = failing((source) => source.startsWith('new'));
	const { desk, hold } = setup(take);
	desk.put('A', 'new document', false);
	desk.put('B', 'two', false);
	await pause(10);
	assert.ok((await desk.list()).some(({ id }) => id === 'A'));
	assert.equal((await desk.openDraft({ id: 'A', title: '', savedAt: 0 }))?.source, 'new document');
	heal();
	await hold();
});

test('the window does not close before every document is taken', async () => {
	const { take, heal } = failing((source) => source.includes('LAST'));
	const { desk, texts, hold } = setup(take);
	desk.put('A', 'one LAST', false);
	desk.put('B', 'two', false);
	let isHeld = false;
	const held = Promise.resolve(hold()).then(() => (isHeld = true));
	await pause(200);
	assert.equal(isHeld, false);
	heal();
	await held;
	assert.equal(texts.get('A'), 'one LAST');
});

test('an answer about an older text does not say that the newer one is there', async () => {
	const answers: (() => void)[] = [];
	const { desk, hold } = setup(() => new Promise<void>((resolve) => answers.push(resolve)));
	desk.put('A', 'one', false);
	desk.put('A', 'one two', false);
	let isHeld = false;
	const held = Promise.resolve(hold()).then(() => (isHeld = true));
	await pause(100);
	assert.equal(answers.length, 2);
	answers[0]();
	await pause(10);
	assert.equal(isHeld, false);
	answers[1]();
	await held;
});

test('what the author has deleted is not sent any more', async () => {
	const { take, heal } = failing((source) => source.includes('LAST'));
	const { desk, texts, hold } = setup(take);
	desk.put('A', 'one LAST', false);
	desk.put('B', 'two', false);
	await pause(10);
	await desk.remove({ id: 'A', title: '', savedAt: 0 });
	heal();
	await hold();
	assert.deepEqual([...texts.keys()], ['B']);
});
