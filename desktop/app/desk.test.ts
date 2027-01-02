/** The page's side of the documents and the program's side of them, both real, with real files and a wire that can fail. */
import assert from 'node:assert/strict';
import { mkdir, mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, mock, test } from 'node:test';
import { setTimeout as pause } from 'node:timers/promises';
import type { DeskState } from '../../src/lib/platform/platform.ts';
import { createShowing } from '../../src/lib/platform/showing.ts';
import { answerWith, pageNow } from '../shell/answer.ts';
import type { Bridge, PageNow, VersionedState } from '../shell/bridge.ts';
import { mayClose } from '../shell/closing.ts';
import { createDocuments } from '../shell/documents.ts';
import { createDrafts } from '../shell/drafts.ts';
import { createAppDesk } from './desk.ts';

const folder = await mkdtemp(join(tmpdir(), 'distill-desk-'));
/** A page goes on trying until it is heard, so these tests only end if it is in the end. */
const wires: { isLost: (what: string, texts: string[]) => boolean }[] = [];
after(async () => {
	for (const wire of wires) wire.isLost = () => false;
	await again();
	await rm(folder, { recursive: true, force: true, maxRetries: 5 });
});
mock.method(console, 'error', () => {});

let count = 0;
async function setup() {
	Object.assign(globalThis, {
		addEventListener() {},
		HTMLElement: class {},
		document: { documentElement: { inert: false }, activeElement: null }
	});
	const data = join(folder, String(++count));
	await mkdir(data);
	const file = join(data, 'paper.lean');
	const wire = {
		/** Whether a message is lost, by what the page asks and the texts that it has. */
		isLost: (() => false) as (what: string, texts: string[]) => boolean,
		path: file as string | undefined,
		/** How long a message takes. */
		delay: (() => 1) as (what: string) => number
	};
	wires.push(wire);
	let onState: (state: VersionedState) => void = () => {};
	let page!: Parameters<Bridge['onClosing']>[0];
	const drafts = createDrafts(join(data, 'drafts'), () => documents.draftsChanged());
	const documents = createDocuments(
		join(data, 'memory'),
		{
			whichFile: async () => wire.path,
			whereToSave: async () => wire.path,
			mayReplace: async () => false,
			mayRisk: async () => false
		},
		{ drafts, onstate: (state) => onState(state as VersionedState) }
	);
	await documents.load();
	/** The way to the program and back, where each takes a moment. */
	function on(name: string, what: (...values: never[]) => unknown) {
		const answer = answerWith(documents, what as (...values: unknown[]) => unknown);
		return async (now: PageNow, ...values: unknown[]) => {
			const sent = structuredClone([now, ...values]) as [PageNow, ...unknown[]];
			await pause(wire.delay(name));
			const texts = sent[0].waiting.map(({ source }) => source);
			if (wire.isLost(name, texts)) throw new Error('injected');
			const result = await answer(...sent);
			await pause(1);
			return structuredClone(result);
		};
	}
	const desk = createAppDesk({
		onClosing: (given) => ((page = given), () => {}),
		desk: {
			opening: documents.opening,
			onState: (run: typeof onState) => ((onState = run), () => {}),
			dismiss: documents.dismiss,
			showDamaged() {},
			put: on('put', () => {}),
			list: on('list', documents.list),
			openDraft: on('openDraft', documents.openDraft),
			remove: on('remove', documents.remove),
			open: on('open', documents.open),
			openFileOf: on('openFileOf', documents.openFileOf),
			openDropped: on('openDropped', () => documents.openAt(wire.path!)),
			save: on('save', documents.save),
			export: on('export', documents.export)
		} as unknown as Bridge['desk']
	});
	let state!: DeskState;
	desk.subscribe((next) => (state = next));
	const now = { id: '', source: '', isSample: false };
	const showing = createShowing(desk, {
		now: () => ({ ...now }),
		show: ({ id, source }) => Object.assign(now, { id, source })
	});
	return {
		wire,
		file,
		desk,
		drafts,
		now,
		state: () => state,
		show: showing.show,
		ask: showing.ask,
		type(source: string) {
			now.source = source;
			showing.say();
		},
		begin(source: string) {
			const opening = desk.begin(source);
			documents.begin(opening.id);
			showing.show(opening);
			return opening.id;
		},
		/** Closes the window. A page that is not heard is asked about, and the person stays. */
		close(asked: string[] = []) {
			const isLost = Promise.withResolvers<void>();
			const noAnswer = () => (isLost.resolve(), new Promise<never>(() => {}));
			return mayClose({
				async holdPage() {
					const sent = structuredClone(await page.hold());
					const texts = sent.waiting.map(({ source }) => source);
					if (wire.isLost('close', texts)) return noAnswer();
					const { length } = documents.hear(pageNow(sent));
					return length === sent.waiting.length ? 'said' : noAnswer();
				},
				askAboutCrash: async () => 'close',
				changes: documents.changes,
				requestsAreDone: documents.requestsAreDone,
				hasRequests: documents.hasRequests,
				hasFailedSince: documents.hasFailedSince,
				filesAreSaved: documents.settle,
				draftsAreWritten: drafts.settle,
				lost: documents.lost,
				lostWithoutFiles: documents.lostWithoutFiles,
				save: async () => false,
				askAboutLoss: async () => (asked.push('loss'), 'cancel'),
				askToWait: async (what) => (asked.push(what), 'stay'),
				isAsking: () => false,
				takesLong: () => isLost.promise
			});
		}
	};
}

const isLast = (_what: string, texts: string[]) => texts.some((text) => text.includes('LAST'));
const entry = (id: string) => ({ id, title: '', savedAt: 0 });
/** Until what was lost has been said again. */
const again = () => pause(1300);

test('a text that was lost on its way is said again, whatever is open by then', async () => {
	const { wire, begin, type, state, drafts, now } = await setup();
	const first = begin('one');
	wire.isLost = isLast;
	type('one LAST');
	await pause(300);
	assert.equal(state().label, 'Not saved');
	assert.deepEqual(state().notices, [{ kind: 'problem', problem: 'unavailable', isOther: false }]);
	const second = begin('two');
	await pause(20);
	assert.equal(state().notices[0]?.kind, 'problem');
	type('two and more');
	await pause(300);
	assert.equal(state().notices[0]?.kind, 'problem', 'typing goes on, and it is still not there');
	wire.isLost = () => false;
	await again();
	await drafts.settle();
	assert.equal(drafts.textOf(first), 'one LAST');
	assert.equal(drafts.textOf(second), 'two and more');
	assert.equal(now.id, second);
	assert.deepEqual(state().notices, []);
	assert.equal(state().id, second);
});

test('the window closes with every text, also one of another document that was lost before', async () => {
	const { wire, begin, type, close, drafts } = await setup();
	const first = begin('one');
	wire.isLost = (what) => what === 'put';
	type('one LAST');
	begin('two');
	await pause(20);
	assert.equal(await close(), true);
	assert.equal(drafts.textOf(first), 'one LAST');
});

test('a page that nobody hears is asked about, and nothing closes without the person', async () => {
	const { wire, begin, close } = await setup();
	begin('one LAST');
	wire.isLost = isLast;
	const asked: string[] = [];
	assert.equal(await close(asked), false);
	assert.deepEqual(asked, ['page']);
	wire.isLost = () => false;
	assert.equal(await close(), true);
});

test('who goes back to a document finds what they typed last in it, and in the list', async () => {
	const { wire, begin, type, desk } = await setup();
	const first = begin('one');
	wire.isLost = (what) => what === 'put';
	type('one LAST');
	begin('two');
	await pause(20);
	assert.deepEqual(
		(await desk.list()).map(({ id }) => id),
		[first]
	);
	assert.equal((await desk.openDraft(entry(first)))?.source, 'one LAST');
	// Even if the program cannot be reached at all.
	type('three');
	wire.isLost = () => true;
	const third = begin('new LAST');
	begin('two');
	await pause(20);
	assert.equal((await desk.openDraft(entry(third)))?.source, 'new LAST');
	wire.isLost = () => false;
	await again();
});

test('the list has all but the document that the author sees', async () => {
	const { wire, begin, desk, show, now } = await setup();
	const first = begin('one');
	await pause(20);
	wire.isLost = (what) => what === 'put';
	const second = begin('two');
	assert.deepEqual(
		(await desk.list()).map(({ id }) => id),
		[first]
	);
	show({ id: first, source: 'one LAST' });
	assert.deepEqual(
		(await desk.list()).map(({ id }) => id),
		[second]
	);
	await desk.remove(entry(now.id));
	assert.equal((await desk.openDraft(entry(first)))?.source, 'one LAST');
	wire.isLost = () => false;
	await again();
});

test('what the author deletes does not come back', async () => {
	const { wire, begin, type, desk, drafts } = await setup();
	const first = begin('one');
	await pause(20);
	wire.isLost = (what) => what === 'put';
	type('one LAST');
	begin('two');
	await pause(20);
	await desk.remove(entry(first));
	wire.isLost = () => false;
	await again();
	assert.deepEqual(await desk.list(), []);
	assert.equal(drafts.textOf(first), undefined);
});

test('to open a file as it is keeps what was typed last, as a draft of its own', async () => {
	const { wire, file, desk, ask, type, now, drafts } = await setup();
	await writeFile(file, 'file text');
	await ask(() => desk.open());
	wire.isLost = (what) => what === 'put';
	type('file text LAST');
	await pause(300);
	await ask(() => desk.openFileOf!(now.id));
	assert.equal(now.source, 'file text');
	wire.isLost = () => false;
	await again();
	await drafts.settle();
	assert.ok(drafts.all().some(({ text }) => text === 'file text LAST'));
});

test('to open or drop the file of a document with a newer text says so', async () => {
	for (const way of ['open', 'openDropped'] as const) {
		const { wire, file, desk, ask, type, begin, now, state } = await setup();
		await writeFile(file, 'file text');
		await ask(() => desk.open());
		wire.isLost = (what) => what === 'put';
		type('file text LAST');
		begin('two');
		await pause(20);
		await ask(() => (way === 'open' ? desk.open() : desk.openDropped!({} as File)));
		assert.equal(now.source, 'file text LAST');
		wire.isLost = () => false;
		await again();
		assert.ok(state().notices.some(({ kind }) => kind === 'draft'));
	}
});

test('saving to a file helps, as the notice says', async () => {
	const { wire, file, desk, begin, type, now, state, close } = await setup();
	begin('one');
	wire.isLost = (what) => what === 'put';
	type('one LAST');
	await pause(300);
	assert.equal(state().label, 'Not saved');
	await desk.save(now.id, now.source, true);
	await pause(20);
	assert.equal(await readFile(file, 'utf8'), 'one LAST');
	assert.equal(state().label, 'Saved');
	assert.deepEqual(state().notices, []);
	assert.equal(await close(), true);
});

test('nobody is told that an example is not kept', async () => {
	const { wire, desk, state, close } = await setup();
	wire.isLost = (what) => what === 'put';
	desk.put('S', 'an example', true);
	await pause(300);
	assert.deepEqual(state().notices, []);
	assert.equal(await close(), true);
});

test('a save or an export that fails at once keeps the window open', async () => {
	for (const what of ['save', 'export'] as const) {
		const { wire, file, desk, ask, type, begin, now, close } = await setup();
		if (what === 'save') {
			await writeFile(file, 'old');
			await ask(() => desk.open());
			type('new');
			// A folder in place of the file
			await rm(file);
			await mkdir(file);
		} else {
			begin('one');
			wire.path = join(file, 'nowhere', 'x.lean');
		}
		await pause(20);
		const request =
			what === 'save' ? desk.save(now.id, now.source, false) : desk.export('x.lean', 'lean');
		const outcome = request.then(
			() => 'done',
			() => 'failed'
		);
		await pause(3);
		assert.equal(await close(), false, what);
		assert.equal(await outcome, 'failed');
	}
});

test('no text is lost, however often the wire fails', async () => {
	let seed = 7;
	const random = (n: number) => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) % n;
	for (let walk = 0; walk < 12; walk++) {
		const { wire, begin, type, now, ask, desk, close, drafts } = await setup();
		const wanted = new Map<string, string>();
		wire.isLost = () => random(3) === 0;
		wanted.set(begin('first'), 'first');
		for (let step = 1; step < 25; step++) {
			const choice = random(4);
			const text = `${walk}-${step}`;
			if (choice < 2) {
				type(text);
				wanted.set(now.id, text);
			} else if (choice === 2) wanted.set(begin(text), text);
			else {
				const id = [...wanted.keys()][random(wanted.size)];
				if (id === now.id) continue;
				// A question can be lost, too, and is asked once more.
				for (let i = 0; i < 20 && now.id !== id; i++)
					await ask(() => desk.openDraft(entry(id))).catch(() => {});
				assert.equal(now.source, wanted.get(id));
			}
			await pause(random(8));
		}
		wire.isLost = () => false;
		assert.equal(await close(), true);
		for (const [id, text] of wanted) assert.equal(drafts.textOf(id), text);
	}
});

test('who has read what went wrong can close, whatever the clock says', async () => {
	const { wire, file, desk, begin, close } = await setup();
	begin('one');
	await pause(20);
	wire.path = join(file, 'nowhere', 'x.lean');
	await assert.rejects(desk.export('x.lean', 'lean'));
	const now = mock.method(Date, 'now', () => 0);
	assert.equal(await close(), false);
	await pause(1100);
	assert.equal(await close(), true);
	now.mock.restore();
});

test('who has cancelled can close at once', async () => {
	const { wire, desk, begin, close } = await setup();
	begin('one');
	await pause(20);
	wire.path = undefined;
	await desk.save('one', 'one', true);
	assert.equal(await close(), true);
});

test('a text that another message has brought is not called lost', async () => {
	const { wire, begin, type, desk, state } = await setup();
	begin('one');
	wire.isLost = (what) => what === 'put';
	type('one LAST');
	await pause(300);
	assert.equal(state().label, 'Not saved');
	// The question is slower, and is lost, while the text arrives beside it.
	wire.isLost = (what) => what === 'list';
	wire.delay = (what) => (what === 'list' ? 1500 : 1);
	const list = desk.list();
	type('one LAST.');
	await list;
	assert.deepEqual(state().notices, []);
	assert.notEqual(state().label, 'Not saved');
});

test('what is deleted stays so, also if something else is said at the same time', async () => {
	const { wire, begin, type, desk, drafts } = await setup();
	const first = begin('one');
	wire.isLost = (what) => what === 'put';
	type('one LAST');
	const second = begin('two');
	await pause(20);
	wire.isLost = () => false;
	const removed = desk.remove(entry(first));
	type('two and more');
	await desk.list();
	await removed;
	await again();
	await drafts.settle();
	assert.equal(drafts.textOf(first), undefined);
	assert.equal(drafts.textOf(second), 'two and more');
	// If it could not be deleted, it is still there.
	wire.isLost = (what) => what !== 'list';
	const third = begin('three');
	begin('four');
	await assert.rejects(async () => desk.remove(entry(third)));
	wire.isLost = () => false;
	await again();
	await drafts.settle();
	assert.equal(drafts.textOf(third), 'three');
});

test('a file menu without an answer still has what was not sent', async () => {
	const { wire, begin, desk } = await setup();
	const first = begin('distill theorem one');
	wire.isLost = () => true;
	begin('two');
	await pause(20);
	const third = begin('three');
	begin('four');
	const ids = (await desk.list()).map(({ id }) => id);
	assert.ok(ids.includes(third) && ids.includes(first));
	wire.isLost = () => false;
	await again();
});

test('a file that is slow to open does not take the place of what was begun meanwhile', async () => {
	const { wire, file, desk, ask, begin, state, now, drafts } = await setup();
	await writeFile(file, 'in the file');
	wire.delay = (what) => (what === 'open' ? 50 : 1);
	const asked = ask(desk.open);
	const mine = begin('begun');
	await asked;
	await pause(50);
	assert.equal(now.id, mine);
	assert.equal(state().id, mine);
	assert.equal(state().label, 'Draft');
	// The file is in the list, and what the author has begun is kept.
	assert.deepEqual(
		(await desk.list()).map(({ fileName }) => fileName),
		['paper.lean']
	);
	await drafts.settle();
	assert.equal(drafts.textOf(mine), 'begun');
});
