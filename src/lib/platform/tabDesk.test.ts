/**
 * Two tabs with one storage: typing, undo, files, drafts that the other tab changes or deletes, reloads, crashes and a
 * full storage, in any order. Every text is made of words that are typed once, so it can be said where each has gone.
 * `SEEDS=number` tries more, and `SEED=number` only one, which a failure names.
 */
import assert from 'node:assert/strict';
import { test, type TestContext } from 'node:test';
import type { Draft } from '../editor/drafts.ts';
import type { DeskState, Opening } from './platform.ts';
import { createShowing } from './showing.ts';
import { createTabDesk, type Tab } from './tabDesk.ts';

const sample = 'an example';

class Memory {
	items = new Map<string, string>();
	get length() {
		return this.items.size;
	}
	key = (index: number) => [...this.items.keys()][index] ?? null;
	getItem = (key: string) => this.items.get(key) ?? null;
	setItem(key: string, value: string) {
		this.items.set(key, value);
	}
	removeItem(key: string) {
		this.items.delete(key);
	}
}

/** What the tabs share. A tab hears a little later what another one has written. */
class Shared {
	readonly places: Place[] = [];
	room = Infinity;
	/** Every version that there ever was, by its revision. */
	readonly versions = new Map<string, Draft>();
}

class Place extends Memory {
	readonly coming: [key: string, value: string | null][] = [];
	readonly target = new EventTarget();
	isOver = false;
	/** Hears of every draft that is written here. */
	onwrite: (draft: Draft) => void = () => {};

	readonly shared: Shared;
	constructor(shared: Shared) {
		super();
		this.shared = shared;
		// The storage as it is, with what the other tab has not heard of yet.
		const other = shared.places.find((place) => !place.isOver);
		for (const [key, value] of [...(other?.items ?? []), ...(other?.coming ?? [])])
			if (value === null) this.items.delete(key);
			else this.items.set(key, value);
		shared.places.push(this);
	}
	private tell(key: string, value: string | null) {
		for (const place of this.shared.places)
			if (place !== this && !place.isOver) place.coming.push([key, value]);
	}
	override setItem(key: string, value: string) {
		if (this.isOver) return;
		const used = [...this.items].reduce((n, [k, v]) => (k === key ? n : n + v.length), 0);
		if (used + value.length > this.shared.room)
			throw new DOMException('no room', 'QuotaExceededError');
		this.items.set(key, value);
		const draft = JSON.parse(value) as Draft;
		this.shared.versions.set(draft.revision, draft);
		this.onwrite(draft);
		this.tell(key, value);
	}
	override removeItem(key: string) {
		if (this.isOver) return;
		this.items.delete(key);
		this.tell(key, null);
	}
	hear() {
		for (const [key, newValue] of this.coming.splice(0)) {
			if (newValue === null) this.items.delete(key);
			else this.items.set(key, newValue);
			this.target.dispatchEvent(Object.assign(new Event('storage'), { key, newValue }));
		}
	}
}

function openTab(shared: Shared, session = new Memory()) {
	const place = new Place(shared);
	const document = new EventTarget();
	const files: { next?: string; saved?: string } = {};
	const window = Object.assign(place.target, { localStorage: place, sessionStorage: session });
	const desk = createTabDesk(
		() => 'guest',
		{
			choose: async () => {
				const text = files.next;
				return text === undefined ? undefined : { read: async () => ({ name: 'file.lean', text }) };
			},
			download: (_name, text) => (files.saved = text)
		},
		() => ({ window, document }) as unknown as Tab
	);
	let page = { id: '', source: '', isSample: false };
	const past: (typeof page)[] = [];
	const change = (id: string, source: string) => {
		page = { id, source, isSample: source === sample };
		past.push(page);
	};
	const showing = createShowing(desk, {
		now: () => page,
		show: ({ id, source }: Opening) => change(id, source)
	});
	let state!: DeskState;
	const last = desk.start();
	change(desk.begin(sample).id, sample);
	if (last) showing.show(last);
	else showing.say();
	desk.subscribe((next) => (state = next));
	return {
		place,
		session,
		document,
		files,
		desk,
		showing,
		past,
		page: () => page,
		state: () => state,
		/** The author changes the text, or undo does. */
		edit(id: string, source: string) {
			change(id, source);
			showing.say();
		},
		/** Text since the desk was last at rest. Without any there is nothing to write. */
		isDirty: false
	};
}
/** What a tab has when it is opened as a copy of another one. */
function copyOf(session: Memory) {
	const copy = new Memory();
	copy.items = new Map(session.items);
	return copy;
}
type OpenTab = ReturnType<typeof openTab>;

function randomFrom(seed: number) {
	let state = seed * 2654435761 + 1;
	return () => {
		state = (state + 0x6d2b79f5) | 0;
		let t = Math.imul(state ^ (state >>> 15), 1 | state);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
const wordsOf = (source: string): string[] => source.match(/\bw\d+\b/g) ?? [];

async function play(t: TestContext, seed: number, steps: number) {
	const random = randomFrom(seed);
	const pick = <T>(values: T[]): T => values[Math.floor(random() * values.length)];
	const chance = (p: number) => random() < p;
	const log: string[] = [];
	const shared = new Shared();
	let count = 0;

	/** Words that somebody has typed or saved and not taken back, and when. */
	const wanted = new Map<string, number>();
	const everWanted = new Set<string>();
	const giveUp = (words: string[]) =>
		words.forEach((word) => {
			everWanted.add(word);
			wanted.delete(word);
		});
	const want = (words: string[]) =>
		words.forEach((word) => {
			everWanted.add(word);
			if (!wanted.has(word)) wanted.set(word, Date.now());
		});

	/** What was written although nobody had changed anything. */
	const needless: string[] = [];
	const watch = (tab: OpenTab) => {
		// If both tabs have gone on, one of the versions gets a draft of its own, whoever sees it first.
		tab.place.onwrite = ({ source, versionOf }) => {
			if (!tab.isDirty && versionOf === undefined) needless.push(source);
		};
		return tab;
	};
	const tabs = [watch(openTab(shared)), watch(openTab(shared))];
	const stored = () =>
		tabs.flatMap(({ place }) =>
			[...place.items.values()].map((v) => (JSON.parse(v) as Draft).source)
		);

	/** A second goes by, and every tab hears of the others. */
	function check() {
		for (let i = 0; i < 2; i++) {
			t.mock.timers.tick(1000);
			tabs.forEach(({ place }) => place.hear());
		}
		assert.deepEqual(needless, [], 'this is written, and nobody has changed anything');
		// What did not fit is tried again every few seconds.
		if (shared.room === Infinity) t.mock.timers.tick(5000);
		tabs.forEach(({ place }) => place.hear());
		const all = new Set(stored().flatMap(wordsOf));
		const isTold = tabs.some((tab) => tab.state().notices.some(({ kind }) => kind === 'problem'));
		const told = JSON.stringify(tabs.map((tab) => ({ page: tab.page(), state: tab.state() })));
		const missing = [...wanted.keys()].filter((word) => !all.has(word));
		assert.ok(missing.length === 0 || isTold, `${missing} is lost without a word: ${told}`);
		if (missing.length === 0 && shared.room === Infinity)
			assert.ok(!isTold, `nothing is wrong: ${told}`);
		for (const tab of tabs) {
			assert.equal(tab.state().id, tab.page().id);
			if (!isTold) tab.isDirty = false;
		}
	}

	async function reload(index: number, isCrash: boolean) {
		const tab = tabs[index];
		if (!isCrash) tab.place.target.dispatchEvent(new Event('pagehide'));
		const before = tab.page().source;
		tab.place.isOver = true;
		// What was typed in the last second can be gone after a crash, and so can what the author was told of.
		const all = new Set(stored().flatMap(wordsOf));
		const wasTold = tab.state().notices.some(({ kind }) => kind === 'problem');
		for (const [word, time] of [...wanted]) {
			const isRecent = isCrash && Date.now() - time <= 1000;
			if (!all.has(word) && (isRecent || wasTold || shared.room < Infinity)) wanted.delete(word);
		}
		// The other tabs have written, and this one hears nothing of it any more.
		tabs[index] = watch(openTab(shared, tab.session));
		tabs[index].isDirty = false;
		const isThere = tabs[index].place.items.size > 0 && stored().includes(before);
		const isOwn = !isCrash && isThere && wordsOf(before).some((word) => wanted.has(word));
		if (isOwn && shared.room === Infinity)
			assert.ok(wordsOf(tabs[index].page().source).length > 0, `“${before}” does not open again`);
	}

	const actions: [string, number, (tab: OpenTab, index: number) => unknown][] = [
		[
			'type',
			9,
			(tab) => {
				const { id, source } = tab.page();
				const next = `${source === sample ? '' : source} w${++count}`;
				tab.isDirty = true;
				tab.edit(id, next);
				want([`w${count}`]);
			}
		],
		[
			'undo or redo',
			2,
			(tab) => {
				const { id, source } = pick(tab.past);
				const latest = tab.past.findLast((page) => page.id === id)!;
				// What is as it was in the file needs no draft any more.
				if (/^from a file w\d+$/.test(source)) giveUp(wordsOf(source));
				giveUp(wordsOf(latest.source).filter((word) => !wordsOf(source).includes(word)));
				tab.isDirty = true;
				tab.edit(id, source);
			}
		],
		['another example', 1, (tab) => tab.showing.show(tab.desk.begin(sample))],
		[
			'open a file',
			1,
			async (tab) => {
				tab.files.next = `from a file w${++count}`;
				await tab.showing.ask(() => tab.desk.open());
			}
		],
		[
			'save to a file',
			1,
			async (tab) => {
				tab.isDirty = true;
				tab.showing.say(true);
				const { id, source } = tab.page();
				await tab.desk.save(id, source, false);
				assert.equal(tab.files.saved, source);
				// Words of a draft that was deleted are in the file now, and that is enough.
				want(wordsOf(source).filter((word) => !everWanted.has(word)));
			}
		],
		[
			'show the other version',
			4,
			async (tab) => {
				const notice = tab.state().notices.find(({ kind }) => kind === 'tab');
				if (notice?.kind !== 'tab') return;
				const { source } = shared.versions.get(notice.entry.revision!)!;
				const isThere = [...tab.place.items.values()].some(
					(value) => (JSON.parse(value) as Draft).id === notice.entry.id
				);
				// Whoever asks for a draft that was deleted has it again.
				if (!isThere) tab.isDirty = true;
				await tab.showing.ask(() => tab.desk.openDraft(notice.entry));
				const shown = tab.page().source;
				const isNewer = [...tab.place.items.values()].some(
					(value) => (JSON.parse(value) as Draft).source === shown
				);
				assert.ok(shown === source || isNewer, `“${source}” is asked for, and “${shown}” shown`);
				if (!isThere) want(wordsOf(shown));
			}
		],
		[
			'open a draft',
			2,
			async (tab) => {
				const entry = pick(await tab.desk.list());
				if (!entry) return;
				await tab.showing.ask(() => tab.desk.openDraft(entry));
				assert.notEqual(tab.page().source, sample, 'a draft of the list does not open');
			}
		],
		[
			'delete a draft',
			1,
			async (tab) => {
				const entry = pick(await tab.desk.list());
				if (!entry) return;
				const before = stored().flatMap(wordsOf);
				const isUnkept = entry.revision?.startsWith('unkept');
				if (isUnkept) giveUp(wordsOf(tab.past.findLast(({ id }) => id === entry.id)!.source));
				await tab.desk.remove(entry);
				for (const version of shared.versions.values())
					if (version.id === entry.id) giveUp(wordsOf(version.source));
				const after = new Set(stored().flatMap(wordsOf));
				giveUp(before.filter((word) => !after.has(word)));
				const isStill = tab
					.state()
					.notices.some(
						(notice) => notice.kind === 'tab' && notice.entry.revision === entry.revision
					);
				assert.ok(!isStill, 'a version that was deleted is still pointed out');
			}
		],
		[
			'hide the tab',
			1,
			(tab) => {
				const isRoom = shared.room === Infinity;
				tab.document.dispatchEvent(new Event('visibilitychange'));
				const kept = new Set([...tab.place.items.values()].flatMap(wordsOf));
				const { source } = tab.page();
				// A phone can end it now without another word.
				for (const word of wordsOf(source))
					if (isRoom && tab.isDirty && Date.now() === wanted.get(word))
						assert.ok(kept.has(word), `${word} is not written when the tab is hidden`);
			}
		],
		['load again', 1, (_tab, index) => reload(index, false)],
		['crash', 0.7, (_tab, index) => reload(index, true)],
		['the storage is full', 0.5, (tab) => (shared.room = tab.place.length === 0 ? 100 : 0)],
		['there is room', 1.5, () => (shared.room = Infinity)],
		['a moment goes by', 3, () => t.mock.timers.tick(pick([100, 400, 700]))],
		['a tab hears of the other', 3, (tab) => tab.place.hear()]
	];
	const weight = actions.reduce((sum, [, w]) => sum + w, 0);
	try {
		for (let i = 0; i < steps; i++) {
			let at = random() * weight;
			const [name, , run] = actions.find(([, w]) => (at -= w) < 0) ?? actions[0];
			const index = chance(0.5) ? 0 : 1;
			log.push(`${index + 1}: ${name}`);
			await run(tabs[index], index);
			assert.deepEqual(needless, [], 'this is written, and nobody has changed anything');
			if (chance(0.4)) {
				log.push('a second');
				check();
			}
		}
	} catch (failure) {
		const message = `SEED=${seed}: ${(failure as Error).message}\n${log.slice(-14).join(' → ')}`;
		throw new Error(message, { cause: failure });
	}
}

test('whatever two tabs do, no text is lost without a word, and nothing is written that nobody wrote', async (t) => {
	const only = process.env.SEED;
	const seeds = Number(process.env.SEEDS ?? 400);
	const chosen =
		only === undefined ? Array.from({ length: seeds }, (_, i) => i + 1) : [Number(only)];
	for (const seed of chosen) {
		// A clock of its own, so that nothing goes on from the one before.
		t.mock.timers.enable({ apis: ['setTimeout', 'Date'] });
		await play(t, seed, 40);
		t.mock.timers.reset();
	}
});

test('if both tabs write at the same moment, they agree at once which version goes apart', (t) => {
	t.mock.timers.enable({ apis: ['setTimeout', 'Date'] });
	const shared = new Shared();
	const first = openTab(shared);
	first.edit(first.page().id, 'w1');
	first.showing.say(true);
	const second = openTab(shared, copyOf(first.session));
	first.edit(first.page().id, 'w1 w2');
	second.edit(second.page().id, 'w1 w3');
	first.showing.say(true);
	second.showing.say(true);
	// Nobody does anything any more. They only hear of each other.
	for (let i = 0; i < 3; i++) [first, second].forEach(({ place }) => place.hear());
	const drafts = [...first.place.items.values()].map((value) => JSON.parse(value) as Draft);
	assert.deepEqual(drafts.map(({ source }) => source).sort(), ['w1 w2', 'w1 w3']);
	assert.equal(new Set(drafts.map(({ id }) => id)).size, 2, 'each has a draft of its own');
	const separate = [first, second].filter((tab) =>
		tab.state().notices.some((notice) => notice.kind === 'tab' && notice.isSeparate)
	);
	assert.equal(separate.length, 1);
});

test('the server can make one while it renders the page', () => {
	assert.equal(typeof window, 'undefined');
	const files = { choose: async () => undefined, download: () => {} };
	assert.equal(createTabDesk(() => 'guest', files).hasFiles, false);
});

test('what somebody began stays theirs when somebody else signs in', () => {
	const storage = new Memory();
	const window = Object.assign(new EventTarget(), {
		localStorage: storage,
		sessionStorage: new Memory()
	});
	const document = new EventTarget();
	let owner = 'ada';
	const files = { choose: async () => undefined, download: () => {} };
	const desk = createTabDesk(
		() => owner,
		files,
		() => ({ window, document }) as unknown as Tab
	);
	const { id } = desk.begin('');
	desk.put(id, 'of Ada', false);
	owner = 'ben';
	desk.put(id, 'of Ada, and more', false);
	desk.keep();
	const drafts = [...storage.items.keys()];
	assert.equal(drafts.length, 1);
	assert.match(drafts[0], /:ada:/);
	assert.deepEqual(desk.list(), []);
	const own = desk.begin('');
	desk.put(own.id, 'of Ben', false);
	desk.keep();
	assert.equal([...storage.items.keys()].filter((key) => key.includes(':ben:')).length, 1);
	owner = 'ada';
	assert.equal(JSON.stringify([...storage.items]).match(/of Ada, and more/g)?.length, 2);
});
