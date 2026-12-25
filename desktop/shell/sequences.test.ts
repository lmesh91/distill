/**
 * Everything that can happen to the author's documents, in any order: typing, opening, saving, other programs, full disks
 * and crashes. After each step two things have to hold: no text is lost without a question, and what the bar says is so.
 * `SEEDS=number` tries more, and `SEED=number` only one, which a failure names.
 */
import assert from 'node:assert/strict';
import { basename, dirname } from 'node:path';
import { test } from 'node:test';
import type { DeskState } from '../../src/lib/platform/platform.ts';
import type { Disk } from './disk.ts';
import { createDocuments } from './documents.ts';
import { createDrafts } from './drafts.ts';

function randomFrom(seed: number) {
	let state = seed * 2654435761 + 1;
	return () => {
		state = (state + 0x6d2b79f5) | 0;
		let t = Math.imul(state ^ (state >>> 15), 1 | state);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

const error = (code: string) => Object.assign(new Error(code), { code });
const sample = 'an example';

class World {
	readonly random: () => number;
	/** What is on the computer's disks, and stays there when Distill ends. */
	readonly files = new Map<string, string>();
	readonly full = new Set<string>();
	/** Who wrote a file last. */
	readonly byOthers = new Set<string>();
	readonly log: string[] = [];
	count = 0;

	constructor(seed: number) {
		this.random = randomFrom(seed);
	}
	pick<T>(values: T[]): T {
		return values[Math.floor(this.random() * values.length)];
	}
	chance = (p: number) => this.random() < p;
	/** The text of a file, as the editor has it. */
	sourceOf = (path: string) => this.files.get(path)?.replaceAll('\r\n', '\n');

	/** A disk for one run of the app. After `end` nothing that it was asked for goes on. */
	disk(): { disk: Disk; end: () => void } {
		let isOver = false;
		const step = async () => {
			for (let i = Math.floor(this.random() * 4); i > 0; i--) await Promise.resolve();
			if (isOver) await new Promise(() => {});
		};
		const disk: Disk = {
			read: async (path) => {
				await step();
				const text = this.files.get(path);
				if (text === undefined) throw error('ENOENT');
				return Buffer.from(text);
			},
			write: async (path, text, _isInPlaceFine, copy = `${path}.copy`) => {
				await step();
				if (this.full.has(dirname(path))) throw error('ENOSPC');
				this.files.set(copy, text.slice(0, text.length / 2));
				await step();
				this.files.set(copy, text);
				await step();
				this.files.delete(copy);
				this.onwrite(path, text);
				this.files.set(path, text);
				this.byOthers.delete(path);
				await step();
			},
			remove: async (path) => {
				await step();
				this.files.delete(path);
			},
			makeFolder: step,
			list: async (folder) => {
				await step();
				return [...this.files.keys()].filter((p) => dirname(p) === folder).map((p) => basename(p));
			},
			real: async (path) => path
		};
		return { disk, end: () => (isOver = true) };
	}
	onwrite: (path: string, text: string) => void = () => {};
}

const paths = ['/files/a.lean', '/files/b.lean', '/files/c.lean'];

/** The page of the app, the person in front of it, and what they would miss. */
async function play(seed: number, steps: number) {
	const world = new World(seed);
	const { random, pick, chance, files, log } = world;
	const bound = pick.bind(world);

	/** The last text of each document, those since it was last safe, and the one that was. */
	const mine = new Map<string, { text: string; since: Set<string> }>();
	/** Those of them that were on the disk when all was done the last time. Of the others the author was told. */
	const safe = new Set<string>();
	/** What the page has shown, so somebody has seen it. */
	const seen = new Set<string>();
	/** Others have written to these since the app was started. */
	const changedNow = new Set<string>();
	let agreed = '';
	world.onwrite = (path) => {
		const old = files.get(path);
		if (!paths.includes(path) || old === undefined || !world.byOthers.has(path)) return;
		const isKnown = seen.has(old.replaceAll('\r\n', '\n')) || agreed === path;
		assert.ok(isKnown, `${path} was written over without a question`);
	};

	let state: (DeskState & { version: number }) | undefined;
	let page = { id: '', text: '', version: 0 };
	let app!: ReturnType<typeof launch>;
	function launch() {
		const { disk, end } = world.disk();
		const drafts = createDrafts('/app/drafts', () => documents.draftsChanged(), disk);
		const documents = createDocuments(
			'/app/documents.json',
			{
				whichFile: async () => bound(paths),
				whereToSave: async () => {
					if (chance(0.2)) return undefined;
					// The system asks before a file is replaced, and the person says yes.
					const path = bound(paths);
					agreed = path;
					return path;
				},
				async mayReplace(name, isKnown) {
					const path = `/files/${name}`;
					if (isKnown) assert.ok(changedNow.has(path), `${name}: others are blamed for nothing`);
					if (chance(0.5)) return false;
					agreed = path;
					return true;
				},
				mayRisk: async () => true
			},
			{ drafts, disk, onstate: (next) => (state = next as typeof state) }
		);
		return { documents, drafts, end };
	}

	function show(id: string, text: string) {
		const isSample = text === sample;
		page = { id, text, version: page.version + 1 };
		seen.add(text);
		if (isSample || text.trim() === '') {
			// Nobody misses an example, and what the author deletes.
			mine.delete(id);
			safe.delete(id);
		} else {
			const known = mine.get(id) ?? { text, since: new Set() };
			known.text = text;
			known.since.add(text);
			mine.set(id, known);
		}
		app.documents.put(id, page.version, text, isSample);
	}
	function follow(opening: unknown) {
		const isOpening = !!opening && typeof opening === 'object' && 'source' in opening;
		if (!isOpening) return;
		const { id, source } = opening as { id: string; source: string };
		// Documents with the same text in the same file become one.
		const others = new Set(app.documents.list().map((entry) => entry.id));
		for (const [other, { text }] of mine)
			if (other !== id && text === source && !others.has(other)) mine.delete(other);
		show(id, source);
	}
	const newDocument = () => show(`new-${++world.count}`, sample);

	/** Whether a text is on the disk where the author finds it. */
	const kept = () => {
		const all = new Set<string>();
		for (const [path, text] of files)
			if (paths.includes(path)) all.add(text.replaceAll('\r\n', '\n'));
			else if (path.startsWith('/app/drafts/') && path.endsWith('.json'))
				all.add(JSON.parse(text).text);
		return all;
	};

	/** Everything that was begun is done. Now what is said has to be so, and nothing may be missing. */
	async function check() {
		await app.documents.look();
		await app.drafts.settle();
		await app.documents.look();
		assert.ok(
			state && state.id === page.id && state.version === page.version,
			'the state is behind'
		);
		const { label, fileName, notices } = state;
		const { text } = page;
		const now = fileName === undefined ? undefined : world.sourceOf(`/files/${fileName}`);
		const all = kept();
		const isDraft = app.drafts.textOf(page.id) === text;
		const told = JSON.stringify({ label, fileName, notices, text, now });
		if (fileName === undefined) {
			if (text === sample) assert.equal(label, undefined, told);
			else if (text.trim() !== '') assert.equal(label, isDraft ? 'Draft' : 'Not saved', told);
		} else if (now === undefined) assert.equal(label, 'Not saved', told);
		else if (now === text) assert.equal(label, 'Saved', told);
		else assert.ok(label === 'Edited' || label === 'File changed', told);
		if (label === 'Edited')
			assert.ok(!world.byOthers.has(`/files/${fileName}`) || seen.has(now!), told);
		for (const notice of notices)
			if (notice.kind === 'changed' && notice.isKnown)
				assert.ok(changedNow.has(`/files/${fileName}`), `others are blamed: ${told}`);

		const lost = new Set((await app.documents.lost()).map(({ id }) => id));
		for (const [id, document] of mine) {
			if (all.has(document.text)) {
				document.since = new Set([document.text]);
				safe.add(id);
			} else {
				safe.delete(id);
				assert.ok(lost.has(id), `${id} “${document.text}” is lost without a word: ${told}`);
				assert.ok(
					state.notices.some(({ kind }) => kind === 'problem'),
					told
				);
			}
		}
		if (lost.size === 0)
			assert.ok(!notices.some(({ kind }) => kind === 'problem'), `nothing is wrong: ${told}`);
	}

	/** What is there after the app has ended, by itself or not. */
	async function restart(isChecked: boolean) {
		const before = { ...page };
		const beforeFile = state?.fileName;
		const wasSafe = isChecked && kept().has(before.text);
		app.end();
		changedNow.clear();
		const all = kept();
		for (const [id, document] of mine) {
			const isThere = [...document.since].some((text) => all.has(text));
			// Only the person can have said that it is fine.
			assert.ok(isThere || document.since.size === 0 || !safe.has(id), `${id} is gone`);
		}
		state = undefined;
		app = launch();
		const damaged = await app.documents.load();
		assert.deepEqual(damaged, []);
		const opening = app.documents.opening();
		if (wasSafe && before.text !== sample && before.text.trim() !== '' && !wasStuck) {
			assert.equal(opening && 'source' in opening, true, `“${before.text}” does not open`);
			const now = beforeFile && world.sourceOf(`/files/${beforeFile}`);
			assert.ok([before.text, now].includes(opening!.source), `${opening!.source} opens`);
		}
		// Each document has one text now, and it can be found.
		const found = new Set(app.documents.list().map(({ id }) => id));
		if (opening) found.add(opening.id);
		const texts = kept();
		const drafts = new Map(app.drafts.all().map((draft) => [draft.id, draft.text]));
		for (const [id, document] of [...mine]) {
			const last = [...document.since].reverse().find((text) => texts.has(text));
			// One that is only in its file is that file from now on, and no document of Distill.
			if (last === undefined || !found.has(id)) mine.delete(id);
			else {
				// Files can have newer texts of it, if there was no room for the draft.
				const text = drafts.get(id) ?? last;
				mine.set(id, { text, since: new Set([text]) });
			}
			if (last !== undefined && !found.has(id))
				assert.ok(
					paths.some((path) => world.sourceOf(path) === last) ||
						[...drafts].some(([other, text]) => text === last && found.has(other)),
					`${id} is on the disk, and nobody finds it`
				);
		}
		if (opening) follow(opening);
		else newDocument();
	}
	let wasStuck = false;

	/** Another program has done something to a file. If a text was only there, Distill cannot help. */
	function changeFile(path: string, text: string | undefined) {
		for (const [id, document] of mine) if (app.drafts.textOf(id) !== document.text) safe.delete(id);
		if (text === undefined) files.delete(path);
		else files.set(path, text);
		world.byOthers.add(path);
		changedNow.add(path);
	}

	const actions: [string, number, () => unknown][] = [
		['type', 10, () => show(page.id, `text ${++world.count}`)],
		[
			'type what is in a file',
			1,
			() => {
				const text = world.sourceOf(bound(paths));
				if (text) show(page.id, text);
			}
		],
		['delete all', 0.5, () => show(page.id, '')],
		['new', 1, newDocument],
		['open', 3, () => app.documents.open().then(follow)],
		['open the file as it is', 1, () => app.documents.openFileOf(page.id).then(follow)],
		[
			'open a draft',
			2,
			() => {
				const entry = bound(app.documents.list());
				return entry && app.documents.openDraft(entry.id).then(follow);
			}
		],
		[
			'delete a draft',
			0.5,
			() => {
				const entry = bound(app.documents.list());
				if (!entry) return;
				mine.delete(entry.id);
				app.documents.remove(entry.id);
			}
		],
		['save', 4, () => app.documents.save(page.id, page.text, false)],
		['save as', 1, () => app.documents.save(page.id, page.text, true)],
		[
			'another program writes',
			2,
			() => {
				const path = bound(paths);
				changeFile(path, `by others ${++world.count}${chance(0.3) ? '\r\n' : '\n'}`);
				if (chance(0.7)) return app.documents.look();
			}
		],
		[
			'another program deletes',
			0.5,
			() => {
				const path = bound(paths);
				changeFile(path, undefined);
			}
		],
		[
			'the disk of the app is full',
			0.7,
			() => world.full.add('/app/drafts') && world.full.add('/app')
		],
		['the disk of the files is full', 0.4, () => world.full.add('/files')],
		['there is room', 1.5, () => world.full.clear()]
	];
	const weight = actions.reduce((sum, [, w]) => sum + w, 0);

	app = launch();
	try {
		await app.documents.load();
		newDocument();
		for (let i = 0; i < steps; i++) {
			let at = random() * weight;
			const [name, , run] = actions.find(([, w]) => (at -= w) < 0) ?? actions[0];
			log.push(name);
			agreed = '';
			const doing = run();
			const isChecked = !chance(0.3);
			if (!isChecked && name.startsWith('save')) {
				// The person goes on while that takes its time.
				show(page.id, `text ${++world.count}`);
				log.push('type meanwhile');
			}
			if (isChecked || !name.startsWith('save')) await doing;
			if (isChecked) {
				await check();
			}
			wasStuck ||= world.full.has('/app');
			if (chance(0.08)) {
				log.push(isChecked ? 'restart' : 'crash');
				await restart(isChecked);
				await check();
				wasStuck = world.full.has('/app');
			}
		}
	} catch (failure) {
		throw new Error(`SEED=${seed}: ${(failure as Error).message}\n${log.slice(-12).join(' → ')}`, {
			cause: failure
		});
	} finally {
		app.end();
	}
}

test('whatever happens, no text is lost without a question, and what the bar says is so', async (t) => {
	// That a disk is full is no news here.
	const { error: say } = console;
	console.error = () => {};
	t.after(() => (console.error = say));
	const only = process.env.SEED;
	if (only !== undefined) return play(Number(only), 60);
	const seeds = Number(process.env.SEEDS ?? 400);
	for (let seed = 1; seed <= seeds; seed++) await play(seed, 60);
});
