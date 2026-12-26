import assert from 'node:assert/strict';
import { createHash, randomUUID } from 'node:crypto';
import { mkdtemp, open, readdir, readFile, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { afterEach, test } from 'node:test';
import type { DeskState } from '../../src/lib/platform/platform.ts';
import { realDisk, type Disk } from './disk.ts';
import { createDocuments } from './documents.ts';
import { createDrafts } from './drafts.ts';

// What cannot be read is never written over, and one file that does not answer holds up nothing else.

const quiet = console.error;
console.error = () => {};
afterEach(() => assert.notEqual(console.error, quiet));

const error = (code: string) => Object.assign(new Error(code), { code });
const work = 'old text\nTWO HOURS OF WORK\n';

async function start(folder: string, path: string, disk: Disk = realDisk) {
	const states: DeskState[] = [];
	const drafts = createDrafts(join(folder, 'drafts'), () => documents.draftsChanged(), disk);
	const documents = createDocuments(
		join(folder, 'documents.json'),
		{
			whichFile: async () => path,
			whereToSave: async () => path,
			mayReplace: async () => true,
			mayRisk: async () => true
		},
		{ drafts, disk, onstate: (state) => states.push(state), patience: 100 }
	);
	const unread = await documents.load();
	return {
		documents,
		drafts,
		unread,
		kinds: () => states.at(-1)?.notices.map(({ kind }) => kind) ?? [],
		state: () => states.at(-1),
		write(id: string, source: string, version = 1) {
			documents.hear({ shown: id, waiting: [{ id, version, source, isSample: false }] });
		},
		async end() {
			await documents.settle();
			await drafts.settle();
			await documents.settle();
		}
	};
}

/** Somebody has opened a file and changed it, and the app has ended. */
async function edited() {
	const folder = await mkdtemp(join(tmpdir(), 'distill-'));
	const file = join(folder, 'a.lean');
	await writeFile(file, 'old text\n');
	const app = await start(folder, file);
	const opening = await app.documents.open();
	assert.ok(opening && 'id' in opening);
	app.write(opening.id, work);
	await app.end();
	const [name] = await readdir(join(folder, 'drafts'));
	return { folder, file, id: opening.id, draft: join(folder, 'drafts', name) };
}

for (const [what, change] of [
	['is damaged', (text: string) => text.slice(0, -3)],
	['is from a newer Distill', (text: string) => text.replace('"format":1', '"format":2')]
] as const)
	test(`a draft that ${what} stays as it is, whatever is done with its document`, async () => {
		const { folder, file, draft, id } = await edited();
		const unread = change(await readFile(draft, 'utf8'));
		await writeFile(draft, unread);
		const app = await start(folder, file);
		assert.deepEqual(app.unread, [draft]);
		const opening = app.documents.opening();
		if (opening) app.write(opening.id, 'something else\n');
		app.write(id, 'and more\n', 2);
		await app.end();
		assert.ok(app.kinds().includes('damaged'));
		assert.equal(await readFile(draft, 'utf8'), unread);
		// What came after it is a draft, too.
		const next = await start(folder, file);
		assert.equal(next.drafts.textOf(id), 'and more\n');
	});

test('a draft that can be read again later is there beside the newer one', async () => {
	const { folder, file, draft, id } = await edited();
	const blocked = await start(folder, file, {
		...realDisk,
		read: async (path) => {
			if (path === draft) throw error('EIO');
			return realDisk.read(path);
		}
	});
	assert.equal(blocked.unread.length, 1);
	blocked.write(id, 'what came after it\n');
	await blocked.end();
	for (let i = 0; i < 2; i++) {
		const app = await start(folder, file);
		assert.deepEqual(app.unread, []);
		assert.deepEqual(
			app.drafts
				.all()
				.map(({ text }) => text)
				.sort(),
			[work, 'what came after it\n'].sort()
		);
		await app.end();
	}
});

test('something that is in the way for a moment is no damage', async () => {
	const { folder, file, id } = await edited();
	const failures = new Map<string, number>();
	const app = await start(folder, file, {
		...realDisk,
		read: async (path) => {
			const times = failures.get(path) ?? 0;
			failures.set(path, times + 1);
			if (times < 2 && path !== file) throw error('EBUSY');
			return realDisk.read(path);
		}
	});
	assert.deepEqual(app.unread, []);
	assert.equal(app.documents.opening()?.source, work);
	assert.equal(app.documents.stateOf(id)?.fileName, 'a.lean');
	await app.end();
});

for (const [what, change] of [
	['is damaged', () => '{"documents": [['],
	['is from a newer Distill', (text: string) => text.replace('"format":1', '"format":2')]
] as const)
	test(`a record that ${what} is kept, and the person hears of it`, async () => {
		const { folder, file } = await edited();
		const memory = join(folder, 'documents.json');
		const before = change(await readFile(memory, 'utf8'));
		await writeFile(memory, before);
		const app = await start(folder, file);
		assert.equal(app.documents.opening()?.source, work);
		app.documents.begin('another');
		app.write('another', 'text\n');
		await app.end();
		assert.ok(app.kinds().includes('forgotten'));
		const [kept] = (await readdir(folder)).filter((name) => name.endsWith('.unread'));
		assert.equal(await readFile(join(folder, kept), 'utf8'), before);
		assert.equal(JSON.parse(await readFile(memory, 'utf8')).format, 1);
	});

test('a file that does not answer holds up nothing else', async () => {
	const { folder, file, id } = await edited();
	const other = join(folder, 'other.lean');
	await writeFile(other, 'other\n');
	let hangs = false;
	const answer = Promise.withResolvers<void>();
	const app = await start(folder, file, {
		...realDisk,
		read: async (path) => {
			if (path === file && hangs) await answer.promise;
			return realDisk.read(path);
		}
	});
	hangs = true;
	void app.documents.look();
	void app.documents.look();
	const begun = performance.now();
	const opening = await app.documents.openAt(other);
	assert.ok(opening && 'source' in opening && opening.source === 'other\n');
	assert.ok(performance.now() - begun < 1000);
	assert.equal((await app.documents.openDraft(id))?.source, work);
	assert.equal(app.state()?.label, 'File not reachable');
	assert.ok(app.kinds().includes('unreachable'));
	const saved = await app.documents.save(id, undefined, false);
	assert.ok(saved && 'problem' in saved && /does not answer/.test(saved.problem));
	// When it answers again, everything is as before.
	hangs = false;
	answer.resolve();
	await new Promise((resolve) => setTimeout(resolve, 20));
	await app.documents.look();
	assert.equal(app.state()?.label, 'Edited');
	assert.deepEqual(await app.documents.save(id, undefined, false), { name: 'a.lean' });
	assert.equal(await readFile(file, 'utf8'), work);
	await app.end();
});

test('a drive without permissions or without fsync can be written', async () => {
	const { folder, file, id } = await edited();
	const handle = await open(file);
	const prototype = Object.getPrototypeOf(handle);
	await handle.close();
	for (const [method, code] of [
		['chmod', 'ENOTSUP'],
		['chmod', 'EPERM'],
		['sync', 'EINVAL']
	]) {
		const real = prototype[method];
		prototype[method] = async () => {
			throw error(code);
		};
		try {
			const app = await start(folder, file);
			const text = `${method} ${code}\n`;
			app.write(id, text);
			assert.deepEqual(await app.documents.save(id, undefined, false), { name: 'a.lean' });
			assert.equal(await readFile(file, 'utf8'), text);
			await app.end();
		} finally {
			prototype[method] = real;
		}
	}
});

test('a document that is in use keeps its file, however many there are', async () => {
	const { folder, file, id } = await edited();
	const app = await start(folder, file);
	for (let i = 0; i < 1005; i++) {
		app.documents.begin(`d${i}`);
		app.write(`d${i}`, `text ${i}`, i + 2);
	}
	app.documents.paste('d9', undefined, '', '#eval IO.println 1');
	assert.equal(app.documents.stateOf(id)?.fileName, 'a.lean');
	await app.end();
});

test('if nobody can look into the folder of the drafts, nothing in there is written over', async () => {
	const { folder, file } = await edited();
	const isDrafts = (path: string) => path === join(folder, 'drafts');
	const locked: Disk = {
		...realDisk,
		list: async (path) => {
			if (isDrafts(path)) throw error('EACCES');
			return realDisk.list(path);
		}
	};
	const app = await start(folder, file, locked);
	assert.equal(app.unread.length, 1);
	const opening = app.documents.opening();
	assert.ok(opening);
	app.write(opening.id, 'something new\n');
	await app.end();
	const later = await start(folder, file);
	const texts = later.drafts.all().map(({ text }) => text);
	assert.ok(texts.includes(work), 'The old draft is gone');
	assert.ok(texts.includes('something new\n'), 'The new draft is not found');
	assert.deepEqual(later.unread, []);
	await later.end();
});

test('the only whole copy of a text stays while nobody can read it', async () => {
	const { folder, file } = await edited();
	const copy = join(folder, `.distill-${randomUUID()}.new`);
	const whole = 'the whole new text\n';
	await writeFile(copy, whole);
	await writeFile(file, 'the whole');
	const memory = join(folder, 'documents.json');
	const record = JSON.parse(await readFile(memory, 'utf8'));
	const content = createHash('sha256').update(whole).digest('hex');
	record.documents[0][1].next = { path: file, content, copy };
	await writeFile(memory, JSON.stringify(record));

	for (const broken of [copy, file]) {
		const app = await start(folder, file, {
			...realDisk,
			read: async (path) => {
				if (path === broken) throw error('EIO');
				return realDisk.read(path);
			}
		});
		await app.end();
		assert.equal(await readFile(copy, 'utf8'), whole);
		const now = JSON.parse(await readFile(memory, 'utf8'));
		assert.equal(now.documents[0][1].next?.copy, copy);
	}
});
