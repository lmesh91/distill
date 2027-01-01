import assert from 'node:assert/strict';
import { mkdtemp, readdir, readFile, rename, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { realDisk, type Disk } from './disk.ts';
import { createDrafts } from './drafts.ts';
import { copyFor } from './write.ts';

const folder = await mkdtemp(join(tmpdir(), 'distill-drafts-'));
after(() => rm(folder, { recursive: true, force: true, maxRetries: 5 }));

async function setup(name: string, disk: Disk = realDisk) {
	const problems: unknown[] = [];
	const drafts = createDrafts(
		join(folder, name),
		() => {
			if (problems.at(-1) !== drafts.problem()) problems.push(drafts.problem());
		},
		disk
	);
	const damaged = await drafts.load();
	return { drafts, problems, damaged };
}
const draft = (id: string, text: string) => ({ id, text, savedAt: 1 });
const textsOf = (drafts: Awaited<ReturnType<typeof setup>>['drafts']) =>
	Object.fromEntries(drafts.all().map(({ id, text }) => [id, text]));

test('what is kept is there the next time, and what is deleted is not', async () => {
	const { drafts, problems } = await setup('kept');
	assert.deepEqual(drafts.all(), []);
	const form = { crlf: true };
	drafts.set({ ...draft('a', 'text ⇒ of a'), form });
	drafts.set(draft('../b', 'text of b'));
	drafts.set(draft('c', 'text of c'));
	await drafts.settle();
	drafts.set(draft('a', 'newer text of a'));
	drafts.remove('c');
	await drafts.settle();
	const later = await setup('kept');
	assert.deepEqual(textsOf(later.drafts), { a: 'newer text of a', '../b': 'text of b' });
	assert.deepEqual([...problems, ...later.damaged], []);
	assert.equal((await readdir(join(folder, 'kept'))).length, 2);
});

test('when something cannot be written, that is said, and its older version stays', async () => {
	const { drafts, problems } = await setup('stuck');
	drafts.set(draft('old', 'text'));
	drafts.set(draft('a', 'an hour of work'));
	await drafts.settle();
	// A file in the place of the folder: nothing can be written there.
	const place = join(folder, 'stuck');
	await rename(place, `${place}-away`);
	await writeFile(place, '');
	drafts.set(draft('a', 'an hour of work, and more'));
	await drafts.settle();
	assert.equal(drafts.textOf('a'), 'an hour of work');
	assert.deepEqual(problems, ['unavailable']);
	await rm(place);
	await rename(`${place}-away`, place);
	assert.deepEqual(textsOf((await setup('stuck')).drafts), { old: 'text', a: 'an hour of work' });

	await drafts.settle();
	assert.deepEqual(problems, ['unavailable', undefined]);
	assert.deepEqual(textsOf((await setup('stuck')).drafts), {
		old: 'text',
		a: 'an hour of work, and more'
	});
});

test('deleting drafts on a full disk makes room for what is waiting', async () => {
	let room = 3;
	const files = new Set<string>();
	const { drafts } = await setup('full', {
		...realDisk,
		async write(path, text) {
			if (!files.has(path) && files.size >= room)
				throw Object.assign(new Error('full'), { code: 'ENOSPC' });
			await realDisk.write(path, text);
			files.add(path);
		},
		async remove(path) {
			await realDisk.remove(path);
			files.delete(path);
		}
	});
	for (const id of ['a', 'b', 'c', 'd']) drafts.set(draft(id, `text of ${id}`));
	await drafts.settle();
	assert.equal(drafts.problem(), 'full');
	assert.equal(drafts.textOf('d'), undefined);
	drafts.remove('a');
	await drafts.settle();
	assert.equal(drafts.problem(), undefined);
	assert.deepEqual(Object.keys(textsOf(drafts)).sort(), ['b', 'c', 'd']);
	// Whoever deletes what cannot be written hears no more of it.
	room = 0;
	drafts.set(draft('e', 'text of e'));
	await drafts.settle();
	assert.equal(drafts.problem(), 'full');
	drafts.remove('e');
	await drafts.settle();
	assert.equal(drafts.problem(), undefined);
});

test('a file that is damaged is said, and stays, and does not take the others with it', async () => {
	const { drafts } = await setup('damaged');
	drafts.set(draft('a', 'text'));
	await drafts.settle();
	const broken = join(folder, 'damaged/x.json');
	await writeFile(broken, '{"id":');
	await writeFile(copyFor(broken), '{"id":');
	const later = await setup('damaged');
	assert.deepEqual(textsOf(later.drafts), { a: 'text' });
	assert.deepEqual(later.damaged, [broken]);
	assert.equal(await readFile(broken, 'utf8'), '{"id":');
	assert.ok(!(await readdir(join(folder, 'damaged'))).some((name) => name.endsWith('.new')));
});

test('a draft that is too large is not taken for one that is kept, and holds up no other', async () => {
	const { drafts, problems } = await setup('large');
	drafts.set(draft('a', 'short'));
	await drafts.settle();
	drafts.set(draft('a', 'x'.repeat(20_000_001)));
	drafts.set(draft('b', 'text'));
	await drafts.settle();
	assert.deepEqual(textsOf(drafts), { a: 'short', b: 'text' });
	assert.deepEqual(problems, ['full']);
	drafts.remove('a');
	await drafts.settle();
	assert.deepEqual(problems, ['full', undefined]);
});

test('what comes at the very end of a run is written without another reason', async () => {
	for (let turns = 0; turns < 25; turns++) {
		const files = new Map<string, string>();
		const drafts = createDrafts('/drafts', () => {}, {
			...realDisk,
			makeFolder: async () => {},
			async write(path, text) {
				files.set(path, text);
				if (files.size > 1) return;
				void (async () => {
					for (let i = 0; i < turns; i++) await Promise.resolve();
					drafts.set(draft('b', 'last'));
				})();
			}
		});
		drafts.set(draft('a', 'first'));
		await new Promise((resolve) => setImmediate(resolve));
		assert.equal(files.size, 2, `after ${turns} turns`);
	}
});

test('a draft that did not fit is tried again as soon as another one is deleted', async () => {
	const files = new Set<string>();
	const failing = Promise.withResolvers<void>();
	const drafts = createDrafts('/drafts', () => {}, {
		...realDisk,
		makeFolder: async () => {},
		async write(path) {
			if (files.size > 0 && !files.has(path)) {
				// The author deletes the other one while this is being tried.
				drafts.remove('a');
				failing.resolve();
				throw Object.assign(new Error('full'), { code: 'ENOSPC' });
			}
			files.add(path);
		},
		remove: async (path) => void files.delete(path)
	});
	drafts.set(draft('a', 'first'));
	await drafts.settle();
	drafts.set(draft('b', 'second'));
	await failing.promise;
	await new Promise((resolve) => setImmediate(resolve));
	assert.equal(drafts.textOf('b'), 'second');
	assert.equal(drafts.problem(), undefined);
});

test('a draft whose file has other line ends now is written again', async () => {
	const { drafts } = await setup('form');
	drafts.set(draft('a', 'text'));
	await drafts.settle();
	drafts.set({ ...draft('a', 'text'), form: { crlf: true } });
	await drafts.settle();
	assert.deepEqual((await setup('form')).drafts.all()[0].form, { crlf: true });
});
