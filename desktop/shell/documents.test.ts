import assert from 'node:assert/strict';
import {
	chmod,
	link,
	mkdir,
	mkdtemp,
	readdir,
	readFile,
	rm,
	stat,
	symlink,
	writeFile
} from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { after, mock, test } from 'node:test';
import { mayClose } from './closing.ts';
import { createDocuments, type Questions } from './documents.ts';
import { realDisk } from './disk.ts';
import { createDrafts } from './drafts.ts';
import { writeSafely } from './write.ts';

const saying = (id: string, version: number, source: string, isSample: boolean, shown = id) => ({
	shown,
	waiting: [{ id, version, source, isSample }]
});

const folder = await mkdtemp(join(tmpdir(), 'distill-files-'));
// What a test did last can still be written down.
after(() => rm(folder, { recursive: true, force: true, maxRetries: 5 }));

let number = 0;
/** Documents of someone who chooses `path` and answers `yes`, and what they were asked. */
function setup(path: string, { yes = true, memory = `memory-${++number}` } = {}) {
	const asked: string[] = [];
	const say = (question: string) => async (name: string) => {
		asked.push(`${question} ${name}`);
		return yes;
	};
	const questions: Questions = {
		whichFile: async () => path,
		whereToSave: async (name) => {
			asked.push(`where ${name}`);
			return path;
		},
		mayReplace: say('replace'),
		mayRisk: say('risk')
	};
	const drafts = createDrafts(join(folder, `${memory}-drafts`), () => {});
	const documents = createDocuments(join(folder, memory), questions, { drafts });
	return { documents, asked, memory, drafts };
}

async function openFrom({ documents }: ReturnType<typeof setup>) {
	const file = await documents.open();
	assert.ok(file && 'id' in file && file.id, JSON.stringify(file));
	return { id: file.id, text: file.source };
}

test('a document from a file may not run until the person says so, also after a restart', async () => {
	const path = join(folder, 'a.lean');
	await writeFile(path, '#eval 1');
	const first = setup(path);
	const { id, text } = await openFrom(first);
	assert.equal(text, '#eval 1');
	assert.equal(first.documents.mayRun(id, '#eval 1'), false);
	// Saving a version of it changes nothing about where it is from.
	await first.documents.save(id, '#eval 1 -- x', false);
	const second = setup(path, { memory: first.memory });
	await second.documents.ready;
	assert.equal(second.documents.mayRun(id, '#eval 1'), false);
	await second.documents.trust(id);
	const third = setup(path, { memory: first.memory });
	await third.documents.ready;
	assert.equal(third.documents.mayRun(id, '#eval 1'), true);
	// The same content again is not another risk, and other content is.
	assert.equal(third.documents.mayRun((await openFrom(third)).id, '#eval 1'), true);
	await writeFile(path, '#eval 2');
	assert.equal(third.documents.mayRun((await openFrom(third)).id, '#eval 1'), false);
});

test('only what began here is trusted from the start', async () => {
	const { documents } = setup(join(folder, 'b.lean'));
	await documents.ready;
	for (const id of [undefined, 'unknown', '__proto__', 'constructor'])
		assert.equal(documents.mayRun(id, '#eval 1'), false, id);
	documents.begin('mine');
	assert.equal(documents.mayRun('mine', '#eval 1'), true);
	await writeFile(join(folder, 'b.lean'), 'x');
	const { id } = await openFrom({ documents } as unknown as ReturnType<typeof setup>);
	documents.begin(id);
	assert.equal(documents.mayRun(id, '#eval 1'), false, 'a file does not become the author’s own');
});

test('a broken memory trusts nothing', async () => {
	await writeFile(join(folder, 'broken'), '{"documents": 3');
	const { documents } = setup(join(folder, 'b.lean'), { memory: 'broken' });
	await documents.ready;
	assert.equal(documents.mayRun('mine', '#eval 1'), false);
});

test('two drafts of one file: neither writes over what the other one has not seen', async () => {
	const path = join(folder, 'shared.lean');
	await writeFile(path, 'one');
	const no = setup(path, { yes: false });
	const older = await openFrom(no);
	await writeFile(path, 'two, by a coauthor');
	const newer = await openFrom(no);
	assert.notEqual(older.id, newer.id);
	assert.equal(await no.documents.save(older.id, 'one, mine', false), undefined);
	assert.equal(await readFile(path, 'utf8'), 'two, by a coauthor');
	assert.deepEqual(no.asked, ['replace shared.lean']);
	assert.equal((await no.documents.openDraft(older.id))?.source, 'one, mine');
	assert.equal(no.documents.stateOf(older.id)?.label, 'File changed');
	assert.deepEqual(await no.documents.save(newer.id, 'two, mine', false), {
		name: 'shared.lean'
	});
	assert.equal(no.documents.stateOf(newer.id)?.label, 'Saved');
	no.documents.hear(saying(newer.id, 1, 'two', false));
	// The page has gone back to it, so its file is looked at before anything is said.
	assert.equal(no.documents.stateOf(newer.id)?.label, undefined);
	await no.documents.settle();
	assert.equal(no.documents.stateOf(newer.id)?.label, 'Edited');
});

test('an export does not write over changes by others without a question', async () => {
	const path = join(folder, 'x-exported.lean');
	const { documents, asked } = setup(path, { yes: false });
	assert.deepEqual(await documents.export('x-exported.lean', 'one'), { name: 'x-exported.lean' });
	assert.deepEqual(await documents.export('x-exported.lean', 'two'), { name: 'x-exported.lean' });
	await writeFile(path, 'from elsewhere');
	assert.equal(await documents.export('x-exported.lean', 'three'), undefined);
	assert.equal(await readFile(path, 'utf8'), 'from elsewhere');
	assert.equal(asked.at(-1), 'replace x-exported.lean');
});

test('a file that is gone is written again, and the page never names a path', async () => {
	const path = join(folder, 'c.lean');
	const { documents, asked } = setup(path);
	assert.deepEqual(await documents.save('mine', 'one', false), {
		name: 'c.lean'
	});
	assert.deepEqual(asked, ['where one.lean']);
	await documents.export('../../etc/x.lean', 'x');
	assert.equal(asked.at(-1), 'where x.lean');
	await documents.save('mine', 'one', false);
	await rm(path);
	assert.deepEqual(await documents.save('mine', 'two', false), { name: 'c.lean' });
	assert.equal(await readFile(path, 'utf8'), 'two');
});

test('many at once are done one after the other', async () => {
	const path = join(folder, 'd.lean');
	const { documents, memory } = setup(path);
	const texts = ['1', '2', '3', '4', '5'];
	const results = await Promise.all(texts.map((text) => documents.save('mine', text, false)));
	assert.deepEqual(
		results,
		texts.map(() => ({ name: 'd.lean' }))
	);
	assert.equal(await readFile(path, 'utf8'), '5');
	JSON.parse(await readFile(join(folder, memory), 'utf8'));
});

test('a file is saved even if Distill cannot write down that it was', async () => {
	const path = join(folder, 'e.lean');
	await mkdir(join(folder, 'in-the-way'));
	const { documents } = setup(path, { memory: 'in-the-way' });
	assert.deepEqual(await documents.save('mine', 'one', false), { name: 'e.lean' });
});

test('a file that would be damaged is not opened', async () => {
	const path = join(folder, 'f.lean');
	await writeFile(path, Buffer.from([0x66, 0xff, 0xfe]));
	const { documents } = setup(path);
	const problem =
		'f.lean is no text in UTF-8, which is what Distill reads. If it is a text, save it as UTF-8 in the program that it comes from.';
	assert.deepEqual(await documents.open(), { problem });
	const missing = setup(join(folder, 'missing.lean'));
	assert.deepEqual(await missing.documents.open(), { problem: 'missing.lean could not be read.' });
});

test('a file is replaced as a whole, and keeps its permissions and its links', async () => {
	const path = join(folder, 'whole.lean');
	await writeFile(path, 'old');
	await chmod(path, 0o640);
	await symlink(path, join(folder, 'link.lean'));
	await writeSafely(join(folder, 'link.lean'), 'new');
	assert.equal(await readFile(path, 'utf8'), 'new');
	if (process.platform !== 'win32') assert.equal((await stat(path)).mode & 0o777, 0o640);
	assert.equal((await readdir(folder)).filter((name) => name.endsWith('.new')).length, 0);
	await link(path, join(folder, 'second.lean'));
	await writeSafely(path, 'newer');
	assert.equal(await readFile(join(folder, 'second.lean'), 'utf8'), 'newer', 'a second name stays');
	assert.equal((await readdir(folder)).filter((name) => name.endsWith('.new')).length, 0);
	await assert.rejects(writeSafely(folder, 'x'));
});

test(
	'when writing fails in the middle, the old text is still there',
	{ skip: process.platform === 'win32' },
	async () => {
		const path = join(folder, 'thesis.lean');
		const old = '-- my old work\n'.repeat(200);
		await writeFile(path, old);
		const save = `import { writeSafely } from ${JSON.stringify(join(import.meta.dirname, 'write.ts'))};
			process.on('SIGXFSZ', () => {});
			await writeSafely(${JSON.stringify(path)}, 'new '.repeat(1_000_000)).then(() => console.log('saved'), () => {});`;
		// No file may get larger than this, which is like a disk that is full.
		const { stdout } = spawnSync(
			'sh',
			['-c', 'ulimit -f 64; exec "$0" --input-type=module -e "$1"', process.execPath, save],
			{ encoding: 'utf8' }
		);
		assert.equal(stdout, '');
		assert.equal(await readFile(path, 'utf8'), old);
	}
);

test('a paste from outside that can run something is remembered with the document', async () => {
	const path = join(folder, 'pasted.lean');
	const first = setup(path);
	const { documents } = first;
	await documents.ready;
	const own = 'theorem a : True := trivial\n';
	const program = `${own}\n#eval f\n`;
	documents.begin('mine');
	documents.begin('other');
	// English and theorems change nothing, and neither does what is copied from the author's own documents.
	documents.paste('mine', undefined, own, `${own}Let x ∈ A.\n`);
	documents.paste('mine', 'mine', own, program);
	documents.paste('mine', 'other', own, program);
	assert.equal(documents.mayRun('mine', program), true);
	documents.paste('mine', undefined, own, program);
	assert.equal(documents.originOf('mine'), 'pasted');
	assert.equal(documents.mayRun('mine', program), false);
	// As after an undo, and a redo.
	assert.equal(documents.mayRun('mine', own), true);
	assert.equal(documents.mayRun('mine', program), false);

	// Saving, another start and opening the file again do not make it the author's own.
	await documents.save('mine', program, false);
	const second = setup(path, { memory: first.memory });
	await second.documents.ready;
	assert.equal(second.documents.mayRun('mine', program), false);
	assert.equal(second.documents.mayRun((await openFrom(second)).id, program), false);

	// The person allows it, and then something else is pasted.
	await second.documents.trust('mine');
	assert.equal(second.documents.mayRun('mine', program), true);
	second.documents.paste('mine', undefined, program, `${program}\n#eval g\n`);
	assert.equal(second.documents.mayRun('mine', program), false);
});

test('what is copied from a document that may not run stays what it is', async () => {
	const path = join(folder, 'source.lean');
	await writeFile(path, '#eval f');
	const own = setup(path);
	const { id } = await openFrom(own);
	own.documents.begin('mine');
	own.documents.paste('mine', id, '', '#eval f');
	assert.equal(own.documents.originOf('mine'), 'pasted');
	// Nothing is pasted into a file that makes it better.
	own.documents.paste(id, 'mine', '#eval f', '');
	assert.equal(own.documents.originOf(id), 'file');
});

test('the author is told once of an older text of a file, and not each time that it is opened', async () => {
	const path = join(folder, 'told-once.lean');
	await writeFile(path, 'one');
	const { documents, ...all } = setup(path);
	const open = () => openFrom({ documents, ...all });
	const versions = (id: string) =>
		documents.stateOf(id)!.notices.flatMap((n) => (n.kind === 'version' ? [n.entry.id] : []));
	const first = await open();
	documents.hear(saying(first.id, 1, 'one, a long time ago', false));
	await writeFile(path, 'two');
	const second = await open();
	assert.deepEqual(versions(second.id), [first.id]);
	// Nobody has said that they know of it.
	assert.deepEqual(versions((await open()).id), [first.id]);
	const [notice] = documents.stateOf(second.id)!.notices;
	documents.dismiss(notice);
	assert.deepEqual(versions((await open()).id), []);
	await writeFile(path, 'three');
	assert.deepEqual(versions((await open()).id), []);
	assert.ok(documents.list().some(({ id }) => id === first.id));
	// It is something new if the author goes on with it.
	await documents.openDraft(first.id);
	documents.hear(saying(first.id, 2, 'one, and more', false));
	assert.deepEqual(versions((await open()).id), [first.id]);
});

test('a file that is opened again is the same document, unless something else is in it', async () => {
	const path = join(folder, 'again.lean');
	await writeFile(path, 'one');
	const { documents, ...all } = setup(path);
	const first = await openFrom({ documents, ...all });
	assert.equal((await openFrom({ documents, ...all })).id, first.id);

	// With changes the author gets those, and the file only if they ask for it.
	documents.hear(saying(first.id, 1, 'one, mine', false));
	assert.deepEqual(await openFrom({ documents, ...all }), { id: first.id, text: 'one, mine' });
	const [notice] = documents.stateOf(first.id)!.notices;
	assert.ok(notice?.kind === 'draft' && notice.isInstead);
	const asItIs = await documents.openFileOf(first.id);
	assert.ok(asItIs && 'id' in asItIs && asItIs.id !== first.id);
	assert.equal(asItIs.source, 'one');
	assert.deepEqual(
		documents.stateOf(asItIs.id)!.notices.map((n) => n.kind === 'version' && n.entry.id),
		[first.id]
	);

	await writeFile(path, 'two');
	const second = await openFrom({ documents, ...all });
	assert.ok(![first.id, asItIs.id].includes(second.id));
	// The one with changes is what the author should know of, although the other one is newer.
	const [other] = documents.stateOf(second.id)!.notices;
	assert.equal(other?.kind === 'version' && other.entry.id, first.id);
	assert.equal(second.text, 'two');
	await rm(path);
	await documents.look();
	assert.equal(documents.stateOf(second.id)?.label, 'Not saved');
	assert.ok(documents.stateOf(second.id)?.notices.some((n) => n.kind === 'missing'));
});

test(
	'a file is the same by each of its names',
	{ skip: process.platform === 'win32' },
	async () => {
		const [path, other] = [join(folder, 'real.lean'), join(folder, 'other-name.lean')];
		await writeFile(path, 'one');
		await symlink(path, other);
		const all = setup(path);
		const { id } = await openFrom(all);
		all.documents.hear(saying(id, 1, 'an hour of work', false));
		const again = await all.documents.openAt(other);
		assert.deepEqual(again, { id, source: 'an hour of work' });
	}
);

test('a save that Distill could not write down is not taken for a change by another program', async () => {
	const path = join(folder, 'cut-short.lean');
	const first = setup(path, { yes: false });
	const { documents, asked, memory } = first;
	await writeFile(path, 'one');
	const { id } = await openFrom(first);
	await documents.save(id, 'two', false);
	await first.drafts.settle();
	// As it is when the computer stops right after the file is written, and before the record is.
	const place = join(folder, memory);
	const known = JSON.parse(await readFile(place, 'utf8'));
	const record = known.documents.find(([name]: [string]) => name === id)[1];
	const { path: file, content } = record;
	record.content = 'of the older text';
	record.next = { path: file, content };
	await writeFile(place, JSON.stringify(known));
	const later = setup(path, { yes: false, memory });
	await later.documents.load();
	assert.equal(later.documents.stateOf(id)?.label, 'Saved');
	assert.deepEqual(later.documents.stateOf(id)?.notices, []);
	assert.deepEqual(await later.documents.save(id, 'three', false), { name: 'cut-short.lean' });
	assert.deepEqual([...asked, ...later.asked], []);

	// And if it stopped before that, the older text is what it knows.
	record.content = content;
	record.next = { path: file, content: 'never written' };
	await writeFile(path, 'two');
	await writeFile(place, JSON.stringify(known));
	const last = setup(path, { memory });
	await last.documents.ready;
	assert.equal((await openFrom(last)).id, id);
});

test('a long name is no problem', { skip: process.platform === 'win32' }, async () => {
	const path = join(folder, `${'度'.repeat(80)}.lean`);
	await writeFile(path, 'one');
	await writeSafely(path, 'two');
	assert.equal(await readFile(path, 'utf8'), 'two');
});

test('a save waits for its dialog, and nothing else does', async () => {
	const all = setup(join(folder, 'g.lean'));
	const { drafts } = all;
	const documents = createDocuments(
		join(folder, 'waiting'),
		{
			whichFile: async () => undefined,
			whereToSave: () => new Promise(() => {}),
			mayReplace: async () => false,
			mayRisk: async () => false
		},
		{ drafts }
	);
	documents.hear(saying('mine', 1, 'words', false));
	void documents.save('mine', 'words', false);
	await documents.settle();
	await drafts.settle();
	assert.deepEqual(await documents.lost(), []);
});

test('without the record of the documents, the last draft is what opens', async () => {
	const path = join(folder, 'unused.lean');
	const first = setup(path);
	for (const text of ['older', 'newer']) {
		first.documents.hear(saying(text, 1, text, false));
		await first.drafts.settle();
		await new Promise((resolve) => setTimeout(resolve, 5));
	}
	first.documents.hear(saying('older', 2, 'older', false));
	await first.documents.settle();
	const second = setup(path, { memory: first.memory });
	await second.documents.load();
	assert.equal(second.documents.opening()?.source, 'older');
	await writeFile(join(folder, first.memory), '{"documents":[["x",nu');
	const third = setup(path, { memory: first.memory });
	await third.documents.load();
	assert.equal(third.documents.opening()?.source, 'newer');
});

test('a save is noted before it begins, so that a crash in the middle leaves nothing behind', async () => {
	const path = join(folder, 'crash.lean');
	for (const isReplaced of [false, true]) {
		await writeFile(path, 'one');
		const memory = `crash-${isReplaced}`;
		const drafts = createDrafts(join(folder, `${memory}-drafts`), () => {});
		let copy: string | undefined;
		const begun = Promise.withResolvers<void>();
		const documents = createDocuments(
			join(folder, memory),
			{
				whichFile: async () => path,
				whereToSave: async () => path,
				mayReplace: async () => assert.fail('nobody else has written to it'),
				mayRisk: async () => true
			},
			{
				drafts,
				disk: {
					...realDisk,
					async write(place, text, isInPlaceFine, copyAt) {
						if (place !== path) return realDisk.write(place, text, isInPlaceFine, copyAt);
						// The computer stops here: the copy is half written, or has just taken the place of the file.
						copy = copyAt;
						await writeFile(isReplaced ? path : copyAt!, isReplaced ? text : text.slice(0, 1));
						begun.resolve();
						await new Promise(() => {});
					}
				}
			}
		);
		const opening = await documents.open();
		assert.ok(opening && 'id' in opening);
		documents.hear(saying(opening.id, 1, 'two', false));
		void documents.save(opening.id, 'two', false);
		await begun.promise;
		await drafts.settle();
		assert.ok(copy);
		const { documents: records } = JSON.parse(await readFile(join(folder, memory), 'utf8'));
		assert.equal(records[0][1].next.copy, copy);

		const later = setup(path, { memory });
		await later.documents.load();
		await later.documents.settle();
		assert.equal(later.documents.stateOf(opening.id)?.label, isReplaced ? 'Saved' : 'Edited');
		await assert.rejects(stat(copy), 'what is left of it is cleared away');
	}
});

test('a start shows the file if the author has changed nothing since, and their text if they have', async () => {
	const path = join(folder, 'next-start.lean');
	for (const [last, isSaved, shown, label, kind] of [
		['one', false, 'by a coauthor', 'Saved', undefined],
		['one, saved', true, 'by a coauthor', 'Saved', 'version'],
		['one, mine', false, 'one, mine', 'File changed', 'changed']
	] as const) {
		await writeFile(path, 'one');
		const first = setup(path);
		const { id } = await openFrom(first);
		first.documents.hear(saying(id, 1, last, false));
		if (isSaved) await first.documents.save(id, last, false);
		await first.drafts.settle();
		await first.documents.settle();
		await writeFile(path, 'by a coauthor');
		const { documents } = setup(path, { memory: first.memory });
		await documents.load();
		const opening = documents.opening()!;
		assert.equal(opening.source, shown);
		const state = documents.stateOf(opening.id)!;
		assert.equal(state.label, label);
		const [notice] = state.notices;
		assert.equal(notice?.kind, kind);
		// It was not here to see who it was.
		if (notice?.kind === 'changed') assert.equal(notice.isKnown, false);
		assert.ok(
			[opening, ...documents.list()].some((entry) => entry.id === id),
			'neither is gone'
		);
	}
});

test('a notice that was closed comes back only for something new, and equal texts are no conflict', async () => {
	const path = join(folder, 'closed.lean');
	await writeFile(path, 'one');
	const all = setup(path, { yes: false });
	const { documents, asked } = all;
	const { id } = await openFrom(all);
	const kinds = () => documents.stateOf(id)!.notices.map(({ kind }) => kind);
	documents.hear(saying(id, 1, 'mine', false));
	await writeFile(path, 'two');
	await documents.look();
	assert.deepEqual(kinds(), ['changed']);
	documents.dismiss(documents.stateOf(id)!.notices[0]);
	await documents.look();
	assert.deepEqual(kinds(), []);
	assert.equal(documents.stateOf(id)?.label, 'File changed');
	await writeFile(path, 'three');
	await documents.look();
	assert.deepEqual(kinds(), ['changed']);

	// The author writes the same. From there on it is one text again, and nobody is asked.
	documents.hear(saying(id, 2, 'three', false));
	await documents.look();
	assert.equal(documents.stateOf(id)?.label, 'Saved');
	documents.hear(saying(id, 3, 'three, and more', false));
	assert.equal(documents.stateOf(id)?.label, 'Edited');
	assert.deepEqual(await documents.save(id, 'three, and more', false), { name: 'closed.lean' });
	assert.deepEqual(asked, []);
});

test('other line ends are nobody’s change, and are kept, also after a restart', async () => {
	const path = join(folder, 'ends.lean');
	for (const [name, before, after] of [
		['ends', 'x\ny\n', 'x\r\ny\r\n'],
		['mark', '\ufeffx\ny\n', 'x\ny\n']
	]) {
		await writeFile(path, before);
		const first = setup(path, { memory: `form-${name}` });
		const { id } = await openFrom(first);
		first.documents.hear(saying(id, 1, 'x\ny\n', false));
		await writeFile(path, after);
		await first.documents.look();
		assert.equal(first.documents.stateOf(id)?.label, 'Saved');
		await first.drafts.settle();

		const second = setup(path, { memory: `form-${name}`, yes: false });
		await second.documents.load();
		assert.equal(second.documents.stateOf(id)?.label, 'Saved');
		await second.documents.save(id, 'x\ny\nz\n', false);
		const ends = after.includes('\r') ? '\r\n' : '\n';
		assert.equal(await readFile(path, 'utf8'), `x${ends}y${ends}z${ends}`);
		assert.deepEqual(second.asked, []);
	}
	// The author has changed nothing, so a newer file simply opens.
	await writeFile(path, 'x\ny\n');
	const first = setup(path, { memory: 'form-newer' });
	const { id } = await openFrom(first);
	await writeFile(path, 'x\r\ny\r\n');
	await first.documents.look();
	await first.drafts.settle();
	await writeFile(path, 'x\r\nnew\r\n');
	const second = setup(path, { memory: 'form-newer' });
	await second.documents.load();
	const opening = second.documents.opening()!;
	assert.equal(opening.source, 'x\nnew\n');
	assert.notEqual(opening.id, id);
});

test('if it cannot be written down where a document is, that is said, and the next start asks', async () => {
	const [path, other] = [join(folder, 'old-place.lean'), join(folder, 'new-place.lean')];
	await writeFile(path, 'one');
	let isFull = false;
	const memory = join(folder, 'forgetful');
	const disk = {
		...realDisk,
		async write(...values: Parameters<typeof realDisk.write>) {
			if (isFull && values[0] === memory)
				throw Object.assign(new Error('full'), { code: 'ENOSPC' });
			return realDisk.write(...values);
		}
	};
	const asked: string[] = [];
	const run = () => {
		const drafts = createDrafts(join(folder, 'forgetful-drafts'), () => {}, disk);
		const questions: Questions = {
			whichFile: async () => path,
			whereToSave: async (name) => {
				asked.push(name);
				return other;
			},
			mayReplace: async () => assert.fail('nobody has changed it'),
			mayRisk: async () => true
		};
		return { drafts, documents: createDocuments(memory, questions, { drafts, disk }) };
	};
	const { documents, drafts } = run();
	const opening = await documents.open();
	assert.ok(opening && 'id' in opening);
	const { id } = opening;
	await documents.settle();
	const kinds = () => documents.stateOf(id)!.notices.map(({ kind }) => kind);
	assert.deepEqual(kinds(), []);
	isFull = true;
	await documents.save(id, 'two', true);
	await drafts.settle();
	assert.equal(documents.stateOf(id)?.label, 'Saved');
	assert.deepEqual(kinds(), ['record']);

	isFull = false;
	const later = run();
	await later.documents.load();
	assert.equal(later.documents.opening()?.source, 'two');
	assert.equal(later.documents.stateOf(id)?.label, 'Draft');
	await later.documents.save(id, 'three', false);
	assert.equal(asked.length, 2, 'the place is asked for again');
	assert.equal(await readFile(path, 'utf8'), 'one');
	assert.equal(await readFile(other, 'utf8'), 'three');
});

test('a file that takes long at the start does not take the page away from what it shows', async () => {
	const path = join(folder, 'slow-start.lean');
	await writeFile(path, 'one');
	const first = setup(path);
	const { id } = await openFrom(first);
	await first.drafts.settle();
	await writeFile(path, 'newer');
	const answers = Promise.withResolvers<void>();
	const drafts = createDrafts(join(folder, `${first.memory}-drafts`), () => {});
	const states: (string | undefined)[] = [];
	const documents = createDocuments(
		join(folder, first.memory),
		{
			whichFile: async () => path,
			whereToSave: async () => path,
			mayReplace: async () => true,
			mayRisk: async () => true
		},
		{
			drafts,
			onstate: (state) => states.push(`${state.id === id} ${state.label}`),
			disk: {
				...realDisk,
				async read(place) {
					if (place === path) await answers.promise;
					return realDisk.read(place);
				}
			}
		}
	);
	await documents.load(20);
	assert.deepEqual(documents.opening(), { id, source: 'one' });
	documents.hear(saying(id, 1, 'one', false));
	assert.equal(states.at(-1), 'true undefined');
	answers.resolve();
	await documents.settle();
	await documents.settle();
	assert.equal(states.at(-1), 'true File changed');
});

test('a text is a draft before the person has said where it is to be saved', async () => {
	const drafts = createDrafts(join(folder, 'before-dialog'), () => {});
	const never = () => new Promise<never>(() => {});
	const documents = createDocuments(
		join(folder, 'before-dialog.json'),
		{ whichFile: never, whereToSave: never, mayReplace: never, mayRisk: never },
		{ drafts }
	);
	void documents.save('mine', 'words', false);
	await drafts.settle();
	assert.equal(drafts.textOf('mine'), 'words');
});

test('what Distill has saved can be opened again, however large it is', async () => {
	const path = join(folder, 'large.lean');
	const text = 'x'.repeat(5_100_000);
	await writeFile(path, text);
	const all = setup(path);
	assert.deepEqual(await all.documents.open(), { problem: 'large.lean is too large for Distill.' });
	await all.documents.save('mine', `${text}y`, false);
	await all.documents.look();
	assert.equal(all.documents.stateOf('mine')?.label, 'Saved');
	assert.ok('source' in (await all.documents.openAt(path))!);
});

test('a file that is gone for the second time is said again', async () => {
	const path = join(folder, 'gone-twice.lean');
	await writeFile(path, 'one');
	const all = setup(path);
	const { documents } = all;
	const { id } = await openFrom(all);
	for (let i = 0; i < 2; i++) {
		await rm(path);
		await documents.look();
		const [notice] = documents.stateOf(id)!.notices;
		assert.equal(notice?.kind, 'missing');
		documents.dismiss(notice);
		assert.deepEqual(documents.stateOf(id)!.notices, []);
		await writeFile(path, 'one');
		await documents.look();
	}
});

test('before the window closes, files are looked at that hold the only copy', async () => {
	const path = join(folder, 'only-copy.lean');
	await writeFile(path, 'one');
	await writeFile(join(folder, 'no-folder'), '');
	const drafts = createDrafts(join(folder, 'no-folder'), () => {});
	const documents = createDocuments(
		join(folder, 'only-copy.json'),
		{
			whichFile: async () => path,
			whereToSave: async () => path,
			mayReplace: async () => true,
			mayRisk: async () => true
		},
		{ drafts }
	);
	const opening = await documents.open();
	assert.ok(opening && 'id' in opening);
	await drafts.settle();
	assert.deepEqual(await documents.lost(), []);
	// If the file cannot be asked, there is only the draft, and it could not be written.
	assert.deepEqual(
		documents.lostWithoutFiles().map(({ id }) => id),
		[opening.id]
	);
	await writeFile(path, 'by others');
	assert.deepEqual(
		(await documents.lost()).map(({ id }) => id),
		[opening.id]
	);
});

test('after going back to another document its file is watched, and not the one before', async () => {
	const [one, two] = [join(folder, 'watch-one.lean'), join(folder, 'watch-two.lean')];
	await writeFile(one, 'one');
	await writeFile(two, 'two');
	let watched: { path: string; run: () => void } | undefined;
	const documents = createDocuments(
		join(folder, 'watching'),
		{
			whichFile: async () => one,
			whereToSave: async () => one,
			mayReplace: async () => true,
			mayRisk: async () => true
		},
		{
			drafts: createDrafts(join(folder, 'watching-drafts'), () => {}),
			watch(path, run) {
				watched = { path, run };
				return () => (watched = undefined);
			}
		}
	);
	const opening = await documents.openAt(one);
	assert.ok('id' in opening!);
	await documents.openAt(two);
	assert.equal(watched?.path, two);
	documents.hear(saying(opening.id, 1, 'one', false));
	assert.equal(watched?.path, one);
	await documents.settle();
	assert.equal(documents.stateOf(opening.id)?.label, 'Saved');
	await writeFile(one, 'by others');
	watched?.run();
	await documents.settle();
	assert.equal(documents.stateOf(opening.id)?.label, 'File changed');
});

test('the window waits for “Save as…”, a replacement and an export, whatever comes out of them', async () => {
	for (const mode of ['save as', 'replace', 'export'] as const)
		for (const outcome of ['yes', 'cancel', 'fail'] as const) {
			const path = join(folder, `${mode} ${outcome}`, 'paper.lean');
			// A folder that is not there cannot be written to.
			if (outcome !== 'fail' || mode === 'replace') await mkdir(dirname(path), { recursive: true });
			const [busy, answer] = [Promise.withResolvers<void>(), Promise.withResolvers<void>()];
			let isAsking = false;
			const wait = async () => {
				isAsking = true;
				busy.resolve();
				await answer.promise;
				isAsking = false;
			};
			const drafts = createDrafts(join(folder, `${mode} ${outcome} drafts`), () => {});
			const documents = createDocuments(
				join(folder, `${mode} ${outcome} memory`),
				{
					whichFile: async () => path,
					async whereToSave() {
						await wait();
						return outcome === 'cancel' ? undefined : path;
					},
					async mayReplace() {
						await wait();
						return outcome !== 'cancel';
					},
					mayRisk: async () => false
				},
				{
					drafts,
					disk: {
						...realDisk,
						async write(place, ...rest) {
							if (outcome === 'fail' && place === path) throw new Error('injected');
							return realDisk.write(place, ...rest);
						}
					}
				}
			);
			let id = 'A';
			if (mode === 'replace') {
				await writeFile(path, 'before');
				const opening = await documents.open();
				assert.ok(opening && 'id' in opening);
				id = opening.id;
				await writeFile(path, 'from another program');
			} else documents.begin(id);
			documents.hear(saying(id, 1, 'the proof', false));
			const request =
				mode === 'export'
					? documents.export('paper.lean', 'the proof')
					: documents.save(id, 'the proof', false);
			await busy.promise;
			let isOver = false;
			// It takes long three times while the person is asked, however fast this computer is, and never otherwise.
			let times = 0;
			const tookLong = Promise.withResolvers<void>();
			const takesLong = async () => {
				if (isAsking && ++times < 3) return;
				if (isAsking) tookLong.resolve();
				return new Promise(() => {});
			};
			const closing = mayClose({
				holdPage: async () => 'said',
				askAboutCrash: async () => assert.fail(),
				changes: documents.changes,
				requestsAreDone: documents.requestsAreDone,
				hasFailedSince: documents.hasFailedSince,
				hasRequests: documents.hasRequests,
				filesAreSaved: documents.settle,
				draftsAreWritten: drafts.settle,
				lost: documents.lost,
				lostWithoutFiles: documents.lostWithoutFiles,
				save: async () => assert.fail(),
				askAboutLoss: async () => assert.fail(),
				askToWait: async () => assert.fail('nobody is hurried while they answer a question'),
				isAsking: () => isAsking,
				takesLong
			}).finally(() => (isOver = true));
			await tookLong.promise;
			assert.equal(isOver, false, `${mode}: closed before the answer`);
			answer.resolve();
			assert.equal(await closing, outcome === 'yes', `${mode}, ${outcome}`);
			await request;
			const now = await readFile(path, 'utf8').catch(() => undefined);
			if (outcome === 'yes') assert.equal(now, 'the proof');
			else assert.equal(now, mode === 'replace' ? 'from another program' : undefined);
		}
});

test('a text of a document that is not open any more is kept, and does not bring the document back', async () => {
	const { documents, drafts } = setup('');
	await documents.load();
	documents.begin('A');
	documents.begin('B');
	documents.hear(saying('A', 1, 'one', false));
	documents.hear(saying('B', 3, 'two', false));
	documents.hear(saying('A', 2, 'one and more', false, 'B'));
	assert.equal(documents.opening()?.id, 'B');
	await drafts.settle();
	assert.equal(drafts.textOf('A'), 'one and more');
	assert.ok(documents.list().some(({ id }) => id === 'A'));
});

test('one text that cannot be taken does not keep the others away', async () => {
	const { documents, drafts } = setup('');
	await documents.load();
	const { set } = drafts;
	drafts.set = (draft) => {
		if (draft.text === 'bad') throw new Error('injected');
		set(draft);
	};
	const log = mock.method(console, 'error', () => {});
	const waiting = ['good', 'bad', 'good too'].map((source, version) => ({
		id: source,
		version,
		source,
		isSample: false
	}));
	assert.deepEqual(documents.hear({ shown: 'good', waiting }), [0, 2]);
	log.mock.restore();
	assert.equal(documents.opening()?.id, 'good');
	assert.ok((await documents.lost()).some(({ id }) => id === 'bad'));
});
