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
import { join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { after, test } from 'node:test';
import { createDocuments, type Questions } from './documents.ts';
import { writeSafely } from './write.ts';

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
	const documents = createDocuments(join(folder, memory), questions);
	return { documents, asked, memory };
}

async function openFrom({ documents }: ReturnType<typeof setup>) {
	const file = await documents.open();
	assert.ok(file && 'id' in file && file.id, JSON.stringify(file));
	return { ...file, id: file.id };
}

test('a document from a file may not run until the person says so, also after a restart', async () => {
	const path = join(folder, 'a.lean');
	await writeFile(path, '#eval 1');
	const first = setup(path);
	const { id, text } = await openFrom(first);
	assert.equal(text, '#eval 1');
	assert.equal(first.documents.mayRun(id, '#eval 1'), false);
	// Saving a version of it changes nothing about where it is from.
	await first.documents.save(id, 'a.lean', '#eval 1 -- x', false);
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
	const { id } = await openFrom({ documents } as ReturnType<typeof setup>);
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
	assert.equal(await no.documents.save(older.id, 'shared.lean', 'one, mine', false), undefined);
	assert.equal(await readFile(path, 'utf8'), 'two, by a coauthor');
	assert.deepEqual(no.asked, ['replace shared.lean']);
	assert.deepEqual(await no.documents.look(older.id, 'one'), {
		isSaved: true,
		isChanged: true,
		isMissing: false
	});
	assert.deepEqual(await no.documents.save(newer.id, 'shared.lean', 'two, mine', false), {
		name: 'shared.lean'
	});
	assert.deepEqual(await no.documents.look(newer.id, 'two'), {
		isSaved: false,
		isChanged: false,
		isMissing: false
	});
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
	assert.deepEqual(await documents.save('mine', '../../etc/c.lean', 'one', false), {
		name: 'c.lean'
	});
	assert.deepEqual(asked, ['where c.lean']);
	await rm(path);
	assert.deepEqual(await documents.save('mine', 'c.lean', 'two', false), { name: 'c.lean' });
	assert.equal(await readFile(path, 'utf8'), 'two');
});

test('many at once are done one after the other', async () => {
	const path = join(folder, 'd.lean');
	const { documents, memory } = setup(path);
	const texts = ['1', '2', '3', '4', '5'];
	const results = await Promise.all(
		texts.map((text) => documents.save('mine', 'd.lean', text, false))
	);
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
	assert.deepEqual(await documents.save('mine', 'e.lean', 'one', false), { name: 'e.lean' });
});

test('a file that would be damaged is not opened', async () => {
	const path = join(folder, 'f.lean');
	await writeFile(path, Buffer.from([0x66, 0xff, 0xfe]));
	const { documents } = setup(path);
	const problem = 'f.lean is not a text file that Distill can read.';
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
	await documents.save('mine', 'pasted.lean', program, false);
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

test('a file that is opened again is the same document, unless something else is in it', async () => {
	const path = join(folder, 'again.lean');
	await writeFile(path, 'one');
	const all = setup(path);
	const first = await openFrom(all);
	assert.equal((await openFrom(all)).id, first.id);
	const asItIs = await all.documents.reopen(first.id);
	assert.ok(asItIs && 'id' in asItIs && asItIs.id !== first.id);
	await writeFile(path, 'two');
	const second = await openFrom(all);
	assert.ok(![first.id, asItIs.id].includes(second.id));
	assert.deepEqual(new Set(second.others), new Set([first.id, asItIs.id]));
	await rm(path);
	assert.deepEqual(await all.documents.look(second.id, 'two'), {
		isSaved: true,
		isChanged: false,
		isMissing: true
	});
});

test('a save that Distill could not write down is not taken for a change by another program', async () => {
	const path = join(folder, 'cut-short.lean');
	const { documents, asked, memory } = setup(path, { yes: false });
	await writeFile(path, 'one');
	const { id } = await openFrom({ documents } as ReturnType<typeof setup>);
	await documents.save(id, 'cut-short.lean', 'two', false);
	// As it is when the computer stops right after the file is written, and before the record is.
	const place = join(folder, memory);
	const known = JSON.parse(await readFile(place, 'utf8'));
	const record = known.documents.find(([name]: [string]) => name === id)[1];
	const { path: file, content } = record;
	record.content = 'of the older text';
	record.next = { path: file, content };
	await writeFile(place, JSON.stringify(known));
	const later = setup(path, { yes: false, memory });
	assert.deepEqual(await later.documents.look(id, 'two'), {
		isSaved: true,
		isChanged: false,
		isMissing: false
	});
	assert.deepEqual(await later.documents.save(id, 'cut-short.lean', 'three', false), {
		name: 'cut-short.lean'
	});
	assert.deepEqual([...asked, ...later.asked], []);

	// And if it stopped before that, the older text is what it knows.
	record.content = content;
	record.next = { path: file, content: 'never written' };
	await writeFile(path, 'two');
	await writeFile(place, JSON.stringify(known));
	const last = setup(path, { memory });
	assert.equal((await last.documents.look(id, 'two'))?.isSaved, true);
});
