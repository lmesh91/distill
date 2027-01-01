import assert from 'node:assert/strict';
import { execFileSync, fork } from 'node:child_process';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { isMissing, NoAnswer, realDisk } from './disk.ts';
import { createDocuments } from './documents.ts';
import { createDrafts } from './drafts.ts';
import { createFarDisk, type Helper } from './files.ts';
import { CannotReplace } from './write.ts';

console.error = () => {};

const helpers: { pid?: number; isOver: boolean }[] = [];
/** As in the app, but started by Node. */
function start(): Helper {
	const child = fork(join(import.meta.dirname, 'helper.ts'), { serialization: 'advanced' });
	const known = { pid: child.pid, isOver: false };
	helpers.push(known);
	return {
		send: (call) => child.send(call as object),
		listen(hear, ended) {
			child.on('message', hear);
			child.on('exit', () => {
				known.isOver = true;
				ended();
			});
		},
		kill: () => void child.kill('SIGKILL')
	};
}

test('files are read and written in another process, with the same answers', async () => {
	const folder = await mkdtemp(join(tmpdir(), 'distill-'));
	const disk = createFarDisk(start);
	const path = join(folder, 'a.lean');
	await disk.write(path, 'text ∩');
	assert.equal(await readFile(path, 'utf8'), 'text ∩');
	assert.deepEqual(await disk.read(path), Buffer.from('text ∩'));
	assert.notEqual(await disk.stamp(path), '');
	assert.deepEqual(await disk.list(folder), ['a.lean']);
	await assert.rejects(disk.read(join(folder, 'none')), isMissing);
	await assert.rejects(disk.list(path), { code: 'ENOTDIR' });
	disk.end();
});

test('the reason why something did not work comes through', async () => {
	const { carryOut } = await import('./files.ts');
	let hear: (reply: unknown) => void = () => {};
	const fails = (error: Error) => ({
		...realDisk,
		read: async () => {
			throw error;
		}
	});
	const through = (error: Error) =>
		createFarDisk(() => ({
			send: async (call) =>
				hear(structuredClone(await carryOut(call as Parameters<typeof carryOut>[0], fails(error)))),
			listen: (run) => (hear = run),
			kill() {}
		})).read('x');
	await assert.rejects(through(new CannotReplace()), CannotReplace);
	const cause = Object.assign(new Error('full'), { code: 'ENOSPC' });
	const error = await through(new Error('Its new text is in y', { cause })).catch((e) => e);
	assert.equal(error.message, 'Its new text is in y');
	assert.equal(error.cause.code, 'ENOSPC');
});

const isPosix = process.platform !== 'win32';

test(
	'however many files hang, drafts are written, other files open, and nothing is left of it',
	{ skip: !isPosix && 'there is no such file on Windows' },
	async () => {
		const folder = await mkdtemp(join(tmpdir(), 'distill-'));
		const disk = createFarDisk(start, 300);
		const asked = { path: '' };
		const drafts = createDrafts(join(folder, 'drafts'), () => documents.draftsChanged());
		const documents = createDocuments(
			join(folder, 'documents.json'),
			{
				whichFile: async () => asked.path,
				whereToSave: async () => asked.path,
				mayReplace: async () => true,
				mayRisk: async () => true
			},
			{ drafts, files: disk, patience: 500 }
		);
		await documents.load();
		let id = '';
		for (let i = 0; i < 14; i++) {
			asked.path = join(folder, `p${i}.lean`);
			await writeFile(asked.path, `-- ${i}\n`);
			const opening = await documents.open();
			assert.ok(opening && 'id' in opening);
			id = opening.id;
			// Reading a pipe that nobody writes to hangs, as a drive of another computer does.
			await rm(asked.path);
			execFileSync('mkfifo', [asked.path]);
			await documents.look();
		}
		documents.hear({
			shown: id,
			waiting: [{ id, version: 1, source: '-- MY WORK\n', isSample: false }]
		});
		await drafts.settle();
		assert.equal(drafts.textOf(id), '-- MY WORK\n');
		const state = documents.stateOf(id);
		assert.equal(state?.label, 'File not reachable');
		assert.deepEqual(state?.notices[0], { kind: 'unreachable', isKept: true });

		asked.path = join(folder, 'healthy.lean');
		await writeFile(asked.path, 'healthy\n');
		const before = performance.now();
		const opening = await documents.open();
		assert.ok(opening && 'source' in opening && opening.source === 'healthy\n');
		assert.ok(performance.now() - before < 2000, 'It has waited for the others');

		disk.end();
		await new Promise((resolve) => setTimeout(resolve, 500));
		assert.ok(helpers.every(({ isOver }) => isOver));
	}
);

test('when every helper hangs, that is said', async () => {
	const none = () => ({ send() {}, listen() {}, kill() {} });
	const disk = createFarDisk(none, -1);
	const writes = Array.from({ length: 12 }, () => disk.write('x', 'y').catch((error) => error));
	await assert.rejects(disk.read('x'), NoAnswer);
	disk.end();
	assert.ok((await Promise.all(writes)).every((error) => error instanceof NoAnswer));
});
