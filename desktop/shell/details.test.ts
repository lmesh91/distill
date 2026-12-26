import assert from 'node:assert/strict';
import { mkdtemp, stat } from 'node:fs/promises';
import { homedir, tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { createLog, detailsOf } from './details.ts';
import { fileFrom } from './arguments.ts';

test('the log keeps what went wrong, without the name of the person, and does not grow for ever', async () => {
	const path = join(await mkdtemp(join(tmpdir(), 'distill-')), 'log.txt');
	const log = createLog(path);
	assert.deepEqual(log.tail(5), []);
	log.add(['Cannot read', Object.assign(new Error(`EIO, ${homedir()}/x.lean`), { code: 'EIO' })]);
	const [line] = log.tail(5);
	assert.match(line, /Cannot read Error: EIO, ~\/x\.lean \(EIO\)$/);
	for (let i = 0; i < 400; i++) log.add(['x'.repeat(1900)]);
	assert.ok((await stat(path)).size < 210_000);
	assert.equal(log.tail(3).length, 3);
});

test('the details say which Distill this is, and what went wrong', () => {
	const machine = {
		version: '0.1.0',
		build: 'desktop abc',
		platform: 'darwin',
		release: '25.1',
		arch: 'arm64',
		memory: 16 * 1024 ** 3,
		protection: 'sandbox'
	};
	assert.equal(
		detailsOf(machine, ['12:00 something']),
		'Distill 0.1.0 (desktop abc)\nmacOS 25.1, arm64, 16 GB of memory\nSandbox for Lean: sandbox\n\nWhat went wrong last:\n12:00 something'
	);
	assert.doesNotMatch(detailsOf(machine, []), /wrong/);
});

test('a file among the arguments is found, whatever else is there', () => {
	const exists = (path: string) => ['/home/a/proof.lean', '/work/b.lean', '/app'].includes(path);
	const find = (...values: string[]) => fileFrom(values, '/work', exists);
	assert.equal(find('/usr/bin/distill', '/home/a/proof.lean'), '/home/a/proof.lean');
	assert.equal(find('/usr/bin/distill', '--no-sandbox', 'b.lean'), '/work/b.lean');
	assert.equal(find('/usr/bin/distill'), undefined);
	assert.equal(find('/usr/bin/distill', '--inspect=1', 'missing.lean'), undefined);
	assert.equal(find('electron', '.', '--flag'), undefined);
});
