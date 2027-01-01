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
	assert.match(line, /Cannot read Error: EIO, ~\/x\.lean$/);
	try {
		JSON.parse('{"id":"x","text":Let n be');
	} catch (error) {
		log.add([error]);
	}
	assert.match(log.tail(1)[0], /SyntaxError: at /);
	assert.doesNotMatch(log.tail(1)[0], /Let n/);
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
		'Distill 0.1.0 (desktop abc)\nmacOS 25.1, arm64, 16 GB of memory\nSandbox for Lean: works\n\nWhat went wrong last:\n12:00 something'
	);
	assert.doesNotMatch(detailsOf(machine, []), /wrong/);
});

test('a file among the arguments is found, whatever else is there', () => {
	const find = (...values: string[]) => fileFrom(['/usr/bin/distill', ...values], '/work');
	assert.equal(find('/home/a/proof.lean'), '/home/a/proof.lean');
	assert.equal(find('--no-sandbox', 'b.lean'), '/work/b.lean');
	assert.equal(find(), undefined);
	assert.equal(find('--flag', '--inspect=1'), undefined);
	assert.equal(fileFrom(['electron', '/app', '--flag'], '/work', 2), undefined);
	assert.equal(fileFrom(['electron', '/app', 'a.lean'], '/work', 2), '/work/a.lean');
	assert.equal(find('file:///home/a/my%20proof%20%E2%88%A9.lean'), '/home/a/my proof ∩.lean');
	// Whoever opens it says that there is none.
	assert.equal(find('missing.lean'), '/work/missing.lean');
	assert.equal(find('--', '-dash.lean'), '/work/-dash.lean');
});
