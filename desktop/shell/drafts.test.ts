import assert from 'node:assert/strict';
import { mkdtemp, readdir, rename, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { createDrafts } from './drafts.ts';

const folder = await mkdtemp(join(tmpdir(), 'distill-drafts-'));
after(() => rm(folder, { recursive: true, force: true, maxRetries: 5 }));

async function setup(name: string) {
	const problems: (string | undefined)[] = [];
	const drafts = createDrafts(join(folder, name), (problem) => problems.push(problem));
	await drafts.load();
	return { drafts, problems };
}

test('what is kept is there the next time, and what is deleted is not', async () => {
	const { drafts } = await setup('kept');
	drafts.set('distill:a@1', 'one');
	drafts.set('distill:b@1', '{"ünïcode": "∩"}');
	drafts.set('distill:a@2', 'two');
	drafts.remove('distill:a@1');
	assert.deepEqual(await drafts.settle(), []);
	const again = await setup('kept');
	assert.deepEqual(Object.fromEntries(again.drafts.all()), {
		'distill:a@2': 'two',
		'distill:b@1': '{"ünïcode": "∩"}'
	});
	assert.equal((await readdir(join(folder, 'kept'))).length, 2);
});

test('when something cannot be written, that is said, and its older version stays', async () => {
	const { drafts, problems } = await setup('stuck');
	drafts.set('old', 'text');
	drafts.set('a@1', 'an hour of work');
	await drafts.settle();
	// A file in the place of the folder: nothing can be written there.
	const place = join(folder, 'stuck');
	await rename(place, `${place}-away`);
	await writeFile(place, '');
	drafts.set('a@2', 'an hour of work, and more');
	drafts.remove('a@1');
	assert.deepEqual(await drafts.settle(), ['a@2']);
	assert.deepEqual(problems, ['unavailable']);
	await rm(place);
	await rename(`${place}-away`, place);
	const meanwhile = await setup('stuck');
	assert.deepEqual(
		new Set(meanwhile.drafts.all().map(([, value]) => value)),
		new Set(['text', 'an hour of work'])
	);

	assert.deepEqual(await drafts.settle(), []);
	assert.deepEqual(problems, ['unavailable', undefined]);
	const later = await setup('stuck');
	assert.deepEqual(Object.fromEntries(later.drafts.all()), {
		old: 'text',
		'a@2': 'an hour of work, and more'
	});
});

test('a file that is damaged or half written does not take the others with it', async () => {
	const { drafts } = await setup('damaged');
	drafts.set('a', 'text');
	await drafts.settle();
	await writeFile(join(folder, 'damaged/x.json'), '{"key":');
	await writeFile(join(folder, 'damaged/.y.json.1234.new'), '{"key":');
	assert.deepEqual((await setup('damaged')).drafts.all(), [['a', 'text']]);
	assert.deepEqual(
		(await readdir(join(folder, 'damaged'))).filter((n) => n.endsWith('.new')),
		[]
	);
});

test('a draft that is too large is not taken for one that is kept, and holds up no other', async () => {
	const { drafts, problems } = await setup('large');
	drafts.set('a@1', 'short');
	await drafts.settle();
	drafts.set('a@2', 'x'.repeat(20_000_001));
	drafts.remove('a@1');
	drafts.set('b', 'text');
	assert.deepEqual(await drafts.settle(), ['a@2']);
	assert.deepEqual(problems, ['full']);
	assert.deepEqual(
		new Set((await setup('large')).drafts.all().map(([key]) => key)),
		new Set(['a@1', 'b'])
	);
	drafts.remove('a@2');
	assert.deepEqual(await drafts.settle(), []);
	assert.deepEqual(problems, ['full', undefined]);
});
