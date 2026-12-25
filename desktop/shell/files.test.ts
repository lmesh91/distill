import assert from 'node:assert/strict';
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { createFiles, type Questions } from './files.ts';

const folder = await mkdtemp(join(tmpdir(), 'distill-files-'));
after(() => rm(folder, { recursive: true, force: true }));

let number = 0;
/** Files as someone has them who answers `path` and `yes`, and what they were asked. */
function setup(
	path: string,
	{ yes = true, isConfined = false, memory = `memory-${++number}` } = {}
) {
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
		mayRun: say('run'),
		mayReplace: say('replace')
	};
	const files = createFiles(join(folder, memory), questions, async () => isConfined);
	return { files, asked, memory };
}

test('a file from someone else is only opened if the person agrees, and then not asked about again', async () => {
	const path = join(folder, 'a.lean');
	await writeFile(path, '#eval 1');
	const no = setup(path, { yes: false });
	assert.equal(await no.files.open(), undefined);
	const yes = setup(path, { memory: no.memory });
	const opened = await yes.files.open();
	assert.ok(opened && 'text' in opened && opened.text === '#eval 1' && opened.name === 'a.lean');
	const later = setup(path, { yes: false, memory: no.memory });
	assert.ok(await later.files.open());
	assert.deepEqual([no.asked, yes.asked, later.asked], [['run a.lean'], ['run a.lean'], []]);

	await writeFile(path, '#eval 2');
	assert.equal(await later.files.open(), undefined, 'other content is another file');
});

test('what was only opened in the sandbox is asked about when there is none', async () => {
	const path = join(folder, 'b.lean');
	await writeFile(path, '#eval 1');
	const confined = setup(path, { isConfined: true });
	const opened = await confined.files.open();
	assert.ok(opened && 'place' in opened);
	await confined.files.save('b.lean', '#eval 3', opened.place);
	assert.deepEqual(confined.asked, []);
	const later = setup(path, { yes: false, memory: confined.memory });
	assert.equal(await later.files.open(), undefined);
	assert.deepEqual(later.asked, ['run b.lean']);
});

test('the page can only write to files that the person has chosen', async () => {
	const path = join(folder, 'c.lean');
	const { files, asked, memory } = setup(path);
	const saved = await files.save('../../etc/c.lean', 'one', '/etc/passwd');
	assert.deepEqual(asked, ['where c.lean'], 'a path is not a place');
	assert.ok(saved && 'place' in saved && saved.place);
	await setup('nowhere', { memory }).files.save('c.lean', 'two', saved.place);
	assert.equal(await readFile(path, 'utf8'), 'two', 'the place is known after a restart');
});

test('changes of another program are not written over without a question', async () => {
	const path = join(folder, 'd.lean');
	const { files, asked } = setup(path, { yes: false });
	const saved = await files.save('d.lean', 'one');
	assert.ok(saved && 'place' in saved);
	await writeFile(path, 'from elsewhere');
	assert.equal(await files.save('d.lean', 'two', saved.place), undefined);
	assert.equal(await readFile(path, 'utf8'), 'from elsewhere');
	assert.deepEqual(asked, ['where d.lean', 'replace d.lean']);
	await rm(path);
	assert.ok(await files.save('d.lean', 'two', saved.place), 'a file that is gone is written again');
});

test('a file that would be damaged is not opened', async () => {
	const path = join(folder, 'e.lean');
	await writeFile(path, Buffer.from([0x66, 0xff, 0xfe]));
	const { files } = setup(path);
	assert.deepEqual(await files.open(), {
		problem: 'e.lean is not a text file that Distill can read.'
	});
	await writeFile(path, '\ufeffone\r\n');
	const opened = await files.open();
	assert.ok(opened && 'text' in opened && opened.text === '\ufeffone\r\n');
	const missing = setup(join(folder, 'missing.lean'));
	assert.deepEqual(await missing.files.open(), { problem: 'missing.lean could not be read.' });
});
