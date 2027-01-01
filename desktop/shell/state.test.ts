import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
	isFileChanged,
	isInFile,
	isSafe,
	labelOf,
	needsDraft,
	toShow,
	type Document,
	type Now
} from './state.ts';

const known = { content: '#known', source: 'known' };
const newer = { content: '#newer', source: 'newer' };
const inFile = (text: string, now: Now | undefined, draft?: string): Document => ({
	text,
	isSample: false,
	draft,
	file: { content: known.content, now }
});
const alone = (text: string, draft?: string, isSample = false): Document => ({
	text,
	isSample,
	draft
});

test('what is said of a document, and whether it can be lost', () => {
	const table: [
		string,
		Document,
		label: string | undefined,
		whenStuck: string | undefined,
		boolean
	][] = [
		['an example', alone('sample', undefined, true), undefined, undefined, true],
		['nothing written yet', alone(' \n'), 'Draft', 'Draft', true],
		['a draft', alone('words', 'words'), 'Draft', 'Draft', true],
		['a draft that is behind', alone('words, and more', 'words'), 'Draft', 'Not saved', false],
		['a draft that is not there', alone('words'), 'Draft', 'Not saved', false],
		['a draft with everything deleted', alone('', 'words'), 'Draft', 'Not saved', false],
		['a file as it is', inFile('known', known, 'known'), 'Saved', 'Saved', true],
		['a file without a draft', inFile('known', known), 'Saved', 'Saved', true],
		['a changed file', inFile('mine', known, 'mine'), 'Edited', 'Edited', true],
		['a changed file, not kept', inFile('mine', known, 'known'), 'Edited', 'Edited', false],
		['an emptied file', inFile('', known, ''), 'Edited', 'Edited', true],
		['an emptied file, not kept', inFile('', known), 'Edited', 'Edited', false],
		['written by others', inFile('known', newer, 'known'), 'File changed', 'File changed', true],
		['by both', inFile('mine', newer, 'mine'), 'File changed', 'File changed', true],
		['by both the same', inFile('newer', newer, 'newer'), 'Saved', 'Saved', true],
		['a file that is gone', inFile('known', 'missing', 'known'), 'Not saved', 'Not saved', true],
		['gone, not kept', inFile('known', 'missing'), 'Not saved', 'Not saved', false],
		['a file nobody can look at', inFile('known', undefined), undefined, undefined, false]
	];
	for (const [what, document, label, whenStuck, safe] of table) {
		assert.equal(labelOf(document, false), label, what);
		assert.equal(labelOf(document, true), whenStuck, `${what}, and drafts cannot be written`);
		assert.equal(isSafe(document), safe, what);
	}
	// An example in a file is a file like others.
	assert.equal(labelOf({ ...inFile('known', known), isSample: true }, false), 'Saved');
	assert.equal(needsDraft({ ...inFile('known', known), isSample: true }), true);
});

test('what a start shows', () => {
	assert.equal(toShow(inFile('known', known), true), 'text');
	assert.equal(toShow(inFile('mine', known), false), 'text');
	assert.equal(toShow(inFile('known', newer), true), 'file');
	assert.equal(toShow(inFile('mine', newer), false), 'text');
	assert.equal(toShow(inFile('known', 'missing'), true), 'text');
	assert.equal(toShow(alone('words'), false), 'text');
});

test('a file is not called changed because it has the same text in another form', () => {
	const document = inFile('known', { content: '#with other line ends', source: 'known' });
	assert.equal(isInFile(document), true);
	assert.equal(isFileChanged(document), false);
});
