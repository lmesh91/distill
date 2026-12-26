import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { declarationAt, formFor, KINDS, reportAbout } from './report.ts';

const SOURCE = `import Distill.Course
open Distill Distill.English

-- My name is in this comment.
distill theorem first
  Let n be an integer. Then n = n.
proof
  This is clear.

-- Homework 3, for Professor X
distill theorem second
  Let n be an integer. Then n is evn.
proof
  This is clear.
`;
const problem = (line: number, message: string, severity = 1) => ({
	severity,
	message,
	range: { start: { line } }
});

test('a report has the theorem that it is about, and nothing else of the document', () => {
	const { text, said, kind } = reportAbout(SOURCE, [problem(11, "'evn' is not known here")], 0);
	assert.match(text, /^distill theorem second/);
	assert.doesNotMatch(text, /first|My name/);
	assert.equal(said, "'evn' is not known here");
	assert.equal(kind, 'A sentence is not read');
});

test('without a problem, it is about the theorem at the cursor', () => {
	const report = reportAbout(SOURCE, [], 7);
	assert.match(report.text, /^distill theorem first/);
	assert.doesNotMatch(report.text, /second|Homework/);
	assert.equal(report.kind, 'Something wrong is accepted');
});

test('above every theorem, it is about the first one, and without one it is empty', () => {
	assert.match(reportAbout(SOURCE, [], 0).text, /^distill theorem first/);
	assert.equal(reportAbout('import Distill\n\n-- My name\n', [], 2).text, '');
});

test('errors come before warnings, and the first one counts', () => {
	const report = reportAbout(
		SOURCE,
		[problem(5, 'a warning', 2), problem(13, 'the second'), problem(11, 'the first')],
		0
	);
	assert.equal(report.said, 'the first');
});

test('outside of a theorem, only the line counts', () => {
	assert.equal(declarationAt(SOURCE, 1), 'open Distill Distill.English');
	assert.equal(declarationAt('', 5), '');
});

test('the form gets every part, and a long proof is copied instead', () => {
	const report = reportAbout(SOURCE, [problem(11, 'No & yes = "maybe"')], 0);
	const url = new URL(formFor(report, 'abc')!);
	assert.equal(url.origin + url.pathname, 'https://github.com/lmesh91/distill/issues/new');
	assert.equal(url.searchParams.get('text'), report.text);
	assert.equal(url.searchParams.get('said'), 'No & yes = "maybe"');
	assert.equal(formFor({ ...report, text: 'x'.repeat(9000) }, 'abc'), null);
});

test('the form knows these parts and these choices', () => {
	const form = readFileSync('.github/ISSUE_TEMPLATE/sentence.yml', 'utf8');
	for (const id of ['text', 'kind', 'said', 'version'])
		assert.match(form, new RegExp(`id: ${id}\\n`));
	for (const kind of KINDS) assert.ok(form.includes(`- ${kind}\n`), kind);
});
