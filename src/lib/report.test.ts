import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import type { BlockDocument, DeclBlock } from './document/types.ts';
import { declarationAt, declarationsOf, formFor, KINDS, reportAbout } from './report.ts';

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
/** What Lean has read in it */
const READ = [
	{ start: 4, end: 9 },
	{ start: 10, end: 14 }
];
const problem = (line: number, message: string, severity = 1) => ({
	severity,
	message,
	range: { start: { line } }
});

test('a report has the theorem that it is about, and nothing else of the document', () => {
	const { text, said, kind } = reportAbout(
		SOURCE,
		[problem(11, "'evn' is not known here")],
		0,
		'Needs fix',
		READ
	);
	assert.match(text, /^distill theorem second/);
	assert.doesNotMatch(text, /first|My name/);
	assert.equal(said, "'evn' is not known here");
	assert.equal(kind, 'A sentence is not read');
});

test('without a problem, it is about the theorem at the cursor', () => {
	const report = reportAbout(SOURCE, [], 7, 'Verified', READ);
	assert.match(report.text, /^distill theorem first/);
	assert.doesNotMatch(report.text, /second|Homework/);
	assert.equal(report.kind, 'Something wrong is accepted');
});

test('above every theorem, it is about the first one, and without one it is empty', () => {
	assert.match(reportAbout(SOURCE, [], 0, 'Verified', READ).text, /^distill theorem first/);
	assert.equal(reportAbout('import Distill\n\n-- My name\n', [], 2, 'Verified', []).text, '');
});

test('what Lean has not checked is not said to be verified', () => {
	const report = reportAbout(SOURCE, [], 0, 'Connecting…', READ);
	assert.equal(report.said, 'Connecting…');
	assert.notEqual(report.kind, 'Something wrong is accepted');
	// What a program prints is no problem.
	assert.equal(reportAbout(SOURCE, [problem(5, '42', 3)], 0, 'Verified', READ).said, 'Verified');
});

test('a report has all of a theorem that Lean has read, without the comments below it', () => {
	const cases: [source: string, line: number, end: number, wanted: string][] = [
		[
			'distill theorem t\nLet n be an integer.\nThen n = n.\nproof\nThis is clear.\n\n  -- my name is Bob\n',
			4,
			7,
			'distill theorem t\nLet n be an integer.\nThen n = n.\nproof\nThis is clear.'
		],
		[
			'distill theorem t\nThen 1 = 1.\nproof\n-- a remark\nClearly.\n/- Bob,\n/- homework -/ 3 -/\n\ndef x := 1',
			4,
			8,
			'distill theorem t\nThen 1 = 1.\nproof\n-- a remark\nClearly.'
		]
	];
	for (const [source, line, end, wanted] of cases)
		assert.equal(declarationAt(source, line, [{ start: 0, end }]), wanted);
	const doc: BlockDocument = {
		structuredFromLean: true,
		blocks: [
			{ id: 'p', kind: 'prelude', rawLines: ['import Distill', ''] },
			{
				...{ id: 'd', kind: 'declaration', steps: [] },
				rawHeaderLines: ['theorem a : 1 = 1 := rfl']
			} as unknown as DeclBlock
		]
	};
	assert.deepEqual(
		declarationsOf(doc).map(({ start, end }) => [start, end]),
		[[2, 3]]
	);
	assert.deepEqual(declarationsOf({ ...doc, structuredFromLean: false }), []);
});

test('of what Lean has not read, a report takes too little rather than too much', () => {
	const first = 'theorem first : True := by trivial';
	for (const other of [
		'theorem second : True := by trivial',
		'  theorem second : True := by trivial',
		'/- another assignment\n  /- notes -/\n  unrelated text\n-/',
		'-- notes\n  distill theorem other exercise\n    Then True.\n  proof\n    This is obvious.'
	])
		for (const between of ['\n', '\n\n']) {
			assert.equal(declarationAt(first + between + other, 0, []), first);
			assert.doesNotMatch(declarationAt(other + between + first, 99, []), /notes|second|other/);
		}
	const cases: [source: string, line: number, wanted: string][] = [
		['@[simp]\ntheorem a : 1 = 1 := rfl\n', 0, '@[simp]\ntheorem a : 1 = 1 := rfl'],
		['@[simp]\ntheorem a : 1 = 1 := rfl\n', 1, '@[simp]\ntheorem a : 1 = 1 := rfl'],
		['theorem a : 1 = 1 := rfl\n\naxiom b : False\n', 2, 'axiom b : False'],
		['theorem a : 1 = 1 := rfl\n#eval 1 +\n', 1, '#eval 1 +'],
		[
			'-- Bob\n  distill theorem t\n  Then 1 is evn.\nproof\n  Clearly.\n-- Bob',
			2,
			'  distill theorem t\n  Then 1 is evn.\nproof\n  Clearly.'
		]
	];
	for (const [source, line, wanted] of cases) assert.equal(declarationAt(source, line, []), wanted);
});

test('errors come before warnings, and the first one counts', () => {
	const report = reportAbout(
		SOURCE,
		[problem(5, 'a warning', 2), problem(13, 'the second'), problem(11, 'the first')],
		0,
		'Needs fix',
		READ
	);
	assert.equal(report.said, 'the first');
});

test('outside of a theorem, only the line counts', () => {
	assert.equal(declarationAt(SOURCE, 1, READ), 'open Distill Distill.English');
	assert.equal(declarationAt('', 5, []), '');
});

test('the form gets every part, and a long proof is copied instead', () => {
	const report = reportAbout(SOURCE, [problem(11, 'No & yes = "maybe"')], 0, 'Needs fix', READ);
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
