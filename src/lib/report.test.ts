import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { declarationsOf } from './document/declarations.ts';
import type { BlockDocument, DeclBlock } from './document/types.ts';
import { formFor, KINDS, reportAbout, withMore, type Lines } from './report.ts';

/** What a report about a problem at this line begins with */
const declarationAt = (source: string, line: number, read: Lines[]) =>
	reportAbout(source, [problem(line, 'x')], 0, '', read).text;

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
			'distill theorem t\nThen 1 = 1.\nproof\n  -- a remark\nClearly.\n/- Bob,\n/- homework -/ 3 -/\n\ndef x := 1',
			4,
			8,
			'distill theorem t\nThen 1 = 1.\nproof\n  -- a remark\nClearly.'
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

test('with an indented command below it, what Lean has read as one theorem is cut', () => {
	const cases: [source: string, line: number, wanted: string][] = [
		[
			'  theorem mine : 1 = 2 := by\n    rfl\n\n  open Nat\n  variable (secret : Nat)\n',
			0,
			'  theorem mine : 1 = 2 := by\n    rfl'
		],
		[
			'theorem mine : 1 = 2 := rfl\n\n  -- Bob notes\n  #eval "secret"',
			0,
			'theorem mine : 1 = 2 := rfl'
		],
		[
			'theorem mine : 1 = 1 := by\n  rfl\n\n  theorem other : 2 = 2 := rfl',
			0,
			'theorem mine : 1 = 1 := by\n  rfl'
		],
		[
			'theorem mine : 1 = 1 := by\n  rfl\n\n  theorem other : 2 = 2 := rfl',
			3,
			'  theorem other : 2 = 2 := rfl'
		],
		[
			'theorem mine : 1 = 1 := by\n  rfl\n\n  -- Bob\n  open Nat\n  variable (secret : Nat)',
			0,
			'theorem mine : 1 = 1 := by\n  rfl'
		],
		[
			'/-- For Bob:\nopen sets -/\n-- homework 3\n@[simp]\ntheorem mine : 1 = 1 := by\n  rfl',
			0,
			'@[simp]\ntheorem mine : 1 = 1 := by\n  rfl'
		],
		['/-- Bob -/\ntheorem mine : 1 = 1 := by\n  rfl', 2, 'theorem mine : 1 = 1 := by\n  rfl'],
		// Of a proof with an empty line, only the part with the problem is certain.
		[
			'theorem mine : 1 = 1 := by\n  have h := 1\n\n  -- Bob\n  open Nat in\n  rfl',
			5,
			'  open Nat in\n  rfl'
		]
	];
	for (const [source, line, wanted] of cases)
		assert.equal(
			declarationAt(source, line, [{ start: 0, end: source.split('\n').length }]),
			wanted
		);
});

test('what Lean has not read yet is not replaced by the theorem beside it', () => {
	const source = 'theorem other : 1 = 1 := by\n  rfl\n\ntheorem mine : 2 = 2 := by\n  rfl\n';
	const about = (line: number, read = [{ start: 0, end: 3 }]) =>
		reportAbout(source, [], line, 'Checking…', read).text;
	assert.equal(about(4), 'theorem mine : 2 = 2 := by\n  rfl');
	assert.equal(about(1), 'theorem other : 1 = 1 := by\n  rfl');
	// Lean has not started.
	assert.equal(about(4, []), 'theorem mine : 2 = 2 := by\n  rfl');
	// Below a theorem, the cursor stands after its last line.
	assert.equal(about(2, []), 'theorem other : 1 = 1 := by\n  rfl');
	assert.equal(about(5, []), 'theorem mine : 2 = 2 := by\n  rfl');
});

test('without Lean, a theorem ends at the margin', () => {
	const mine = 'theorem mine 1 = 2 := by\n  rfl';
	for (const next of [
		'/-- Bob: other homework -/\ntheorem o : 1 = 1 := rfl',
		'/-- Bob:\nother homework -/\ntheorem o : 1 = 1 := rfl',
		'export Nat (succ)',
		'simproc secret',
		'my_own_command Bob',
		'end'
	]) {
		assert.equal(declarationAt(`${mine}\n${next}`, 0, []), mine);
		assert.equal(
			declarationAt(`theorem a : 1 = 1 := rfl\n${next}`, 0, []),
			'theorem a : 1 = 1 := rfl'
		);
	}
	// An error at the end of the document is about what is above it.
	assert.equal(declarationAt(`${mine}\n-- Bob\n`, 3, []), mine);
});

test('what is wrong above "proof" is a sentence that is not read', () => {
	const about = (line: number) =>
		reportAbout(SOURCE, [problem(line, "where does 'g' go?")], 0, 'Needs fix', READ);
	assert.equal(about(11).kind, 'A sentence is not read');
	assert.equal(about(13).kind, 'A step that is fine is not accepted');
});

test('a sentence or a field is no command, whatever word it begins with', () => {
	const words = [
		'distill theorem mine\n  Suppose that U and V are\n  open sets in X. Then U is closed.\nproof\n  Take an\n  example of this.\n  Bad.',
		'distill theorem mine\nWe look at the\nopen sets and more.\nproof\n- First.\n- Second.',
		'structure P where\n  /-- the x -/\n  x : Nat\n  /-- the y,\n  open to all -/\n  y : Nt\n  private z : Nat\nderiving Repr, DecidableEq',
		'inductive Col\n  /-- red -/\n  | red\n  /-- blue -/\n  | blue : Cl',
		'theorem mine : 1 = 1 := by\n  -- so\n  open Nat in\n  set_option pp.all true in\n  rfl'
	];
	const other = 'theorem other : 1 = 1 := rfl';
	for (const mine of words) {
		const { length } = mine.split('\n');
		for (const read of [[], [{ start: 0, end: length + 1 }]])
			for (let line = 0; line < length; line++)
				if (!/^\s*(?:\/?--|open to)/.test(mine.split('\n')[line])) {
					const text = declarationAt(`${mine}\n\n${other}`, line, read);
					if (read.length > 0) assert.equal(text, mine, `${line}: ${mine}`);
					// Of what Lean has not read, only some lines are certain. The line that this is about is one of them.
					assert.ok(
						mine.includes(text) && text.includes(mine.split('\n')[line]),
						`${line}: ${text}`
					);
				}
	}
	// At the margin below an indented line, this could be anybody's own command if Lean has not read it.
	const mixed = 'distill theorem mine\n  We look at the\nopen sets and more.\nproof\n  Bad.';
	assert.equal(declarationAt(mixed, 0, [{ start: 0, end: 5 }]), mixed);
	assert.equal(declarationAt(mixed, 0, []), 'distill theorem mine\n  We look at the');
	for (const next of [
		'private structure Secret where\n    x : Nat',
		'private abbrev s := 1',
		'instance : A B := c',
		'open Nat',
		'section',
		'variable {s : Nat}'
	])
		assert.equal(
			declarationAt(`theorem mine : 1 = 2 := by\n  rfl\n\n  ${next}`, 0, [{ start: 0, end: 5 }]),
			'theorem mine : 1 = 2 := by\n  rfl'
		);
});

test('whatever comes below a theorem, a report does not begin with it', () => {
	const mine = 'theorem mine : 1 = 2 := by\n  rfl';
	const others = [
		'structure Secret extends Inhabited Nat',
		'variable\n    (secret : Nat)',
		'local attribute [simp] secret',
		'private theorem secret p',
		'lemma secret n = n',
		'conjecture secret : p',
		'Bob secret homework',
		'- Bob secret',
		'| Bob | secret |',
		'/-- Bob\n  secret -/ theorem o : 1 = 1 := rfl',
		'/-- Bob secret -/\n  -- note\n  theorem o : 1 = 1 := rfl'
	];
	for (const other of others)
		for (const margin of ['  ', '']) {
			const source = `${mine}\n\n${margin}${other}`;
			for (const read of [[], [{ start: 0, end: source.split('\n').length }]])
				assert.equal(declarationAt(source, 0, read), mine, other);
			// Nor with what comes above it, if Lean cannot read it.
			for (const broken of ['theorem mine n = m', 'conjecture mine : p'])
				assert.equal(
					declarationAt(
						`section\n${margin}theorem secret : 1 = 1 := by\n${margin}  rfl\n\n${margin}${broken}\nend`,
						4,
						[]
					),
					`${margin}${broken}`
				);
		}
});

test('a report about a theorem in words does not begin with what is below it either', () => {
	const mine =
		'distill theorem mine\n  Let n be an integer. Then n = n.\nproof\n  Clearly, n = n + 1.';
	for (const other of [
		'\n  /-- Bob\n  secret -/ theorem o : 1 = 1 := rfl',
		'\n  /-- Bob secret -/\n  example : 1 = 1 := rfl',
		'\n  open Nat in\n  theorem secret : 1 = 1 := rfl',
		'\n  -- Bob secret\n  #eval 1',
		'  theorem secret : 1 = 1 := rfl',
		'  #eval "secret"',
		'\n  -- Bob\n  Bob notes',
		'\n  conjecture secret : p'
	]) {
		const source = `${mine}\n${other}`;
		const read = [{ start: 0, end: source.split('\n').length }];
		for (let line = 0; line < 4; line++)
			assert.equal(declarationAt(source, line, read), mine, other);
	}
	// With an empty line between, Lean can have taken two theorems for one.
	const two = 'theorem secret : 1 = 1 := rfl\n\n  theorm mine : 1 = 2 := rfl';
	assert.equal(declarationAt(two, 2, [{ start: 0, end: 3 }]), '  theorm mine : 1 = 2 := rfl');
});

test('a problem at what stands above a theorem is about that theorem', () => {
	const source =
		'theorem secret : 1 = 1 := by\n  rfl\n\n/-- Bob -/\n-- note\ninstance : Nat := by\n  bad\n';
	const mine = 'instance : Nat := by\n  bad';
	for (const read of [
		[],
		[
			{ start: 0, end: 3 },
			{ start: 3, end: 7 }
		]
	])
		for (const line of [3, 4, 5, 6, 7])
			assert.equal(declarationAt(source, line, read), mine, `${line}`);
});

test('a comment at the end of a theorem is not about the next one', () => {
	const other = 'theorem secret : 1 = 1 := by\n  rfl';
	for (const [mine, wanted] of [
		['theorem mine : 1 = 1 := by\n  rfl\n  -- todo', 'theorem mine : 1 = 1 := by\n  rfl'],
		['theorem mine : 1 = 1 := by\n  rfl\n  /- a\n  b -/', 'theorem mine : 1 = 1 := by\n  rfl'],
		[
			'distill theorem mine\n  Then 1 = 1.\nproof\n  Clearly.\n  -- todo',
			'distill theorem mine\n  Then 1 = 1.\nproof\n  Clearly.'
		]
	]) {
		const end = mine.split('\n').length;
		for (const read of [[], [{ start: 0, end }]]) {
			assert.equal(declarationAt(`${mine}\n\n${other}`, end - 1, read), wanted);
			assert.equal(reportAbout(`${mine}\n\n${other}`, [], end - 1, '', read).text, wanted);
		}
	}
	assert.equal(declarationAt(`theorem a : p := q\n\n/-- d -/\n\n${other}`, 2, []), other);
	assert.equal(
		declarationAt(`theorem a : p := by\n  rfl\n  open Nat in theorem secret : p := q`, 0, []),
		'theorem a : p := by\n  rfl'
	);
});

test('the person can add the lines around it', () => {
	const source = 'theorem a : p := by\n  one\n\n  two\n\n\ntheorem b : q := r';
	let report = reportAbout(source, [problem(3, 'x')], 0, '', []);
	assert.equal(report.text, '  two');
	report = withMore(report, 'above');
	assert.equal(report.text, '  one\n\n  two');
	report = withMore(report, 'above');
	assert.equal(report.text, 'theorem a : p := by\n  one\n\n  two');
	assert.equal(withMore(report, 'above'), report);
	report = withMore(report, 'below');
	assert.equal(report.text, source);
	assert.equal(withMore(report, 'below'), report);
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
