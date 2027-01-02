import assert from 'node:assert/strict';
import { test } from 'node:test';
import { headerOf, withEngine } from './header.ts';
import { isCode, OUTSIDE, tokensOf } from './tokens.ts';

/** Lean 4.36 reads each of these as it stands here. */
const CASES: [text: string, code: string[]][] = [
	['#guard/- why -/ 1 = 1', ['#', 'guard', '1', '=', '1']],
	['a/- /- b -/ c -/d', ['a', 'd']],
	['/--/ a -/ b', ['b']],
	['x -- "\n"y"', ['x', '"y"']],
	['"a -- /- b" c', ['"a -- /- b"', 'c']],
	['"\\"" x', ['"\\""', 'x']],
	['r"\\" x', ['r"\\"', 'x']],
	['r#"a" -- "# x', ['r#"a" -- "#', 'x']],
	['r##"a"# b"## x', ['r##"a"# b"##', 'x']],
	["'\"' x", ["'\"'", 'x']],
	["'\\'' x", ["'\\''", 'x']],
	["h' x'' 'a'", ["h'", "x''", "'a'"]],
	['«a -- b».c x', ['«a -- b».c', 'x']],
	['f.1.2 α₁ ϕ', ['f', '.', '1.2', 'α₁', 'ϕ']]
];

test('a text is cut as Lean cuts it', () => {
	for (const [text, code] of CASES) {
		const { tokens, inside } = tokensOf(text);
		assert.deepEqual(
			tokens.filter(isCode).map((t) => t.text),
			code,
			text
		);
		assert.equal(tokens.map((t) => t.text).join(''), text);
		assert.deepEqual(inside, OUTSIDE);
	}
});

test('line by line is the same as at once', () => {
	const texts = [
		...CASES.map(([text]) => text),
		'a /- b\n/- c\n-/ d\n-/ e',
		'a "b\n-- c\n" d',
		'r#"a\n"\n"# b',
		'/-- a\nb -/ c',
		'/- a\n"b'
	];
	for (const text of texts) {
		let inside = OUTSIDE;
		const code: string[] = [];
		for (const line of text.split('\n')) {
			const read = tokensOf(line, inside);
			code.push(...read.tokens.filter((t) => isCode(t) && t.kind !== 'string').map((t) => t.text));
			inside = read.inside;
		}
		const all = tokensOf(text);
		assert.deepEqual(
			code,
			all.tokens.filter((t) => isCode(t) && t.kind !== 'string').map((t) => t.text),
			text
		);
		assert.deepEqual(inside, all.inside, text);
	}
});

test('the header of a file', () => {
	const importsOf = (text: string) => headerOf(text).imports;
	assert.deepEqual(
		importsOf('import/- a -/A.B --c\npublic meta import all C\nimport «D e»\nopen X'),
		['A.B', 'C', '«D e»']
	);
	assert.deepEqual(importsOf('-- import A\n/- import B -/\nimport C'), ['C']);
	assert.deepEqual(headerOf('module\n\nimport A /- a\nb -/ /- c\n-/\ntheorem x'), {
		start: 1,
		end: 5,
		imports: ['A'],
		importsEnd: 16,
		isModule: true,
		code: 5,
		hasRoom: true
	});
	assert.deepEqual(headerOf('public theorem x'), {
		start: 0,
		end: 0,
		imports: [],
		importsEnd: 0,
		isModule: false,
		code: 0,
		hasRoom: true
	});
	assert.deepEqual(headerOf('import A\n\n/- a -/\n#eval 1'), {
		start: 0,
		end: 1,
		imports: ['A'],
		importsEnd: 8,
		isModule: false,
		code: 3,
		hasRoom: true
	});
});

test('a file that does not import Distill can be read, and nothing in it moves', () => {
	assert.equal(
		withEngine('import A\nimport B -- why\n\ntheorem x'),
		'import A\nimport B import Distill.Engine -- why\n\ntheorem x'
	);
	assert.equal(
		withEngine('/- import A -/\nimport Distill.Library.Sets\n'),
		'/- import A -/\nimport Distill.Library.Sets import Distill.Engine\n'
	);
	// It is there already, there is nothing to put it behind, or a module could not import it.
	for (const text of [
		'import Distill\ntheorem x',
		'import Mathlib\nimport Distill.Course\ntheorem x',
		'import Mathlib\nimport Distill.Engine',
		'theorem x',
		'-- import A',
		'module\nimport A\ntheorem x'
	])
		assert.equal(withEngine(text), text);
});
