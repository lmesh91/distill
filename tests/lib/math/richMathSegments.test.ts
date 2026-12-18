import assert from 'node:assert/strict';
import test from 'node:test';
import {
	cleanMathLiveLatex,
	extractTrailingMathTrigger,
	normalizeSegments,
	parseToSegments,
	serializeSegments
} from '../../../src/lib/math/richMathSegments.ts';

test('parseToSegments and serializeSegments round-trip mixed prose and multiple math spans', () => {
	const input = 'Let $x \\in A \\cap B$. Then $x \\in A$ and $x \\in B$.';
	const segs = parseToSegments(input);
	assert.equal(segs.length, 7);
	assert.deepEqual(
		segs.map((s) => [s.kind, s.value]),
		[
			['text', 'Let '],
			['math', 'x \\in A \\cap B'],
			['text', '. Then '],
			['math', 'x \\in A'],
			['text', ' and '],
			['math', 'x \\in B'],
			['text', '.']
		]
	);
	assert.equal(serializeSegments(segs), input);
});

test('normalizeSegments merges adjacent text segments and ensures text bookends', () => {
	const segs = normalizeSegments([
		{ id: 'm1', kind: 'math', value: 'A \\subseteq B' },
		{ id: 't1', kind: 'text', value: ' and ' },
		{ id: 't2', kind: 'text', value: 'more' },
		{ id: 'm2', kind: 'math', value: 'B \\subseteq C' }
	]);
	assert.deepEqual(
		segs.map((s) => [s.kind, s.value]),
		[
			['text', ''],
			['math', 'A \\subseteq B'],
			['text', ' and more'],
			['math', 'B \\subseteq C'],
			['text', '']
		]
	);
	assert.equal(segs[1].id, 'm1');
	assert.equal(segs[2].id, 't1');
	assert.equal(segs[3].id, 'm2');
});

test('extractTrailingMathTrigger pulls preceding variable into inline math field', () => {
	const res = extractTrailingMathTrigger('Let x \\in');
	assert.deepEqual(res, {
		textBefore: 'Let ',
		initialLatex: 'x \\in '
	});

	const resCap = extractTrailingMathTrigger('Consider A \\cap');
	assert.deepEqual(resCap, {
		textBefore: 'Consider ',
		initialLatex: 'A \\cap '
	});

	// Does not pull English article "a" into math
	const resArticle = extractTrailingMathTrigger('This is a \\subseteq');
	assert.deepEqual(resArticle, {
		textBefore: 'This is a ',
		initialLatex: '\\subseteq '
	});

	assert.equal(extractTrailingMathTrigger('Hello world'), null);
});

test('cleanMathLiveLatex strips placeholder and redundant left/right wrappers', () => {
	assert.equal(
		cleanMathLiveLatex('\\left(A \\cap B\\right) \\subseteq A\\placeholder{}'),
		'(A \\cap B) \\subseteq A'
	);
});

test('cleanMathLiveLatex normalizes primes, coloneq, and preserves nested fences uncorrupted', () => {
	assert.equal(cleanMathLiveLatex("A^{\\prime} \\subseteq A"), "A' \\subseteq A");
	assert.equal(cleanMathLiveLatex("B\\prime \\cap A^{\\prime\\prime}"), "B' \\cap A''");
	assert.equal(
		cleanMathLiveLatex("A \\setminus B \\coloneq \\{x \\mid x \\in A\\}"),
		"A \\setminus B := \\{x \\mid x \\in A\\}"
	);
	assert.equal(cleanMathLiveLatex('(A \\cup (B \\cap C))'), '(A \\cup (B \\cap C))');
	assert.equal(cleanMathLiveLatex('\\neg(x \\in A)'), '\\neg(x \\in A)');
	assert.equal(cleanMathLiveLatex('\\{x \\mid P(x)\\}'), '\\{x \\mid P(x)\\}');
});

test('parseToSegments and serializeSegments preserve nested parens, braces, and primes on round-trip', () => {
	const input =
		"If $A' \\subseteq A$ and $(A \\cup (B \\cap C)) = \\{x \\mid \\neg(x \\in A)\\}$, done.";
	const segs = parseToSegments(input);
	assert.equal(serializeSegments(segs), input);
});

test('cleanMathLiveLatex preserves spacing between LaTeX commands and \\mathrm/\\text', () => {
	assert.equal(cleanMathLiveLatex('\\{x\\mid\\mathrm{False}\\}'), '\\{x\\mid \\mathrm{False}\\}');
	assert.equal(cleanMathLiveLatex('\\{x\\mid\\mathrm{True}\\}'), '\\{x\\mid \\mathrm{True}\\}');
	assert.equal(cleanMathLiveLatex('x\\in B\\to\\mathrm{False}'), 'x\\in B\\to \\mathrm{False}');
	assert.equal(cleanMathLiveLatex('\\{x\\mid\\text{False}\\}'), '\\{x\\mid \\text{False}\\}');
});
