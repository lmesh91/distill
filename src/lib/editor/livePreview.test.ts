import test from 'node:test';
import assert from 'node:assert/strict';
import { findMathSpans, unicodeToLatex } from './livePreview.ts';

test('findMathSpans isolates math formulas without swallowing English prose', () => {
	const line = '  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.';
	const spans = findMathSpans(line).map((s) => s.raw);
	assert.deepEqual(spans, ['C ⊆ A', 'x ∈ C', 'x ∈ A']);
});

test('findMathSpans handles set-builder notation and escapes braces in unicodeToLatex', () => {
	const line = '  Let x ∈ {y | y ∈ A}.';
	const spans = findMathSpans(line).map((s) => s.raw);
	assert.deepEqual(spans, ['x ∈ {y | y ∈ A}']);
	assert.equal(unicodeToLatex('x ∈ {y | y ∈ A}'), 'x \\in \\{y | y \\in A\\}');
});

test('findMathSpans handles set difference and empty set', () => {
	const line = '  Since x ∈ A \\ B, we have x ∈ A and x ∈ ∅.';
	const spans = findMathSpans(line).map((s) => s.raw);
	assert.deepEqual(spans, ['x ∈ A \\ B', 'x ∈ A', 'x ∈ ∅']);
	assert.equal(unicodeToLatex('x ∈ A \\ B'), 'x \\in A \\setminus B');
	assert.equal(unicodeToLatex('x ∈ ∅'), 'x \\in \\emptyset');
});

import { setActiveNotations, latexToUnicode } from './notationRegistry.ts';

test('dynamic notation registry renders new symbols and LaTeX templates without frontend changes', () => {
	setActiveNotations([
		{ declName: 'my_add', symbol: '⊞', latex: '#1 \\boxplus #2', fixity: 'infix', precedence: 65, isTemplate: true },
		{ declName: 'my_div', symbol: '⊘', latex: '\\frac{#1}{#2}', fixity: 'infix', precedence: 70, isTemplate: true },
		{ declName: 'compl', symbol: '', latex: '\\overline{#1}', fixity: 'prefix', precedence: 75, isTemplate: true },
		{ declName: 'sym_diff', symbol: '△', latex: '\\triangle', fixity: 'infix', precedence: 65, isTemplate: false }
	]);
	const spans = findMathSpans('We compute a ⊞ b and a ⊘ b and A △ B.').map((x) => x.raw);
	assert.deepEqual(spans, ['a ⊞ b', 'a ⊘ b', 'A △ B']);
	assert.equal(unicodeToLatex('a ⊞ b'), 'a \\boxplus b');
	assert.equal(unicodeToLatex('a ⊘ b'), '\\frac{a}{b}');
	assert.equal(unicodeToLatex('compl A'), '\\overline{A}');
	assert.equal(unicodeToLatex('A △ B'), 'A \\triangle B');
	assert.equal(latexToUnicode('A \\triangle B'), 'A △ B');
});
