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
