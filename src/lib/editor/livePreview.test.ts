import test from 'node:test';
import assert from 'node:assert/strict';
import { findMathSpans, unicodeToLatex } from './livePreview.ts';
import {
	setActiveNotations,
	setActiveMathSpans,
	getMathSpansForLine,
	latexToUnicode
} from './notationRegistry.ts';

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

test('getMathSpansForLine prefers Lean-provided mathSpans and LaTeX over fallback', () => {
	const line = '  Then a ⊞ (b ⊞ c) = (a ⊞ b) ⊞ c.';
	const idx = line.indexOf('a ⊞ (b ⊞ c) = (a ⊞ b) ⊞ c');
	setActiveMathSpans([
		{
			startLine: 5,
			startCol: idx,
			endLine: 5,
			endCol: idx + 'a ⊞ (b ⊞ c) = (a ⊞ b) ⊞ c'.length,
			raw: 'a ⊞ (b ⊞ c) = (a ⊞ b) ⊞ c',
			latex: 'a \\boxplus (b \\boxplus c) = (a \\boxplus b) \\boxplus c'
		}
	]);
	const spans = getMathSpansForLine(5, line);
	assert.equal(spans.length, 1);
	assert.equal(spans[0].raw, 'a ⊞ (b ⊞ c) = (a ⊞ b) ⊞ c');
	assert.equal(spans[0].latex, 'a \\boxplus (b \\boxplus c) = (a \\boxplus b) \\boxplus c');

	// Stale span (line edited so raw no longer matches) falls back cleanly instead of misaligning
	const editedSpans = getMathSpansForLine(5, '  This is a well-known non-empty fact.');
	assert.deepEqual(editedSpans, []);
	setActiveMathSpans([]);
});

test('simple registry symbol mapping and latexToUnicode preserve $-safety and LaTeX commands', () => {
	setActiveNotations([
		{ declName: 'Membership.mem', symbol: '∈', latex: '\\in', fixity: 'infix', precedence: 50 },
		{ declName: 'Inter.inter', symbol: '∩', latex: '\\cap', fixity: 'infix', precedence: 70 },
		{ declName: 'sym_diff', symbol: '△', latex: '\\triangle', fixity: 'infix', precedence: 65 }
	]);
	assert.equal(unicodeToLatex('A △ B'), 'A \\triangle B');
	assert.equal(latexToUnicode('A \\triangle B'), 'A △ B');
	assert.equal(
		unicodeToLatex('a ‡ b', [{ declName: 'd', symbol: '‡', latex: '$$', fixity: 'infix', precedence: 50 }]),
		'a $$ b'
	);
	assert.equal(
		unicodeToLatex('a ∈ b ∩ c', [
			{ declName: 'Membership.mem', symbol: '∈', latex: '\\in', fixity: 'infix', precedence: 50 },
			{ declName: 'Inter.inter', symbol: '∩', latex: '\\cap', fixity: 'infix', precedence: 70 },
			{ declName: 'c_sym', symbol: 'c', latex: '\\mathbb{C}', fixity: 'constant', precedence: 100 }
		]),
		'a \\in b \\cap \\mathbb{C}'
	);
	assert.equal(
		latexToUnicode('a \\dollar b', [{ declName: 'dollar', symbol: '$&', latex: '\\dollar', fixity: 'infix', precedence: 50 }]),
		'a $& b'
	);
	assert.equal(
		latexToUnicode('a \\; b', [{ declName: 'sp', symbol: '·', latex: '\\;', fixity: 'infix', precedence: 50 }]),
		'a · b'
	);
});
