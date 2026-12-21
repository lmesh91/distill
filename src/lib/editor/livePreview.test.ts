import test from 'node:test';
import assert from 'node:assert/strict';
import { findMathSpans, unicodeToLatex } from './livePreview.ts';
import {
	setActiveNotations,
	setActiveMathSpans,
	getMathSpansForLine,
	latexToUnicode
} from '../math/notationRegistry.ts';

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
	const spans = getMathSpansForLine(6, line);
	assert.equal(spans.length, 1);
	assert.equal(spans[0].raw, 'a ⊞ (b ⊞ c) = (a ⊞ b) ⊞ c');
	assert.equal(spans[0].latex, 'a \\boxplus (b \\boxplus c) = (a \\boxplus b) \\boxplus c');

	// Stale span (line edited so raw no longer matches) falls back cleanly instead of misaligning
	const editedSpans = getMathSpansForLine(6, '  This is a well-known non-empty fact.');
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
		unicodeToLatex('a ‡ b', [
			{ declName: 'd', symbol: '‡', latex: '$$', fixity: 'infix', precedence: 50 }
		]),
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
		latexToUnicode('a \\dollar b', [
			{ declName: 'dollar', symbol: '$&', latex: '\\dollar', fixity: 'infix', precedence: 50 }
		]),
		'a $& b'
	);
	assert.equal(
		latexToUnicode('a \\; b', [
			{ declName: 'sp', symbol: '·', latex: '\\;', fixity: 'infix', precedence: 50 }
		]),
		'a · b'
	);
});

test('getMathSpansForLine enforces 1-based line lookup for 0-based Lean MathSpan.startLine', () => {
	const line = '  Then a ⊞ b = b ⊞ a.';
	const raw = 'a ⊞ b = b ⊞ a';
	const idx = line.indexOf(raw);
	setActiveMathSpans([
		{
			startLine: 0,
			startCol: idx,
			endLine: 0,
			endCol: idx + raw.length,
			raw,
			latex: 'a \\boxplus b = b \\boxplus a'
		}
	]);
	assert.equal(
		getMathSpansForLine(0, line).length,
		0,
		'0-based lookup must not match Lean startLine=0'
	);
	const hit = getMathSpansForLine(1, line);
	assert.equal(hit.length, 1, '1-based lookup line=1 must match Lean startLine=0');
	assert.equal(hit[0].latex, 'a \\boxplus b = b \\boxplus a');
	setActiveMathSpans([]);
});

test('livePreview falls back to local notation math spans while typing an unfinished sentence', () => {
	const line = '  Because C ⊆ A and x ∈ C, we have ';
	const spans = getMathSpansForLine(1, line);
	assert.ok(
		spans.some((sp) => sp.raw.includes('C ⊆ A')),
		`expected C ⊆ A span, got ${JSON.stringify(spans)}`
	);
	assert.ok(
		spans.some((sp) => sp.raw.includes('x ∈ C')),
		`expected x ∈ C span, got ${JSON.stringify(spans)}`
	);
});
