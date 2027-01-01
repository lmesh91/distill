import test from 'node:test';
import assert from 'node:assert/strict';
import { getMathSpansForLine, setActiveMathSpans, symbolMeanings } from './notationRegistry.ts';
import { displayedText, symbolInText } from './symbolHover.ts';

const atom = (title: string) => ({ kind: 'variable' as const, title });
const span = (
	startLine: number,
	raw: string,
	symbols: Array<{ symbol: string; atom: number }>
) => ({
	startLine,
	startCol: 0,
	endLine: startLine,
	endCol: raw.length,
	raw,
	latex: raw,
	symbols
});

test('symbolMeanings stays inside the declaration and prefers the nearest line', () => {
	setActiveMathSpans(
		[
			span(0, 'x', [{ symbol: 'x', atom: 0 }]),
			span(4, 'x', [{ symbol: 'x', atom: 1 }]),
			span(6, 'x', [{ symbol: 'x', atom: 2 }])
		],
		[atom('other theorem'), atom('statement'), atom('rebound')]
	);
	assert.equal(symbolMeanings(7, 4, 9).get('x')?.title, 'rebound');
	assert.equal(symbolMeanings(5, 4, 9).get('x')?.title, 'statement');
	assert.equal(symbolMeanings(2, 2, 3).size, 0);
	setActiveMathSpans([]);
});

test('symbolInText finds whole symbols and names, not parts of longer names', () => {
	const at = (text: string, offset: number) => symbolInText(text, offset, ['x', 'x₁', 'A'])?.symbol;
	assert.equal(at('x₁ ∈ A', 0), 'x₁');
	assert.equal(at('x₁ ∈ A', 3), '∈');
	assert.equal(at('x₁ ∈ A', 5), 'A');
	assert.equal(at('max', 2), undefined);
});

test('displayedText matches names with the way KaTeX lays them out', () => {
	assert.equal(displayedText('x₁₂'), 'x12');
	assert.equal(displayedText('x_1\u200b'), 'x1');
});

test('a whole informalized formula wins over the variables inside it', () => {
	setActiveMathSpans([span(0, 'A₁', []), span(0, 'B', [])]);
	const line = '  Then A₁ ⊆ B ∪ A₁.';
	const spans = getMathSpansForLine(9, line, 1, [{ kind: 'math', text: 'A₁ ⊆ B ∪ A₁' }]);
	assert.deepEqual(
		spans.map((s) => s.raw),
		['A₁ ⊆ B ∪ A₁']
	);
	setActiveMathSpans([]);
});
