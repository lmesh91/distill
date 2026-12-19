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

test('Round 1 adversarial regressions: findMathSpans ASCII -/*, dotted idents, nested parens, and iterative templates', () => {
	const customTpl = [
		{ declName: 'myOp', symbol: '⊞', latex: '#2 \\circ #1', fixity: 'infix', precedence: 65, isTemplate: true },
		{ declName: 'myBar', symbol: '¯', latex: '\\overline{#1}', fixity: 'postfix', precedence: 80, isTemplate: true },
		{ declName: 'mySharp', symbol: '♯', latex: '\\sharp(#1)', fixity: 'prefix', precedence: 80, isTemplate: true }
	];
	// Adv P2 #9: ASCII - and *
	assert.deepEqual(
		findMathSpans('Compute a - b and c * d and e + f and g = h.').map((s) => s.raw),
		['a - b', 'c * d', 'e + f', 'g = h']
	);
	// PM P0 #3: dotted identifiers like my_nat.zero
	assert.deepEqual(
		findMathSpans('Then my_nat.zero ⊞ n = n.', customTpl).map((s) => s.raw),
		['my_nat.zero ⊞ n = n']
	);
	// Adv P2 #11: outer parens preserved on nested expression
	assert.deepEqual(
		findMathSpans('We know (a ⊞ (b ⊞ c)) holds.', customTpl).map((s) => s.raw),
		['(a ⊞ (b ⊞ c))']
	);
	// Adv P2 #10: nested, chained, braced, composite, #2-in-arg1, and simple-after-template
	assert.equal(unicodeToLatex('(a ⊞ b) ⊞ c', customTpl), 'c \\circ (b \\circ a)');
	assert.equal(unicodeToLatex('(a ⊞ (b ⊞ c))', customTpl), '((c \\circ b) \\circ a)');
	assert.equal(unicodeToLatex('a ⊞ b ⊞ c', customTpl), 'c \\circ b \\circ a');
	assert.equal(unicodeToLatex('{x} ⊞ {y}', customTpl), '\\{y\\} \\circ \\{x\\}');
	assert.equal(unicodeToLatex('♯x¯', customTpl), '\\sharp(\\overline{x})');
	assert.equal(unicodeToLatex('a#2 ⊞ b', customTpl), 'b \\circ a#2');
	assert.equal(
		unicodeToLatex('a ⊞ b', [
			{ declName: 'myOp', symbol: '⊞', latex: '#1 + #2', fixity: 'infix', precedence: 65, isTemplate: true },
			{ declName: 'Add.add', symbol: '+', latex: '\\oplus', fixity: 'infix', precedence: 65, isTemplate: false }
		]),
		'a + b'
	);
});

test('Round 2 adversarial regressions: hyphenated prose not math, $ replacement safety, self-referential template guard', () => {
	// Adv R2 P1-8: hyphenated English words MUST NOT be captured as math spans
	assert.deepEqual(findMathSpans('This is a well-known fact.').map((s) => s.raw), []);
	assert.deepEqual(findMathSpans('Every non-empty set has an element.').map((s) => s.raw), []);
	assert.deepEqual(
		findMathSpans('For a user-defined function f, we get A ⊆ B.', [{ declName: 'Subset', symbol: '⊆', latex: '\\subseteq', fixity: 'infix', precedence: 50 }]).map((s) => s.raw),
		['A ⊆ B']
	);
	assert.deepEqual(findMathSpans('Compute a - b and c * d.').map((s) => s.raw), ['a - b', 'c * d']);
	// Adv R2 P2-4: literal $ in entry.latex not expanded by String.replace
	assert.equal(
		unicodeToLatex('a ‡ b', [{ declName: 'd', symbol: '‡', latex: '$$', fixity: 'infix', precedence: 50 }]),
		'a $$ b'
	);
	assert.equal(
		unicodeToLatex('a ⋈ b', [{ declName: 'a', symbol: '⋈', latex: '\\text{$&}', fixity: 'infix', precedence: 50 }]),
		'a \\text{$&} b'
	);
	// Adv R2 P2-5: self-referential template runs at most 1 pass (no 16x growth)
	assert.equal(
		unicodeToLatex('a ⊞ b', [{ declName: 'myOp', symbol: '⊞', latex: '(#1 ⊞ #2)', fixity: 'infix', precedence: 65, isTemplate: true }]),
		'(a ⊞ b)'
	);
});

test('Round 3 adversarial regressions: LaTeX cmd protection, unary minus, mutual template cycles, latexToUnicode $-safety', () => {
	// Adv R3 P1-4: ASCII symbol replacement must not corrupt already-emitted LaTeX commands
	assert.equal(
		unicodeToLatex('a ∈ b ∩ c', [
			{ declName: 'Membership.mem', symbol: '∈', latex: '\\in', fixity: 'infix', precedence: 50 },
			{ declName: 'Inter.inter', symbol: '∩', latex: '\\cap', fixity: 'infix', precedence: 70 },
			{ declName: 'c_sym', symbol: 'c', latex: '\\mathbb{C}', fixity: 'constant', precedence: 100 }
		]),
		'a \\in b \\cap \\mathbb{C}'
	);
	// Adv R3 P1-5: unary minus in expressions while keeping hyphenated prose excluded
	assert.deepEqual(findMathSpans('We get x = -1 and y = -x.').map((s) => s.raw), ['x = -1', 'y = -x']);
	assert.deepEqual(findMathSpans('This is a well-known non-empty fact.').map((s) => s.raw), []);
	// Adv R3 P2-2: latexToUnicode $-safety & non-word command boundary
	assert.equal(
		latexToUnicode('a \\dollar b', [{ declName: 'dollar', symbol: '$&', latex: '\\dollar', fixity: 'infix', precedence: 50 }]),
		'a $& b'
	);
	assert.equal(
		latexToUnicode('a \\; b', [{ declName: 'sp', symbol: '·', latex: '\\;', fixity: 'infix', precedence: 50 }]),
		'a · b'
	);
	// Adv R3 P2-3: mutually recursive templates terminate in 1 pass without 32x blowup
	const outCycle = unicodeToLatex('a ⊕ b', [
		{ declName: 'op1', symbol: '⊕', latex: '(#1 ⊗ #2)', fixity: 'infix', precedence: 65, isTemplate: true },
		{ declName: 'op2', symbol: '⊗', latex: '(#1 ⊕ #2)', fixity: 'infix', precedence: 65, isTemplate: true }
	]);
	assert.ok(outCycle.length < 20, `expected bounded mutual template expansion, got: ${outCycle}`);
});
