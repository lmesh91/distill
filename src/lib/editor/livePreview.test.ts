import test from 'node:test';
import assert from 'node:assert/strict';
import { findMathSpans, unicodeToLatex } from './livePreview.ts';
import type { TextPart } from '../lean/client.ts';
import {
	setActiveNotations,
	setActiveMathSpans,
	getMathSpansForLine,
	getWordsForLine,
	latexToUnicode,
	withoutShared
} from '../math/notationRegistry.ts';

test('findMathSpans isolates math formulas without swallowing English prose', () => {
	const line = '  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.';
	const spans = findMathSpans(line).map((s) => s.raw);
	assert.deepEqual(spans, ['C ⊆ A', 'x ∈ C', 'x ∈ A']);
});

test('findMathSpans never takes a word of the sentence into a formula', () => {
	const cases: Array<[string, string[]]> = [
		['for every x, if x ∈ C then x ∈ A and x ∈ B', ['x ∈ C', 'x ∈ A', 'x ∈ B']],
		['If x = 1 then not y = 2 iff z ≤ 3 or w ≥ 4', ['x = 1', 'y = 2', 'z ≤ 3', 'w ≥ 4']],
		['there exists x such that ¬P ∧ Q', ['¬P ∧ Q']],
		['n is ≤ 3 and ∩ is an operation', []],
		['x ∈ A ∪ if', ['x ∈ A']],
		['iffy = 1 and forall2 = 3', ['iffy = 1', 'forall2 = 3']]
	];
	for (const [text, expected] of cases)
		assert.deepEqual(
			findMathSpans(text).map((s) => s.raw),
			expected
		);
});

test('a line that Lean wrote is typeset exactly as Lean marked it', () => {
	setActiveMathSpans([]);
	const text = (t: string) => ({ kind: 'text' as const, text: t });
	const math = (t: string) => ({ kind: 'math' as const, text: t });
	const parts = [
		text('It suffices to show that for every '),
		math('a'),
		text(', if '),
		math('P a'),
		text(' then '),
		math('Q a → R'),
		text('.')
	];
	const line = '    It suffices to show that for every a, if P a then Q a → R.';
	assert.deepEqual(
		getMathSpansForLine(1, line, undefined, parts).map((s) => [s.raw, line.slice(s.from, s.to)]),
		[
			['a', 'a'],
			['P a', 'P a'],
			['Q a → R', 'Q a → R']
		]
	);
	assert.equal(getMathSpansForLine(1, line, undefined, parts)[0].from, line.indexOf(' a,') + 1);
	// One line of a longer statement.
	const statement = [text('Let '), math('A'), text(' be a set. Then '), math('A ⊆ A'), text('.')];
	assert.deepEqual(
		getMathSpansForLine(2, '  Then A ⊆ A.', undefined, statement).map((s) => s.raw),
		['A ⊆ A']
	);
	// A formula that is being typed is no longer what Lean said.
	assert.deepEqual(
		getMathSpansForLine(1, 'Since x ∈ A', undefined, [text('Since '), math('x ∈ A ∩ B')]).map(
			(s) => s.raw
		),
		['x ∈ A']
	);
});

test('findMathSpans handles set-builder notation and escapes braces in unicodeToLatex', () => {
	const line = '  Let x ∈ {y | y ∈ A}.';
	const spans = findMathSpans(line).map((s) => s.raw);
	assert.deepEqual(spans, ['x ∈ {y | y ∈ A}']);
	assert.equal(unicodeToLatex('x ∈ {y | y ∈ A}'), 'x \\in \\{y \\mid y \\in A\\}');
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

test('words between the parts of a formula are typeset as words, with their spaces', () => {
	const line = '  Let S = {n ∈ ℤ | n is a multiple of 6 and n > 0}.';
	const span = (raw: string, start = 0) => {
		const at = line.indexOf(raw, start);
		return { startLine: 5, startCol: at, endLine: 5, endCol: at + raw.length, raw, latex: raw };
	};
	const parts = [span('S'), span('n'), span('n', line.indexOf('n is')), span('6'), span('n > 0')];
	setActiveMathSpans(parts);
	const raw = line.trim().slice(4, -1);
	const [formula] = getMathSpansForLine(6, line, undefined, [
		{ kind: 'text', text: 'Let ' },
		{ kind: 'math', text: raw },
		{ kind: 'text', text: '.' }
	] as TextPart[]);
	assert.equal(formula.raw, raw);
	assert.match(formula.latex!, /\\mid n \\text\{ is a multiple of \} 6 \\text\{ and \} n > 0 \\\}/);
	setActiveMathSpans([]);
});

test('a letter that Lean has not read is no word, and neither is a name of Lean', () => {
	const latexOf = (raw: string, known: string) => {
		const line = `Then ${raw}.`;
		const at = line.indexOf(known);
		setActiveMathSpans([
			{
				startLine: 5,
				startCol: at,
				endLine: 5,
				endCol: at + known.length,
				raw: known,
				latex: known
			}
		]);
		const [formula] = getMathSpansForLine(6, line, undefined, [
			{ kind: 'text', text: 'Then ' },
			{ kind: 'math', text: raw },
			{ kind: 'text', text: '.' }
		] as TextPart[]);
		setActiveMathSpans([]);
		return formula.latex;
	};
	assert.equal(
		latexOf('{n | n is even and k > 0}', 'k > 0'),
		'\\{n \\mid n \\text{ is even and } k > 0 \\}'
	);
	assert.equal(latexOf('f(x) = y + 1', 'y + 1'), 'f(x) = y + 1');
	assert.doesNotMatch(latexOf('Nat.succ n = y + 1', 'y + 1')!, /text/);
	assert.match(latexOf('n is a multiple of 3', '3')!, /^n \\text\{ is a multiple of \} 3$/);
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

test('formulas are set as Lean typesets them, and words are found where Lean says they are', () => {
	const even = { kind: 'definition' as const, title: 'even', leanName: 'Even' };
	const variable = { kind: 'variable' as const, title: 'f' };
	const said: TextPart[] = [
		{ kind: 'text', text: 'Since ' },
		{ kind: 'math', text: 'f a = b', latex: 'f(a) = b' },
		{ kind: 'text', text: ', ' },
		{ kind: 'atom', atom: variable, children: [{ kind: 'math', text: 'f a', latex: 'f(a)' }] },
		{ kind: 'text', text: ' is ' },
		{ kind: 'atom', atom: even, children: [{ kind: 'text', text: 'even' }] },
		{ kind: 'text', text: '.' }
	];
	const line = '    Since f a = b, f a is even.';
	assert.deepEqual(
		getMathSpansForLine(9, line, undefined, said).map((s) => s.latex),
		['f(a) = b', 'f(a)']
	);
	const wordAt = (from: number, text: string) => [from, from + text.length, 'Even'];
	const found = (text: string, hybridLine?: number, parts?: TextPart[]) =>
		getWordsForLine(text, hybridLine, parts).map((w) => [w.from, w.to, w.atom.leanName]);
	assert.deepEqual(found(line, undefined, said), [wordAt(line.indexOf('even'), 'even')]);

	// Two steps on one line, after a mark that Lean does not repeat.
	const steps: TextPart[] = [{ kind: 'text', text: 'Let n be odd.\n' }, ...said];
	const both = '  (⇒) Let n be odd. Since f a = b, f a is even.';
	assert.deepEqual(found(both, undefined, steps), [wordAt(both.indexOf('even'), 'even')]);

	// What the author wrote: Lean says where the words are in the source.
	const authored = '  Suppose that n is even.';
	const at = authored.indexOf('even');
	setActiveMathSpans([], [even], [{ line: 4, startCol: at, endCol: at + 4, raw: 'even', atom: 0 }]);
	assert.deepEqual(found(authored, 5), [wordAt(at, 'even')]);
	assert.deepEqual(found(authored, 6), []);
	assert.deepEqual(found('  Suppose that n is odd.', 5), [], 'not while the line says other words');
	setActiveMathSpans([]);
});

test('the parts of one formula are typeset as one, with everything between them', () => {
	/** The formulas of a line in which Lean has read these parts */
	const formulasOf = (line: string, parts: [raw: string, latex: string][]) => {
		let at = 0;
		const spans = parts.map(([raw, latex]) => {
			const startCol = line.indexOf(raw, at);
			assert.ok(startCol >= 0, raw);
			at = startCol + raw.length;
			return { startLine: 0, endLine: 0, startCol, endCol: at, raw, latex };
		});
		setActiveMathSpans(spans);
		return getMathSpansForLine(1, line, 1).map(({ from, to, raw, latex }) => {
			assert.equal(line.slice(from, to), raw);
			// The same for KaTeX, and which of them depends on the notation that Lean has sent.
			const same = latex?.replaceAll('≤', '\\le').replaceAll('∈', '\\in');
			return [raw, same?.replace(/\s+/g, ' ')];
		});
	};
	const [a, b, k] = ['a', 'b', 'k'].map((x): [string, string] => [x, x]);
	const cases: [line: string, parts: [string, string][], wanted: string[][]][] = [
		[
			'Then k + 1 < 2^k + 1 ≤ 2^k + 2^k = 2^(k + 1).',
			[
				['k + 1 < 2^k + 1', 'k + 1 < 2^{k} + 1'],
				['2^k + 2^k', '2^{k} + 2^{k}'],
				['2^(k + 1)', '2^{k + 1}']
			],
			[
				[
					'k + 1 < 2^k + 1 ≤ 2^k + 2^k = 2^(k + 1)',
					'k + 1 < 2^{k} + 1 \\le 2^{k} + 2^{k} = 2^{k + 1}'
				]
			]
		],
		[
			'So n = 4(5m + 1). So 4 divides n.',
			[
				['n', 'n'],
				['5m + 1', '5m + 1'],
				['n', 'n']
			],
			[
				['n = 4(5m + 1)', 'n = 4( 5m + 1 )'],
				['n', 'n']
			]
		],
		['When 0 = k = 0 + 1.', [['0 = k', '0 = k']], [['0 = k = 0 + 1', '0 = k = 0 + 1']]],
		[
			'Let a, b ∈ ℤ and b.',
			[a, b, ['ℤ', '\\mathbb{Z}'], b],
			[
				['a', 'a'],
				['b ∈ ℤ', 'b \\in \\mathbb{Z}'],
				['b', 'b']
			]
		],
		// Lean's own LaTeX of a part has no brackets around it.
		['Then a - (a + b) is.', [a, ['(a + b)', 'a + b']], [['a - (a + b)', 'a - (a + b)']]],
		[
			'Then k - ((a - b) - (a - k)) is.',
			[k, ['((a - b) - (a - k))', '(a - b) - (a - k)']],
			[['k - ((a - b) - (a - k))', 'k - ((a - b) - (a - k))']]
		],
		// `->` is no minus, and a number is not torn.
		[
			'If a -> b == k, 1.5(a + b) = k.',
			[a, b, k, ['a + b', 'a + b'], k],
			[
				['a', 'a'],
				['b', 'b'],
				['k', 'k'],
				['a + b', 'a + b'],
				['k', 'k']
			]
		],
		['So a = b = 1,000.', [['a = b', 'a = b']], [['a = b', 'a = b']]],
		// Brackets of the sentence stay in the sentence.
		['It is odd (since a = b = k) here.', [['a = b', 'a = b'], k], [['a = b = k', 'a = b = k']]],
		[
			'We take a (and b) = k.',
			[a, b, k],
			[
				['a', 'a'],
				['b', 'b'],
				['k', 'k']
			]
		],
		// Words, commas and full stops are between two formulas.
		[
			'If a, b. 2 k = 3.5',
			[a, b, k],
			[
				['a', 'a'],
				['b', 'b'],
				['k', 'k']
			]
		]
	];
	for (const [line, parts, wanted] of cases)
		assert.deepEqual(formulasOf(line, parts), wanted, line);
	setActiveMathSpans([]);
});

test('what two links of a chain share is typeset once', () => {
	const cases: [before: string, next: string, shared: string, wanted: string | undefined][] = [
		['n = n + 0', 'n + 0 = n + 1', 'n + 0', ' = n + 1'],
		['n = n', 'n = n', 'n', ' = n'],
		['4 = 2 + 2', '2 + 2 = 2 + 2', '2 + 2', ' = 2 + 2'],
		['a = 2^{k + 1}', '2^{k + 1} \\le b', '2^(k + 1)', ' \\le b'],
		['a = \\frac{n}{2}', '\\frac{n}{2} = b', 'n / 2', ' = b'],
		['a = 2k', '2 \\cdot k = b', '2 * k', undefined]
	];
	for (const [before, next, shared, wanted] of cases)
		assert.equal(withoutShared(before, next, shared), wanted, next);

	const line = '  We have n = n + 0 = n + 1 = n.';
	const span = (raw: string) => {
		const startCol = line.indexOf(raw);
		return { startLine: 0, endLine: 0, startCol, endCol: startCol + raw.length, raw, latex: raw };
	};
	setActiveMathSpans(['n = n + 0', 'n + 0 = n + 1', 'n + 1 = n'].map(span));
	const [formula, ...more] = getMathSpansForLine(1, line, 1, [
		{ kind: 'text', text: 'We have ' },
		{ kind: 'math', text: 'n = n + 0 = n + 1 = n' },
		{ kind: 'text', text: '.' }
	]);
	assert.equal(formula.latex?.replace(/\s+/g, ' '), 'n = n + 0 = n + 1 = n');
	assert.deepEqual(more, []);
	setActiveMathSpans([]);
});
