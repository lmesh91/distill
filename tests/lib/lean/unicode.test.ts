import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
	LEAN_ABBREVIATIONS,
	findAbbreviationAt,
	matchingAbbreviations
} from '../../../src/lib/lean/unicode.ts';

test('maps standard Lean math abbreviations to Unicode symbols matching vscode-lean4', () => {
	assert.equal(LEAN_ABBREVIATIONS['alpha'], 'α');
	assert.equal(LEAN_ABBREVIATIONS['in'], '∈');
	assert.equal(LEAN_ABBREVIATIONS['sub'], '⊆');
	assert.equal(LEAN_ABBREVIATIONS['subset'], '⊆');
	assert.equal(LEAN_ABBREVIATIONS['ssub'], '⊂');
	assert.equal(LEAN_ABBREVIATIONS['supset'], '⊇');
	assert.equal(LEAN_ABBREVIATIONS['supseteq'], '⊇');
	assert.equal(LEAN_ABBREVIATIONS['cup'], '∪');
	assert.equal(LEAN_ABBREVIATIONS['cap'], '∩');
	assert.equal(LEAN_ABBREVIATIONS['to'], '→');
	assert.equal(LEAN_ABBREVIATIONS['iff'], '↔');
	assert.equal(LEAN_ABBREVIATIONS['forall'], '∀');
	assert.equal(LEAN_ABBREVIATIONS['exists'], '∃');
	assert.equal(LEAN_ABBREVIATIONS['cdot'], '·');
	assert.equal(LEAN_ABBREVIATIONS['=>'], '⇒');
	assert.equal(LEAN_ABBREVIATIONS['=='], '≡');
	assert.equal(LEAN_ABBREVIATIONS['equiv'], '≃');
	assert.equal(LEAN_ABBREVIATIONS['smallsetminus'], '∖');
	assert.equal(LEAN_ABBREVIATIONS['[['], '⟦');
	assert.equal(LEAN_ABBREVIATIONS[']]'], '⟧');
});

test('findAbbreviationAt detects every abbreviation in LEAN_ABBREVIATIONS', () => {
	for (const [key, symbol] of Object.entries(LEAN_ABBREVIATIONS)) {
		const line = `x \\${key}`;
		const match = findAbbreviationAt(line, 0, line.length);
		assert.deepEqual(match, {
			from: 2,
			to: line.length,
			query: key,
			exact: symbol
		});
	}
});

test('findAbbreviationAt detects backslash sequence immediately before cursor', () => {
	const line = 'theorem t (A B : Set \\alpha';
	const match = findAbbreviationAt(line, 0, line.length);
	assert.deepEqual(match, {
		from: line.indexOf('\\alpha'),
		to: line.length,
		query: 'alpha',
		exact: 'α'
	});
});

test('findAbbreviationAt ignores escaped backslash or whitespace after backslash', () => {
	assert.equal(findAbbreviationAt('x \\\\alpha', 0, 9), null);
	assert.equal(findAbbreviationAt('x \\ alpha', 0, 9), null);
	assert.equal(findAbbreviationAt('plain text', 0, 10), null);
});

test('matchingAbbreviations returns exact match first and prefix matches sorted', () => {
	const matches = matchingAbbreviations('sub');
	assert.ok(matches.length >= 2);
	assert.equal(matches[0].key, 'sub');
	assert.equal(matches[0].symbol, '⊆');
	assert.ok(matches.some((m) => m.key === 'subset'));
	assert.ok(matches.some((m) => m.key === 'subseteq'));
});
