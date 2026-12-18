import assert from 'node:assert/strict';
import { test } from 'node:test';
import { enrichPartsWithAtoms, parseRichText, parseRichTextParts, sanitizeEnglishOnlyParts, segmentsFromParts } from '../../../src/lib/richText/parse.ts';

test('plain text is a single segment', () => {
	assert.deepEqual(parseRichText('Prove it.'), [{ kind: 'text', text: 'Prove it.' }]);
});

test('inline and display math', () => {
	assert.deepEqual(parseRichText('Show $a + b = b + a$ for all\n$$ n \\in \\mathbb{N} $$'), [
		{ kind: 'text', text: 'Show ' },
		{ kind: 'math', tex: 'a + b = b + a', display: false },
		{ kind: 'text', text: ' for all\n' },
		{ kind: 'math', tex: 'n \\in \\mathbb{N}', display: true }
	]);
});

test('escaped and unmatched dollar signs stay literal', () => {
	assert.deepEqual(parseRichText('costs \\$5 or $3'), [{ kind: 'text', text: 'costs $5 or $3' }]);
});

test('inline math does not span lines', () => {
	assert.deepEqual(parseRichText('$a\nb$'), [{ kind: 'text', text: '$a\nb$' }]);
});

test('inline code defaults to Lean', () => {
	assert.deepEqual(parseRichText('Use `Nat.add_comm` here'), [
		{ kind: 'text', text: 'Use ' },
		{ kind: 'code', code: 'Nat.add_comm', lang: 'lean4', block: false },
		{ kind: 'text', text: ' here' }
	]);
});

test('double backticks allow a backtick inside inline code', () => {
	assert.deepEqual(parseRichText('`` a`b ``'), [
		{ kind: 'code', code: 'a`b', lang: 'lean4', block: false }
	]);
});

test('dollar signs inside code are not math', () => {
	assert.deepEqual(parseRichText('`f $ x $ y`'), [
		{ kind: 'code', code: 'f $ x $ y', lang: 'lean4', block: false }
	]);
});

test('fenced code blocks keep their language', () => {
	assert.deepEqual(parseRichText('Try:\n```lean\nintro h\nexact h\n```\ndone'), [
		{ kind: 'text', text: 'Try:\n' },
		{ kind: 'code', code: 'intro h\nexact h', lang: 'lean', block: true },
		{ kind: 'text', text: '\ndone' }
	]);
	assert.deepEqual(parseRichText('```\nrfl\n```'), [
		{ kind: 'code', code: 'rfl', lang: 'lean4', block: true }
	]);
});

test('translated parts keep their math and code without reparsing', () => {
	assert.deepEqual(
		segmentsFromParts([
			{ kind: 'text', text: 'costs $5 and ' },
			{ kind: 'math', text: 'x + 1' },
			{ kind: 'text', text: ' by ' },
			{ kind: 'code', text: 'simp' }
		]),
		[
			{ kind: 'text', text: 'costs $5 and ' },
			{ kind: 'math', tex: 'x + 1', display: false },
			{ kind: 'text', text: ' by ' },
			{ kind: 'code', code: 'simp', lang: 'lean4', block: false }
		]
	);
});

test('segmentsFromParts preserves nested semantic atoms and their children', () => {
	assert.deepEqual(
		segmentsFromParts([
			{ kind: 'text', text: 'By ' },
			{
				kind: 'atom',
				atom: { kind: 'theorem', title: 'subset_rfl', leanName: 'Distill.subset_rfl' },
				children: [
					{ kind: 'text', text: 'reflexivity of ' },
					{ kind: 'math', text: '\\subseteq' }
				]
			},
			{ kind: 'text', text: '.' }
		]),
		[
			{ kind: 'text', text: 'By ' },
			{
				kind: 'atom',
				atom: { kind: 'theorem', title: 'subset_rfl', leanName: 'Distill.subset_rfl' },
				children: [
					{ kind: 'text', text: 'reflexivity of ' },
					{ kind: 'math', tex: '\\subseteq', display: false }
				]
			},
			{ kind: 'text', text: '.' }
		]
	);
});

test('sanitizeEnglishOnlyParts strips sorry badges and Lean jargon in English-only mode', () => {
	const parts = [
		{ kind: 'text' as const, text: 'This step uses ' },
		{ kind: 'code' as const, text: 'sorry' },
		{ kind: 'text' as const, text: ' — leave sorry for later.' }
	];
	const cleaned = sanitizeEnglishOnlyParts(parts);
	const serialized = cleaned.map((p) => ('text' in p ? p.text : '')).join('');
	assert.ok(!/\bsorry\b/i.test(serialized));
	assert.ok(serialized.includes('unfinished step'));
});

test('enrichPartsWithAtoms preserves IR hover atoms on customEnglish math spans', () => {
	const irParts = [
		{ kind: 'text' as const, text: 'By ' },
		{
			kind: 'atom' as const,
			atom: { kind: 'definition' as const, title: 'Set intersection', leanName: 'Distill.inter' },
			children: [{ kind: 'math' as const, text: 'A \\cap B' }]
		}
	];
	const customParts = parseRichTextParts('Since $A \\cap B$ is contained in $A$.');
	const enriched = enrichPartsWithAtoms(customParts, irParts);
	const atomPart = enriched.find((p) => p.kind === 'atom');
	assert.ok(atomPart && atomPart.kind === 'atom');
	assert.equal(atomPart.atom.leanName, 'Distill.inter');
});

test('sanitizeEnglishOnlyParts removes Or.inl, Or.inr, False.elim, embedded sorry, and parser token errors', () => {
	const orInlParts = [
		{ kind: 'text' as const, text: 'Hence ' },
		{ kind: 'math' as const, text: 'x \\in C \\cup D' },
		{ kind: 'text' as const, text: ' by the definition of union and the theorem ' },
		{
			kind: 'atom' as const,
			atom: { kind: 'theorem' as const, title: 'Or.inl', leanName: 'Or.inl' },
			children: [{ kind: 'code' as const, text: 'Or.inl' }]
		},
		{ kind: 'text' as const, text: '.' }
	];
	const cleanInl = sanitizeEnglishOnlyParts(orInlParts)
		.map((p) => ('text' in p ? p.text : ''))
		.join('');
	assert.ok(!cleanInl.includes('Or.inl'));
	assert.ok(cleanInl.includes('from the left case'));

	const orInrParts = [
		{ kind: 'text' as const, text: 'Hence ' },
		{ kind: 'math' as const, text: 'x \\in C \\cup D' },
		{ kind: 'text' as const, text: ' by the definition of union and the theorem ' },
		{ kind: 'code' as const, text: 'Or.inr' },
		{ kind: 'text' as const, text: '.' }
	];
	const cleanInr = sanitizeEnglishOnlyParts(orInrParts)
		.map((p) => ('text' in p ? p.text : ''))
		.join('');
	assert.ok(!cleanInr.includes('Or.inr'));
	assert.ok(cleanInr.includes('from the right case'));

	const falseElimParts = [
		{ kind: 'text' as const, text: 'Lean proves ' },
		{ kind: 'math' as const, text: 'x \\in A' },
		{ kind: 'text' as const, text: ' here with the step ' },
		{ kind: 'code' as const, text: 'exact False.elim hx' },
		{ kind: 'text' as const, text: ', which is not translated into English yet.' }
	];
	const cleanFalse = sanitizeEnglishOnlyParts(falseElimParts)
		.map((p) => ('text' in p ? p.text : ''))
		.join('');
	assert.ok(!cleanFalse.includes('False.elim'));
	assert.ok(!cleanFalse.includes('Lean proves'));
	assert.ok(cleanFalse.includes('from a contradiction'));

	const codeSorryParts = [{ kind: 'code' as const, text: 'A ⊆ sorry' }];
	const cleanCodeSorry = sanitizeEnglishOnlyParts(codeSorryParts)
		.map((p) => ('text' in p ? p.text : ''))
		.join('');
	assert.ok(!/\bsorry\b/i.test(cleanCodeSorry));

	const permPromptParts = parseRichTextParts(
		"This step does not apply to the current goal (A = B → A ⊆ B ∧ B ⊆ A): unexpected token ','; expected 'in'"
	);
	const cleanPerm = sanitizeEnglishOnlyParts(permPromptParts)
		.map((p) => ('text' in p ? p.text : ''))
		.join('');
	assert.ok(!cleanPerm.includes('unexpected token'));
	assert.ok(!cleanPerm.includes("expected 'in'"));
});
