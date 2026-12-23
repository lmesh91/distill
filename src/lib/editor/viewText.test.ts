import test from 'node:test';
import assert from 'node:assert/strict';
import { changeTo, createShownTexts } from './viewText.ts';
import { projectView, serializeBlocks } from '../document/hybridDocument.ts';
import { leanStep, proofDocument } from '../document/proofFixture.ts';

test('the smallest change between two texts', () => {
	for (const [a, b] of [
		['abc', 'abc'],
		['', 'x'],
		['aaa', 'aa'],
		['one\ntwo\nthree', 'one\n2\nthree'],
		['x 𝔸 y', 'x 𝔹 y'],
		['𝔸', '𝔸𝔸']
	]) {
		const { from, to, insert } = changeTo(a, b);
		assert.equal(a.slice(0, from) + insert + a.slice(to), b);
		assert.ok(!/^[\udc00-\udfff]|[\ud800-\udbff]$/.test(insert), `${a} → ${b} splits a character`);
	}
	assert.deepEqual(changeTo('one\ntwo\nthree', 'one\n2\nthree'), { from: 4, to: 7, insert: '2' });
});

test('an edit in a text that is not the newest one changes only what was edited', () => {
	const lines = ['theorem t : P := by', '  exact h', '  trivial'];
	const before = proofDocument(lines, [
		leanStep('s0', 'By h, P.', [1, 1]),
		leanStep('s1', 'This is trivial.', [2, 2])
	]);
	// Lean says the first step in other words, on two lines, while the author types.
	const after = proofDocument(lines, [
		leanStep('s0', 'By h,\nwe have P.', [1, 1]),
		leanStep('s1', 'This is clear.', [2, 2])
	]);
	const source = serializeBlocks(before);
	assert.equal(serializeBlocks(after), source);
	const texts = createShownTexts();
	const old = projectView(before, 'english');
	texts.remember(before, old, source);
	texts.remember(after, projectView(after, 'english'), source);
	const at = old.lines.findIndex((l) => l.includes('trivial'));
	const edited = old.lines.with(at, '  This is quite trivial.');
	const next = texts.edit(
		{
			fromLine: at,
			toLineExclusive: at + 1,
			replacementLines: [edited[at]],
			fullText: edited.join('\n'),
			oldLineCount: old.lines.length,
			shownText: old.text
		},
		source
	);
	assert.ok(serializeBlocks(next!).split('\n').includes('  exact h'));
	assert.ok(serializeBlocks(next!).includes('  This is quite trivial.'));
});

test('an edit in a text that nobody knows is not guessed at', () => {
	const doc = proofDocument(
		['theorem t : P := by', '  trivial'],
		[leanStep('s', 'Clear.', [1, 1])]
	);
	const texts = createShownTexts();
	texts.remember(doc, projectView(doc, 'english'), serializeBlocks(doc));
	const change = { fromLine: 0, toLineExclusive: 1, replacementLines: ['x'], fullText: 'x' };
	assert.equal(texts.edit({ ...change, shownText: 'something else' }, serializeBlocks(doc)), null);
	assert.equal(texts.edit(change, 'another source'), null);
});
