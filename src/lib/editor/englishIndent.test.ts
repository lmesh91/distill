import test from 'node:test';
import assert from 'node:assert/strict';
import { indentAfter, keywordFor, settledIndent } from './englishIndent.ts';

const lines = (text: string) => text.split('\n');

test('goes one level in under what has steps of its own', () => {
	for (const line of [
		'proof',
		'  Case 1: n is even.',
		'  First we show that a is odd.',
		'  We first show that a is odd.',
		'  We claim that a is odd.',
		'  Claim: a is odd.'
	]) {
		assert.equal(indentAfter(line), line.length - line.trimStart().length + 2, line);
	}
	assert.equal(indentAfter('  Hence a is odd.'), 2);
	assert.equal(indentAfter('    '), 2);
	assert.equal(indentAfter('    ', 'Then n = n.'), 4);
});

const cases = lines(
	'proof\n  Case 1: n is even.\n    Then n = 2k for some integer k.\n    Hence n^2 is even.'
);

test('puts the next case where the last one is', () => {
	assert.equal(settledIndent(cases, '    Case 2:'), 2);
	assert.equal(settledIndent(cases, '    Case 2.'), 2);
	assert.equal(settledIndent(cases, '    Case 2 ('), 2);
	assert.equal(settledIndent(cases, '  Case 2:'), null);
	assert.equal(settledIndent(cases, '    Case 2'), null);
});

test('leaves cases inside of a case where they are', () => {
	const nested = [...cases, '    Case 1: m is even.', '      Then m = 2j for some integer j.'];
	assert.equal(settledIndent(cases, '    Case 1:'), null);
	assert.equal(settledIndent(nested, '      Case 2:'), 4);
	assert.equal(
		settledIndent([...nested, '    Case 2: m is odd.', '      Hence P.'], '      Case 2:'),
		4
	);
	assert.equal(
		settledIndent([...nested, '    Case 2: m is odd.', '      Hence P.'], '      Case 3:'),
		4
	);
	assert.equal(settledIndent([...nested, '  Hence P.'], '  Case 3:'), null);
});

test('takes a new lemma and its proof out of the last proof', () => {
	const finished = lines('distill lemma A\n  Let n be an integer.\nproof\n  Then P.');
	assert.equal(settledIndent(finished, '  distill lemma'), 0);
	assert.equal(
		settledIndent([...finished, 'distill lemma B', '  Let m be an integer.'], '  proof'),
		0
	);
	// There is a proof already, so this is a word.
	assert.equal(settledIndent(finished, '  proof'), null);
});

test('takes a step that has lost its spaces back into the proof', () => {
	const proof = lines('distill lemma A\n  Let n be an integer.\nproof\n  Then P.');
	assert.equal(settledIndent(proof, 'Hence '), 2);
	assert.equal(settledIndent([...proof, ''], 'Hence '), null);
	assert.equal(settledIndent(proof, 'Hen'), null);
	assert.equal(settledIndent(['Some text.', '  Hence it is.'], 'Hence '), null);
	// Text below a proof, and below what is no proof
	assert.equal(settledIndent(proof, 'This '), null);
	assert.equal(settledIndent([...proof, 'theorem a : 1 = 1 := by', '  rfl'], 'Hence '), null);
	assert.equal(settledIndent([...proof, '```', '  x = 1'], 'Since '), null);
});

test('a sentence right under a proof without steps begins it', () => {
	const empty = lines('distill lemma A\n  Let n be an integer.\nproof');
	assert.equal(settledIndent(empty, 'S'), 2);
	assert.equal(settledIndent(empty, '  S'), null);
	assert.equal(settledIndent(empty, 'd'), null);
	assert.equal(settledIndent([...empty, ''], 'S'), null);
	// An old line, or one that was taken out again
	assert.equal(settledIndent(empty, 'This lemma is due to Gaus'), null);
	assert.equal(settledIndent(empty, 'Rem'), null);
	assert.equal(settledIndent(['```', 'proof'], 'S'), null);
	const inside = ['distill theorem B', 'proof', '  distill lemma C', '    Then P.', '  proof'];
	assert.equal(settledIndent(inside, '  W'), 4);
});

test('knows what the keywords are called elsewhere', () => {
	const statement = lines('distill lemma A\n  Let n be an integer.');
	for (const line of ['Proof.', 'Proof', '  Proof.', 'proof:'])
		assert.equal(keywordFor(statement, line), 'proof', line);
	assert.equal(keywordFor([...statement, 'proof', '  Then P.'], '  Proof.'), null);
	assert.equal(keywordFor(['Some text.'], 'Proof.'), null);
	assert.equal(keywordFor(statement, 'Proof. Let n be an integer.'), null);
	assert.equal(keywordFor([], 'distill definition even sum'), 'distill def even sum');
	assert.equal(keywordFor([], 'distill definition is what we call a word here.'), null);
	assert.equal(keywordFor([], 'distill definition is a word that we use'), null);
});
