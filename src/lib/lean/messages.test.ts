import test from 'node:test';
import assert from 'node:assert/strict';
import { inStyleOf, isUnfinished, messageSegments } from './messages.ts';

/** Code between « and ». */
const read = (message: string) =>
	messageSegments(message)
		.map((s) =>
			s.kind === 'code'
				? `«${s.code}»`
				: s.kind === 'math'
					? `$${s.tex}$`
					: s.kind === 'text'
						? s.text
						: ''
		)
		.join('');

test('a message is sentences, and only what it quotes is code', () => {
	assert.equal(
		read("This proof doesn't finish: it can't be read."),
		"This proof doesn't finish: it can't be read."
	);
	assert.equal(
		read("Lean's 'x ∈ A' and `h'` aren't used"),
		"Lean's $x \\in A$ and «h'» aren't used"
	);
	assert.equal(read("'foo'' is unknown"), "«foo'» is unknown");
});

test('expressions on lines of their own and goals are code', () => {
	assert.equal(read('type mismatch\n  h\nhas type\n  P'), 'type mismatch\n«  h»\nhas type\n«  P»');
	assert.equal(
		read('unsolved goals\nx : Nat\n⊢ x = x\n\ncase b\n⊢ P\n\nTry again.'),
		'unsolved goals\n«x : Nat»\n«⊢ x = x»\n\n«case b»\n«⊢ P»\n\nTry again.'
	);
});

test('formulas in a message are written as the author writes them', () => {
	const said = "Say '4 * n ^ 2 = 2 * (2 * k + 1)', and 10 * foo, x2 * k, 2 ^ 3 * k";
	assert.equal(
		inStyleOf('Then n^2=2k+1.', said),
		"Say '4n^2 = 2(2k + 1)', and 10 * foo, x2 * k, 2^3 * k"
	);
	assert.equal(inStyleOf('Then n = 2 * k.', said), said);
	assert.equal(inStyleOf('Then n is even.', said), said);
	assert.equal(inStyleOf('Then n ^ 2 = 2k.', '2 * n ^ 2'), '2n ^ 2');
});

test('a proof that is not finished is no mistake', () => {
	assert.ok(isUnfinished('This proof is not finished.\n\nn is even'));
	assert.ok(isUnfinished('This case is not finished'));
	assert.ok(!isUnfinished('This leaves to the reader why n is even. Say it in more detail'));
});

test('leaving out the sign of a product never changes what a formula says', () => {
	for (const said of [
		'm = n / 2 * k',
		'a % 2 * k',
		'a * 2 * k',
		'k^2 * 2 * j',
		'x = -2 * k',
		'2 * e = 0 * x',
		'0 * b',
		'f 2 * k = 1',
		"f' 2 * k = 1",
		'a + f 2 * k',
		'g (k) 3 * j',
		'h : n = 2 * k\n⊢ n = 2 * k',
		'say `omega 2 * k`',
		'have h : n = 2 * k := h'
	])
		assert.equal(inStyleOf('Then n^2=2k+1.', said), said);
	assert.equal(inStyleOf('Then n = 2k.', 'a - 2 * k = 3 * (m + 2 * j)'), 'a - 2k = 3(m + 2j)');
	assert.equal(
		inStyleOf('Then n = 2k.', "2 * k = 1, and if 2 * k < 3 * j then '2 * k ∣ m'"),
		"2k = 1, and if 2k < 3j then '2k ∣ m'"
	);
	assert.equal(inStyleOf('Then a is the 2nd one.', '2 * k'), '2 * k');
});
