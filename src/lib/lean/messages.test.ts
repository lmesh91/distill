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
