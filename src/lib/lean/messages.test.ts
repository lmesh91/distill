import test from 'node:test';
import assert from 'node:assert/strict';
import { messageSegments } from './messages.ts';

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
