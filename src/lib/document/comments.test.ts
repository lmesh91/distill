import test from 'node:test';
import assert from 'node:assert/strict';
import { commentAt, editComment, textOfComment, writeComment } from './comments.ts';
import {
	applyBlockOp,
	mapViewChangeToOp,
	projectView,
	serializeBlocks,
	type BlockDocument
} from './hybridDocument.ts';
import { createUnstructuredDocument } from './types.ts';
import { parseTopLevelBlocks } from './serialize.ts';

const commandWords = ['theorem', 'def', 'open', 'conjecture', '#check'];

/** A document as it is before Lean has answered, or after that */
const documentOf = (source: string, isRead: boolean): BlockDocument =>
	isRead
		? { structuredFromLean: true, commandWords, blocks: parseTopLevelBlocks(source.split('\n')) }
		: { ...createUnstructuredDocument(source), commandWords };

/** Type `text` key by key at the end of a line of Document view, and give the source. */
function typed(source: string, line: number, text: string, isRead = true): string {
	let doc = documentOf(source, isRead);
	const lines = [...projectView(doc, 'english').lines];
	let at = line;
	for (const key of text) {
		const from = at;
		if (key === '\n') {
			lines.splice(at + 1, 0, '');
			at++;
		} else lines[at] += key;
		const op = mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), {
			fromLine: from,
			toLineExclusive: from + 1,
			replacementLines: lines.slice(from, at + 1),
			fullText: lines.join('\n')
		});
		if (op) doc = applyBlockOp(doc, op);
		assert.deepEqual(
			projectView(doc, 'english').lines,
			lines,
			`the view after ${JSON.stringify(key)}`
		);
	}
	return serializeBlocks(doc);
}

const below = 'import Lean\n\n\n\ndef x := 1';

for (const isRead of [true, false]) {
	const type = (source: string, line: number, text: string) => typed(source, line, text, isRead);
	const when = isRead ? 'after Lean has answered' : 'before Lean answers';

	test(`words outside of a declaration become comments, ${when}`, () => {
		const after = (text: string) => type(below, 2, text);
		const at = (comment: string) => `import Lean\n\n${comment}\n\ndef x := 1`;
		assert.equal(after('Some facts about sets.'), at('-- Some facts about sets.'));
		assert.equal(after('# Sets'), at('/-! # Sets -/'));
		assert.equal(after('One line\nand another.'), at('-- One line\n-- and another.'));
		assert.equal(after('- one\n- two'), at('/-!\n- one\n- two\n-/'));
		assert.equal(after('A paragraph.\n\nThe next one.'), at('-- A paragraph.\n\n-- The next one.'));
		assert.equal(after('It is $x$.\n'), at('-- It is $x$.\n'));
	});

	test(`a command stays a command, also one that the author has made, ${when}`, () => {
		const after = (text: string) => type(below, 2, text);
		const at = (line: string) => `import Lean\n\n${line}\n\ndef x := 1`;
		assert.equal(after('theorem a : True := trivial'), at('theorem a : True := trivial'));
		assert.equal(after('conjecture "it holds"'), at('conjecture "it holds"'));
		assert.equal(after('#check Nat'), at('#check Nat'));
		// A word can start as one.
		assert.equal(after('defining words is hard'), at('-- defining words is hard'));
		assert.equal(after('openness'), at('-- openness'));
		assert.equal(
			after('Sets.\ntheorem a : True := trivial'),
			at('-- Sets.\ntheorem a : True := trivial')
		);
	});

	test(`a block of code is text, whatever is in it, ${when}`, () => {
		const code = '```lean\ntheorem a : True := trivial\n\nend\n```';
		const source = type(below, 2, code);
		assert.equal(source, `import Lean\n\n/-!\n${code}\n-/\n\ndef x := 1`);
		assert.equal(
			type(below, 2, `Look:\n${code}\nAnd so on.`),
			`import Lean\n\n/-!\nLook:\n${code}\nAnd so on.\n-/\n\ndef x := 1`
		);
		const formula = '$$\nx\n= y\n$$';
		assert.equal(type(below, 2, formula), `import Lean\n\n/-!\n${formula}\n-/\n\ndef x := 1`);
	});

	test(`a comment can end the file, ${when}`, () => {
		assert.equal(
			type('def x := 1\n', 1, 'Done.\n\n```\ndef\n```'),
			'def x := 1\n-- Done.\n\n/-!\n```\ndef\n```\n-/'
		);
	});

	test(`a comment keeps the form that its author gave it, ${when}`, () => {
		assert.equal(
			type('-- one\n-- two\ndef x := 1', 1, '!\nthree'),
			'-- one\n-- two!\n-- three\ndef x := 1'
		);
		assert.equal(type('/- one -/\ndef x := 1', 0, '!'), '/- one! -/\ndef x := 1');
		assert.equal(
			type('/-! one\ntwo -/\ndef x := 1', 1, '!\nthree'),
			'/-! one\ntwo!\nthree\n-/\ndef x := 1'
		);
		assert.equal(type('--one\ndef x := 1', 0, '!'), '-- one!\ndef x := 1');
	});
}

test('a comment that the author writes with the signs of Lean is one', () => {
	const change = (doc: BlockDocument, fullText: string) => {
		const op = mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), {
			fromLine: 0,
			toLineExclusive: projectView(doc, 'english').lines.length,
			replacementLines: fullText.split('\n'),
			fullText
		});
		return serializeBlocks(applyBlockOp(doc, op!));
	};
	const doc = documentOf('\ndef x := 1', true);
	for (const comment of ['-- theorem', '/- a -/', '/-! # a -/', '/-\nfoo\n-/'])
		assert.equal(change(doc, `${comment}\ndef x := 1`), `${comment}\ndef x := 1`);
	assert.equal(
		change(documentOf('-- a\ndef x := 1', true), '-- b\ndef x := 1'),
		'-- b\ndef x := 1'
	);
});

test('where a comment ends', () => {
	assert.deepEqual(commentAt(['/- a /- b -/', 'c -/', 'x'], 0), { form: 'block', end: 2 });
	assert.equal(commentAt(['/- a -/ def x := 1'], 0), null);
	assert.equal(commentAt(['/-- a -/', 'def x := 1'], 0), null);
	assert.equal(commentAt(['/- a'], 0), null);
	assert.deepEqual(commentAt(['-- a', '--', '-- b', ''], 0), { form: 'line', end: 3 });
	assert.deepEqual(textOfComment(['-- a', '--', '-- b']), ['a', '', 'b']);
	assert.equal(textOfComment(['--']), null);
});

test('an edit cannot open or close a comment by itself', () => {
	const signs = ['/', '-', '-/', '/-', '', 'a', '/-/', '-\\/', '\\', '~~a~~', '-- b', ' '];
	const forms = [
		['-- x'],
		['-- x', '-- y'],
		['/-x-/'],
		['/-! x -/'],
		['/-!', 'x', '-/'],
		['/- x', 'y-/']
	];
	for (const raw of forms)
		for (const a of signs)
			for (const b of signs)
				for (const lines of [[a + b], [a, b], ['x', a, b], [a, b, 'x']]) {
					if (!lines.some((l) => l.trim())) continue;
					const edited = editComment(raw, lines);
					assert.equal(
						commentAt([...edited, 'def x'], 0)?.end,
						edited.length,
						JSON.stringify(edited)
					);
					assert.deepEqual(textOfComment(edited), lines, JSON.stringify({ raw, edited }));
					assert.deepEqual(textOfComment(writeComment(lines)), lines);
				}
});

test('each line of a text knows where it is in the source', () => {
	const source = 'def x := 1\n/-!\na\n\nb\n-/\n-- c\n-- d\n/-! e\nf -/';
	const lines = source.split('\n');
	for (const isRead of [true, false]) {
		const { owners, lines: shown } = projectView(documentOf(source, isRead), 'english');
		assert.deepEqual(shown, ['def x := 1', 'a', '', 'b', 'c', 'd', 'e', 'f']);
		owners.forEach((o, i) =>
			assert.ok(lines[o.hybridLine].includes(shown[i]), `${i}: ${o.hybridLine}`)
		);
		assert.deepEqual(
			owners.map((o) => o.hybridLine),
			[0, 2, 3, 4, 6, 7, 8, 9]
		);
	}
});
