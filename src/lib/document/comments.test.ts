import test from 'node:test';
import assert from 'node:assert/strict';
import {
	commentAt,
	editComment,
	textOfComment,
	withoutComments,
	writeComment
} from './comments.ts';
import {
	applyBlockOp,
	mapViewChangeToOp,
	projectView,
	serializeBlocks,
	type BlockDocument
} from './hybridDocument.ts';
import { createUnstructuredDocument } from './types.ts';
import { linesOfBlock, parseTopLevelBlocks } from './serialize.ts';

const commandWords = ['theorem', 'def', 'open', 'conjecture', '#check'];

/** A document as it is before Lean has answered, or after that */
const documentOf = (source: string, isRead: boolean): BlockDocument =>
	isRead
		? { structuredFromLean: true, commandWords, blocks: parseTopLevelBlocks(source.split('\n')) }
		: { ...createUnstructuredDocument(source), commandWords };

/** Type `text` key by key at a place of Document view, and give the source. At `¦` in the text, Lean answers. */
function typed(source: string, line: number, text: string, isRead = true, column?: number): string {
	let doc = documentOf(source, isRead);
	let lines = [...projectView(doc, 'english').lines];
	let at = line;
	let col = column ?? lines[at].length;
	for (const key of text) {
		if (key === '¦') {
			const blocks = parseTopLevelBlocks(serializeBlocks(doc).split('\n'), {
				typedIn: doc.blocks
					.flatMap(linesOfBlock)
					.map((l) => (l.origin === 'signs' ? undefined : l.origin))
			});
			doc = { structuredFromLean: true, commandWords, blocks };
			continue;
		}
		const from = at;
		const rest = lines[at].slice(col);
		if (key === '\n') {
			lines[at] = lines[at].slice(0, col);
			lines.splice(++at, 0, rest);
			col = 0;
		} else lines[at] = lines[at].slice(0, col++) + key + rest;
		const op = mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), {
			fromLine: from,
			toLineExclusive: from + 1,
			replacementLines: lines.slice(from, at + 1),
			fullText: lines.join('\n')
		});
		if (op) doc = applyBlockOp(doc, op);
		assert.deepEqual(projectView(doc, 'english').lines, lines, `after ${JSON.stringify(key)}`);
		lines = [...lines];
	}
	return serializeBlocks(doc);
}

const below = 'import Lean\n\n\n\ndef x := 1';

for (const isRead of [true, false]) {
	const type = (source: string, line: number, text: string, column?: number) =>
		typed(source, line, text, isRead, column);
	const after = (text: string) => type(below, 2, text);
	const at = (comment: string) => `import Lean\n\n${comment}\n\ndef x := 1`;
	const when = isRead ? 'after Lean has answered' : 'before Lean answers';

	test(`words outside of a declaration become comments, ${when}`, () => {
		assert.equal(after('Some facts about sets.'), at('-- Some facts about sets.'));
		assert.equal(after('# Sets'), at('/- # Sets -/'));
		assert.equal(after('One line\nand another.'), at('-- One line\n-- and another.'));
		assert.equal(after('A paragraph.\n\nThe next one.'), at('-- A paragraph.\n\n-- The next one.'));
		assert.equal(after('It is $x$.\n'), at('-- It is $x$.\n'));
		assert.equal(after('|A| is its size.'), at('-- |A| is its size.'));
		assert.equal(after('a\n  b'), at('-- a\n--   b'));
	});

	test(`a command stays a command, also one that the author has made, ${when}`, () => {
		assert.equal(after('theorem a : True := trivial'), at('theorem a : True := trivial'));
		assert.equal(after('conjecture "it holds"'), at('conjecture "it holds"'));
		assert.equal(after('#check Nat'), at('#check Nat'));
		// A word can start as one, or become one, also if Lean answers in the middle.
		assert.equal(after('defining words is hard'), at('-- defining words is hard'));
		assert.equal(after('def¦ining'), at('-- defining'));
		assert.equal(after('theo¦rem a : True := trivial'), at('theorem a : True := trivial'));
		assert.equal(after('Sets.\ntheorem a : True := x'), at('-- Sets.\ntheorem a : True := x'));
	});

	test(`code that goes on at the margin stays code, ${when}`, () => {
		for (const code of [
			'theorem t : True :=\ntrivial',
			'structure S where\na : Nat',
			'instance : Inhabited Nat :=\n⟨0⟩',
			'variable\n{a : Nat}',
			'#eval\n1 + 1',
			'def f (a :\nNat) := a',
			'def f : Nat → Nat\n| 0 => 1\n| n => n',
			'@[simp]\nfoo'
		]) {
			assert.equal(after(code), at(code));
			assert.equal(type('def x := 1\n', 1, `\n${code}\n`), `def x := 1\n\n${code}\n`);
		}
		assert.equal(
			type('def x := 1\n', 1, '\n/-! # A\n\ntext\n-/'),
			'def x := 1\n\n/-! # A\n\ntext\n-/'
		);
		assert.equal(after('open Nat\nWords.'), at('open Nat\n-- Words.'));
		for (const comment of [
			'/- a\nopen Nat',
			'/-\n- a\n-/',
			'-- a',
			'-- a\n-- b',
			'/- a /- b -/ c -/'
		])
			assert.equal(after(comment), at(comment));
	});

	test(`a comment stays one, whatever is written in it, ${when}`, () => {
		for (const [source, line, key, now] of [
			['-- def old := 1', 0, '2', '-- def old := 12'],
			['-- open sets', 0, ' are nice', '-- open sets are nice'],
			['/- a\ntheorem old := x\nb -/', 1, 'y', '/- a\ntheorem old := xy\nb -/'],
			['-- see\n-- /- b', 1, 'c', '-- see\n-- /- bc'],
			['/-! See\n|x| < 1\n@[simp] -/', 1, '0', '/-! See\n|x| < 10\n@[simp] -/'],
			['/-! # A -/', 0, '!', '/-! # A! -/']
		] as const)
			assert.equal(type(`${source}\n\ndef x := 1`, line, key), `${now}\n\ndef x := 1`);
		// Once the author goes on somewhere else, words are a comment, too.
		assert.equal(after('open¦ness\ntheo\nx'), at('-- openness\n-- theo\n-- x'));
	});

	test(`text can stand anywhere, since Lean does not read it, ${when}`, () => {
		assert.equal(type('\nimport Lean', 0, '# My homework'), '/- # My homework -/\nimport Lean');
	});

	test(`a comment changes nothing for the code below it, ${when}`, () => {
		for (const code of [
			'structure S where\n  a : Nat\n  /- c -/\n  b : Nat',
			'theorem t : True ∧ True := by\n  constructor\n  /- first -/\n  · trivial\n  · trivial',
			'def f : Nat → Nat\n| 0 => 1\n-- mid\n| _ => 2',
			'theorem t : 1 = 1 := by\n-- idea\n  rfl'
		])
			assert.equal(after(code), at(code));
		const english = 'distill theorem q\n  1 = 1.\nproof\n  /- idea -/\n  Clearly, 1 = 1.';
		assert.ok(after(english).includes(english));
	});

	test(`text ends code that stands at the margin, ${when}`, () => {
		const proof = 'theorem t : 1 = 1 := by\nrfl';
		assert.equal(
			after(`${proof}\n\n# Next\n\nThis is a remark.\n\n- item`),
			at(`${proof}\n\n/- # Next -/\n\n-- This is a remark.\n\n/- - item -/`)
		);
	});

	test(`code that is not over goes on below an empty line, ${when}`, () => {
		for (const code of [
			'theorem a : True :=\n\ntrivial',
			'def x := (1,\n\n2)',
			'def u := "a\n\nPrints it"',
			'open Nat (add\nsub)',
			'inductive A\n| a\n\n| b',
			'def f : Nat → Nat\n| 0 => 1\n\n-- c\n| _ => 2',
			'theorem t : 1 = 1 ∧ True := by\nconstructor\n\nall_goals trivial',
			'def x := Id.run do\nlet a := 1\n\nlet b := 2\nreturn a + b',
			'def f (n : Nat) : Nat := g n\n\ntermination_by n',
			'example : ‹Nat› = 1\n\n:= rfl',
			'syntax "conj " str : command\n\nconj "a"'
		])
			assert.equal(after(code), at(code));
	});

	test(`a comment that is typed with its signs has them once, ${when}`, () => {
		for (const comment of ['-- a', '/- a -/', '/-! # A -/'])
			assert.equal(after(`${comment}\n\nNext one`), at(`${comment}\n\n-- Next one`));
		assert.equal(
			after('@[simp]\n-- why\ntheorem t : True := trivial'),
			at('@[simp]\n-- why\ntheorem t : True := trivial')
		);
	});

	test(`a block of code is text, whatever is in it, ${when}`, () => {
		const code = '```lean\ntheorem a : True := trivial\n\nend\n```';
		assert.equal(after(code), at(`/-\n${code}\n-/`));
		// Lines that somebody types one under the other are one comment, once Lean has read the file.
		assert.equal(
			after(`Look:\n${code}\nSo.`),
			at(isRead ? `/-\nLook:\n${code}\n-/\n-- So.` : `-- Look:\n/-\n${code}\n-/\n-- So.`)
		);
		const formula = '$$\nx\n= y\n$$';
		assert.equal(after(formula), at(`/-\n${formula}\n-/`));
		assert.equal(
			type('def x := 1\n', 1, 'Done.\n\n```\ndef\n```'),
			'def x := 1\nDone.\n\n/-\n```\ndef\n```\n-/'
		);
	});

	test(`a comment keeps the form that its author gave it, ${when}`, () => {
		const form = (source: string, line: number, text: string) =>
			type(`${source}\ndef x := 1`, line, text).replace(/\ndef x := 1$/, '');
		assert.equal(form('-- one\n-- two', 1, '!\nthree'), '-- one\n-- two!\n-- three');
		assert.equal(form('/- one -/', 0, '!'), '/- one! -/');
		assert.equal(form('/-! one\ntwo -/', 1, '!'), '/-! one\ntwo! -/');
		assert.equal(form('--one', 0, '!'), '-- one!');
		assert.equal(form('/-!\n# one\ntwo\n-/', 0, '!'), '/-!\n# one!\ntwo\n-/');
	});
}

test('what is left of a comment after a deletion over its start is still one', () => {
	for (const isRead of [true, false]) {
		const doc = documentOf('def y := 1\n-- old: theorem foo : False := sorry', isRead);
		const op = mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), {
			fromLine: 0,
			toLineExclusive: 2,
			replacementLines: ['theorem foo : False := sorry'],
			fullText: 'theorem foo : False := sorry'
		});
		assert.equal(serializeBlocks(applyBlockOp(doc, op!)), '-- theorem foo : False := sorry');
	}
});

test('a deletion over the end of a comment leaves the comment', () => {
	for (const isRead of [true, false]) {
		const doc = documentOf('-- open sets\n-- end of it\n\ndef x := 1', isRead);
		const op = mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), {
			fromLine: 1,
			toLineExclusive: 4,
			replacementLines: ['end of 1'],
			fullText: 'open sets\nend of 1'
		});
		assert.equal(serializeBlocks(applyBlockOp(doc, op!)), '-- open sets\n-- end of 1');
	}
});

test('the source without its comments', () => {
	const lines = [
		'-- theorem a',
		'/- def b',
		'-/ def c',
		'/-- d -/',
		'def e /- f -/',
		'/- g',
		'def h'
	];
	assert.deepEqual(withoutComments(lines), ['', '', ' def c', '/-- d -/', 'def e /- f -/', '', '']);
});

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
