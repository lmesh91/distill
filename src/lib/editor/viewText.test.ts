import test from 'node:test';
import assert from 'node:assert/strict';
import { EditorState } from '@codemirror/state';
import type { ViewUpdate } from '@codemirror/view';
import { changeTo, createShownTexts, viewChangeOf } from './viewText.ts';
import {
	createUnstructuredDocument,
	projectView,
	serializeBlocks,
	type BlockDocument
} from '../document/hybridDocument.ts';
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

const typingSources = [
	'',
	'import Distill\nopen Distill Distill.English\n\ntheorem t : True := by\n  trivial',
	'import Distill\nopen Distill Distill.English\n\n/-! Prose -/\n\ntheorem t : True := by\n  trivial\n',
	'import Distill\nopen Distill Distill.English\n\n/-!\nTwo lines\nof prose\n-/\n',
	'import Distill\nopen Distill Distill.English\n\ndistill theorem self\n  Let A be a set.\n  Then A ⊆ A.\nproof\n  Let x ∈ A.\n  Therefore, x ∈ A.'
];

/**
 * An editor whose text only comes from the keys, as while somebody types. Each edit has to arrive in the
 * document, or the next one is made in a text that the document does not know, and is taken back.
 */
function typist(doc: BlockDocument, view: 'english' | 'lean') {
	const shown = createShownTexts();
	let state = EditorState.create({ doc: projectView(doc, view).text });
	return {
		text: () => state.doc.toString(),
		length: () => state.doc.length,
		projected: () => projectView(doc, view).text,
		replace(from: number, to: number, insert: string) {
			const source = serializeBlocks(doc);
			shown.remember(doc, projectView(doc, view), source);
			const transaction = state.update({ changes: { from, to, insert } });
			const change = viewChangeOf({
				startState: state,
				state: transaction.state,
				changes: transaction.changes
			} as ViewUpdate);
			const next = shown.edit(change, source);
			assert.ok(next, `the edit is not taken back: ${JSON.stringify(insert)}`);
			doc = next;
			state = transaction.state;
		}
	};
}

/** Without the spaces at the ends of lines, and a document of empty lines is empty. */
const lineEndsTrimmed = (text: string) =>
	text.trim() === '' ? '' : text.replace(/[^\S\n]+$/gm, '');

/** Document view shows a comment that somebody writes with the signs of Lean without them, where it has words. */
const withoutSigns = (projected: string, typed: string): string => {
	const shown = projected.split('\n');
	return typed
		.split('\n')
		.map((line, i) => {
			const words = line.startsWith('--') ? line.slice(line.startsWith('-- ') ? 3 : 2) : line;
			return shown[i] !== line && shown[i] === words ? words : line;
		})
		.join('\n');
};

test('a new line at the end stays when its indentation is deleted', () => {
	for (const view of ['english', 'lean'] as const)
		for (const source of typingSources.filter(Boolean)) {
			const typed = typist(createUnstructuredDocument(source), view);
			const start = typed.text();
			typed.replace(typed.length(), typed.length(), '\n  ');
			typed.replace(typed.length() - 2, typed.length(), '');
			assert.equal(typed.projected(), `${start}\n`);
			typed.replace(typed.length(), typed.length(), 'x');
			assert.equal(typed.projected(), `${start}\nx`);
		}
});

test('what is typed is what the document has, for any keys at any place', () => {
	let seed = 7;
	const below = (n: number) => {
		seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
		return (seed >>> 8) % n;
	};
	const keys = ['a', ' ', '\n', '\n  ', '  ', '-', 'Let B be a set.', '∈', '/-', '-/'];
	const runs = Number(process.env.RUNS ?? 400);
	for (let run = 0; run < runs; run++) {
		const view = below(2) ? 'english' : 'lean';
		const typed = typist(
			createUnstructuredDocument(typingSources[below(typingSources.length)]),
			view
		);
		const done: string[] = [];
		let at = below(2) ? typed.length() : below(typed.length() + 1);
		for (let k = 0; k < 12; k++) {
			const isDeletion = below(3) === 0 && at > 0;
			const from = isDeletion ? Math.max(0, at - 1 - below(3)) : at;
			const insert = isDeletion ? '' : keys[below(keys.length)];
			done.push(JSON.stringify([from, at, insert]));
			typed.replace(from, at, insert);
			at = from + insert.length;
			// While a sign of a comment is typed, the lines after it are shown as they are written.
			if (view === 'english' && typed.text().includes('/-')) continue;
			assert.equal(
				lineEndsTrimmed(typed.projected()),
				lineEndsTrimmed(
					view === 'english' ? withoutSigns(typed.projected(), typed.text()) : typed.text()
				),
				`run ${run}, ${view}: ${done.join(' ')}`
			);
		}
	}
});
