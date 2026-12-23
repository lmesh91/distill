/* eslint-disable @typescript-eslint/no-explicit-any -- buttons are widgets inside decorations */
import test from 'node:test';
import assert from 'node:assert/strict';
import { EditorState, type TransactionSpec } from '@codemirror/state';
import { projectView } from '../document/hybridDocument.ts';
import { checked, leanStep, proofDocument } from '../document/proofFixture.ts';
import type { Diagnostic } from '../lean/client.ts';
import {
	outlineField,
	outline,
	outlinesOf,
	setOutlines,
	shownAgain,
	type Part
} from './outline.ts';

const LINES = [
	'theorem t : P ∧ Q := by',
	'  have hp : P := by',
	'    intro x',
	'    have : R := by',
	'      exact r',
	'    exact this',
	'  have hq : Q := by',
	'    exact q',
	'  exact ⟨hp, hq⟩'
];
const inner = leanStep('0.1', 'We show that R.', [3, 4], leanStep('0.1.0', 'Then R.', [4, 4]));
const steps = (last = leanStep('1.0', 'Then Q.', [7, 7])) => [
	leanStep(
		'0',
		'We show that P.',
		[1, 5],
		leanStep('0.0', 'Let x.', [2, 2]),
		inner,
		leanStep('0.2', 'Then P.', [5, 5])
	),
	leanStep('1', 'We show that Q.', [6, 7], last),
	leanStep('2', 'Therefore, P and Q.', [8, 8])
];
const problem = (line: number, severity: number): Diagnostic => ({
	severity,
	message: 'something',
	range: { start: { line, character: 0 } }
});
const partsOf = (doc = proofDocument(LINES, steps()), problems: Diagnostic[] = []) =>
	outlinesOf(doc, projectView(doc, 'english'), problems)[0].parts;
const summary = (parts: Part[]) => parts.map((p) => [p.head, p.from, p.to, p.count, p.isOpen]);

test('The parts of a proof are the steps that have others inside them', () => {
	const view = projectView(proofDocument(LINES, steps()), 'english').lines;
	assert.deepEqual(view.slice(2), [
		'proof',
		'  We show that P.',
		'    Let x.',
		'    We show that R.',
		'      Then R.',
		'    Then P.',
		'  We show that Q.',
		'    Then Q.',
		'  Therefore, P and Q.'
	]);
	assert.deepEqual(summary(partsOf()), [
		[3, 4, 7, 4, false],
		[5, 6, 6, 1, false],
		[8, 9, 9, 1, false]
	]);
});

test('Steps that Lean puts on one line have parts too', () => {
	const doc = proofDocument(
		['theorem t : P ↔ Q := by', '  exact ⟨f, g⟩'],
		[
			leanStep('0', 'We show both directions.', [1, 1]),
			leanStep('1', 'First, P.', [1, 1], leanStep('1.0', 'Then Q.', [1, 1])),
			leanStep('2', 'Next, Q.', [1, 1], leanStep('2.0', 'Then P.', [1, 1]))
		]
	);
	assert.deepEqual(summary(partsOf(doc)), [
		[4, 5, 5, 1, false],
		[6, 7, 7, 1, false]
	]);
});

test('A part with something wrong or unproved in it is never folded', () => {
	const isOpen = (parts: Part[]) => parts.map((p) => p.isOpen);
	const withLast = (change: object) =>
		proofDocument(LINES, steps({ ...leanStep('1.0', 'Then Q.', [7, 7]), ...change }));
	assert.deepEqual(isOpen(partsOf(withLast({ admitted: true }))), [false, false, true]);
	assert.deepEqual(isOpen(partsOf(withLast({ kind: 'gap' }))), [false, false, true]);
	assert.deepEqual(isOpen(partsOf(withLast({ kind: 'opaque' }))), [false, false, true]);
	assert.deepEqual(isOpen(partsOf(undefined, [problem(6, 1)])), [true, true, false]);
	assert.deepEqual(
		isOpen(partsOf(undefined, [problem(6, 2)])),
		[false, false, false],
		'only style'
	);
	const unfinished = proofDocument(LINES, steps(), { ...checked, status: 'partial' });
	assert.deepEqual(isOpen(partsOf(unfinished, [problem(6, 2)])), [true, true, false]);
});

/** The lines on screen of an editor that shows the proof as an outline. */
function openOutline() {
	const doc = proofDocument(LINES, steps());
	const proj = projectView(doc, 'english');
	let state = EditorState.create({ doc: proj.text, extensions: [outline] });
	const press = () => {
		const [button] = buttons('Outline');
		state = state.update({ effects: button.effect }).state;
	};
	const buttons = (label: string) => {
		const found: any[] = [];
		state.field(outlineField).decorations.between(0, state.doc.length, (_f, _t, d) => {
			if (d.spec.widget.label.includes(label)) found.push(d.spec.widget);
		});
		return found;
	};
	const apply = (spec: TransactionSpec) => (state = state.update(spec).state);
	const shown = () => {
		const hidden: Array<[number, number]> = [];
		state.field(outlineField).decorations.between(0, state.doc.length, (from, to) => {
			if (to > from) hidden.push([state.doc.lineAt(from).number, state.doc.lineAt(to).number]);
		});
		return state.doc
			.toString()
			.split('\n')
			.filter((_, i) => !hidden.some(([a, b]) => i + 1 > a && i + 1 <= b))
			.slice(3)
			.map((l) => l.trim());
	};
	apply({ effects: setOutlines.of(outlinesOf(doc, proj)) });
	press();
	const lineStart = (n: number) => state.doc.line(n + 1).from;
	return { doc, proj, apply, buttons, press, shown, lineStart, text: () => state.doc.toString() };
}
const MAIN = ['We show that P.', 'We show that Q.', 'Therefore, P and Q.'];

test('The outline keeps the main line, and each part opens by itself', () => {
	const page = openOutline();
	assert.deepEqual(page.shown(), MAIN);
	assert.equal(page.text(), page.proj.text, 'the text is the same');
	assert.deepEqual(
		page.buttons('▸').map((b) => b.label),
		['▸ 4 steps', '▸ 1 step']
	);
	page.apply({ effects: page.buttons('▸ 4')[0].effect });
	assert.deepEqual(page.shown(), [
		'We show that P.',
		'Let x.',
		'We show that R.',
		'Then P.',
		'We show that Q.',
		'Therefore, P and Q.'
	]);
	page.apply({ effects: page.buttons('▾ 4')[0].effect });
	assert.deepEqual(page.shown(), MAIN);
	page.press();
	assert.equal(page.shown().length, 8);
});

test('The cursor and edits open the part that they go into, and nothing else does', () => {
	const into = openOutline();
	into.apply({ selection: { anchor: into.lineStart(9) + 3 } });
	assert.deepEqual(into.shown(), [MAIN[0], MAIN[1], 'Then Q.', MAIN[2]]);

	const past = openOutline();
	past.apply({ selection: { anchor: past.lineStart(10) } });
	past.apply({ selection: { anchor: 0, head: past.text().length } });
	past.apply({ changes: { from: past.lineStart(8), insert: ' ' } });
	assert.equal(past.shown().length, 3);

	const newLine = openOutline();
	const end = newLine.lineStart(9) - 1;
	newLine.apply({
		changes: { from: end, insert: '\n    Let y.' },
		selection: { anchor: end + 11 }
	});
	assert.deepEqual(newLine.shown().slice(1), [MAIN[1], 'Let y.', 'Then Q.', MAIN[2]]);

	const deleted = openOutline();
	const at = deleted.lineStart(9) - 1;
	deleted.apply({ changes: { from: at, to: at + 1 } });
	assert.ok(
		deleted.text().includes('Then Q.'),
		'Delete before a folded part removes one character'
	);
	assert.deepEqual(
		deleted.buttons('▸').map((b) => b.label),
		['▸ 4 steps']
	);
});

test('A folded part opens when something in it goes wrong, and stays open', () => {
	const page = openOutline();
	const outlines = (problems: Diagnostic[]) => outlinesOf(page.doc, page.proj, problems);
	page.apply({ effects: setOutlines.of(outlines([problem(9, 1)])) });
	assert.deepEqual(page.shown(), [MAIN[0], MAIN[1], 'Then Q.', MAIN[2]]);
	page.apply({ effects: setOutlines.of(outlines([])) });
	assert.equal(page.shown().length, 4);
	// The page shows the same text again after an answer from Lean.
	page.apply({
		changes: { from: 0, to: page.text().length, insert: page.proj.text },
		annotations: shownAgain.of(true)
	});
	page.apply({ effects: setOutlines.of(outlines([])) });
	assert.equal(page.shown().length, 4);
});
