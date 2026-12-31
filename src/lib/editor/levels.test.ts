import test from 'node:test';
import assert from 'node:assert/strict';
import { EditorState, type TransactionSpec } from '@codemirror/state';
import { projectView } from '../document/hybridDocument.ts';
import { changeLevel, proofLevels, type LevelChange } from '../document/levels.ts';
import { leanStep, proofDocument } from '../document/proofFixture.ts';
import { LevelControl, levels, PartWidget, setLevels } from './levels.ts';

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
const STEPS = [
	leanStep(
		'0',
		'We show that P.',
		[1, 5],
		leanStep('0.0', 'Let x.', [2, 2]),
		inner,
		leanStep('0.2', 'Then P.', [5, 5])
	),
	leanStep('1', 'We show that Q.', [6, 7], leanStep('1.0', 'Then Q.', [7, 7])),
	leanStep('2', 'Therefore, P and Q.', [8, 8])
];

/** The lines on screen of an editor whose proof has all of its parts closed. */
function openOutline() {
	let doc = proofDocument(LINES, STEPS);
	const proj = projectView(doc, 'english');
	const entered: string[] = [];
	const change = (c: LevelChange) => {
		doc = changeLevel(doc, proofLevels(doc, proj), c);
		apply({ effects: setLevels.of(proofLevels(doc, proj)) });
	};
	const { field, extension } = levels(change);
	let state = EditorState.create({ doc: proj.text, extensions: [extension] });
	const apply = (spec: TransactionSpec) => {
		state = state.update(spec).state;
		entered.push(...state.field(field).entered);
	};
	const widgets = () => {
		const found: unknown[] = [];
		state.field(field).decorations.between(0, state.doc.length, (_f, _t, d) => {
			found.push(d.spec.widget);
		});
		return found;
	};
	const control = () => widgets().find((w) => w instanceof LevelControl)!;
	const triangles = () =>
		widgets().filter((w): w is PartWidget => w instanceof PartWidget && w.place === 'mark');
	const shown = () => {
		const hidden: Array<[number, number]> = [];
		state.field(field).decorations.between(0, state.doc.length, (from, to) => {
			if (to > from) hidden.push([state.doc.lineAt(from).number, state.doc.lineAt(to).number]);
		});
		return state.doc
			.toString()
			.split('\n')
			.filter((_, i) => !hidden.some(([a, b]) => i + 1 > a && i + 1 <= b))
			.slice(3)
			.map((l) => l.trim());
	};
	apply({ effects: setLevels.of(proofLevels(doc, proj)) });
	control().go(control().proof.top);
	const lineStart = (n: number) => state.doc.line(n + 1).from;
	return {
		proj,
		apply,
		control,
		triangles,
		entered,
		shown,
		lineStart,
		text: () => state.doc.toString()
	};
}
const MAIN = ['We show that P.', 'We show that Q.', 'Therefore, P and Q.'];
const closedCounts = (page: ReturnType<typeof openOutline>) =>
	page
		.triangles()
		.filter((t) => t.part.isClosed)
		.map((t) => t.part.count);

test('The first level keeps the main line, and each part opens by itself', () => {
	const page = openOutline();
	assert.deepEqual(page.shown(), MAIN);
	assert.equal(page.text(), page.proj.text, 'the text is the same');
	assert.deepEqual(closedCounts(page), [4, 1]);
	page.triangles()[0].toggle();
	assert.deepEqual(page.shown(), [
		'We show that P.',
		'Let x.',
		'We show that R.',
		'Then P.',
		'We show that Q.',
		'Therefore, P and Q.'
	]);
	page.triangles()[0].toggle();
	assert.deepEqual(page.shown(), MAIN);
	page.control().go(page.control().proof.written);
	assert.equal(page.shown().length, 8);
	assert.equal(
		page.triangles().length,
		0,
		'the proof as it was written has no triangles for parts'
	);
});

test('The cursor and edits open the part that they go into, and nothing else does', () => {
	const into = openOutline();
	into.apply({ selection: { anchor: into.lineStart(9) + 3 } });
	assert.deepEqual(into.shown(), [MAIN[0], MAIN[1], 'Then Q.', MAIN[2]]);
	assert.equal(into.entered.length, 1, 'the page hears of it');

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
		'Delete before a closed part removes one character'
	);
	assert.deepEqual(closedCounts(deleted), [4]);
});
