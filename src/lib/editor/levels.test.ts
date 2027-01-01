import test from 'node:test';
import assert from 'node:assert/strict';
import { EditorState, type TransactionSpec } from '@codemirror/state';
import type { EditorView } from '@codemirror/view';
import type { InteractiveStep } from '../lean/client.ts';
import { projectView, type BlockDocument } from '../document/hybridDocument.ts';
import { proofTrees, withFold, type Fold } from '../document/levels.ts';
import { checked, detailOf, leanStep, lineSpan, proofDocument } from '../document/proofFixture.ts';
import {
	ClosedWidget,
	levels,
	MarkWidget,
	PassageWidget,
	ProofWidget,
	setTrees
} from './levels.ts';

const LINES = [
	'theorem t : P ∧ Q := by',
	'  have hp : P := by',
	'    intro x',
	'    have : R := by',
	'      exact r',
	'    exact this',
	'  have hq : Q := by',
	'    exact q',
	'  exact ⟨hp, hq⟩',
	'  done'
];
const inner = leanStep('0.1', 'We show that R.', [3, 4], leanStep('0.1.0', 'Then R.', [4, 4]));
const reason = detailOf(leanStep('2.0', 'Because of both.', [8, 8]));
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
	leanStep('2', 'Therefore, P and Q.', [8, 8], reason),
	leanStep('3', 'We are done.', [9, 9])
];

/** An editor with a proof, and the page around it that keeps what is open. */
function open() {
	let doc: BlockDocument = proofDocument(LINES, STEPS);
	const proj = projectView(doc, 'english');
	const folds: Fold[] = [];
	const fold = (f: Fold) => {
		folds.push(f);
		doc = { ...doc, folds: withFold(doc.folds, proofTrees(doc, proj), f) };
		apply({ effects: setTrees.of(proofTrees(doc, proj)) });
	};
	const { field, extension } = levels(fold);
	let state = EditorState.create({ doc: proj.text, extensions: [extension] });
	const apply = (spec: TransactionSpec) => (state = state.update(spec).state);
	const drawn = <T>(kind: new (...args: never[]) => T): T[] => {
		const found: T[] = [];
		state.field(field).decorations.between(0, state.doc.length, (_f, _t, { spec }) => {
			if (spec.widget instanceof kind) found.push(spec.widget);
		});
		return found;
	};
	/** The rows of the page: what is hidden is left out, and lines of one paragraph are one. */
	const shown = () => {
		const { doc } = state;
		let [text, at] = ['', 0];
		state.field(field).decorations.between(0, doc.length, (from, to, { spec }) => {
			if (to <= from || !spec.widget) return;
			text += doc.sliceString(at, from) + (spec.widget instanceof ClosedWidget ? '' : ' ');
			at = to;
		});
		const rows = (text + doc.sliceString(at)).split('\n').map((l) => l.trim());
		return rows.slice(rows.indexOf('proof') + 1);
	};
	apply({ effects: setTrees.of(proofTrees(doc, proj)) });
	return {
		proj,
		folds,
		apply,
		drawn,
		shown,
		parts: () => drawn(MarkWidget).filter((m) => m.of.kind === 'part'),
		lineStart: (n: number) => state.doc.line(n + 1).from,
		entered: () => [...state.field(field).entered],
		text: () => state.doc.toString()
	};
}
const WRITTEN = [
	'We show that P.',
	'Let x.',
	'We show that R.',
	'Then R.',
	'Then P.',
	'We show that Q.',
	'Then Q.',
	'Therefore, P and Q. We are done.'
];
const CLOSED = ['We show that P.', 'We show that Q.', 'Therefore, P and Q. We are done.'];
function closed() {
	const page = open();
	page.drawn(ProofWidget)[0].set('closed');
	return page;
}

test('The page has the text of the author, with a mark for each part, each explanation and the proof', () => {
	const page = open();
	assert.deepEqual(page.shown(), WRITTEN);
	assert.deepEqual(
		page.drawn(MarkWidget).map((m) => [m.of.kind, m.of.isOpen]),
		[
			['proof', true],
			['part', true],
			['part', true],
			['part', true],
			['explanation', false]
		]
	);
	assert.deepEqual(page.drawn(PassageWidget), []);
});

test('A mark closes and opens what it belongs to, and the text stays the same', () => {
	const page = open();
	page.parts()[2].toggle();
	assert.deepEqual(page.shown(), WRITTEN.toSpliced(6, 1));
	page.parts()[2].toggle();
	assert.deepEqual(page.shown(), WRITTEN);
	page.drawn(MarkWidget).at(-1)!.toggle();
	assert.equal(page.drawn(PassageWidget).length, 1);
	page.drawn(MarkWidget)[0].toggle();
	assert.deepEqual(page.shown(), CLOSED);
	page.drawn(ProofWidget)[0].set('written');
	assert.deepEqual(page.shown(), WRITTEN);
	assert.equal(page.drawn(PassageWidget).length, 0);
	assert.equal(page.text(), page.proj.text);
});

test('The cursor and edits open the part that they go into, and nothing else does', () => {
	const into = closed();
	into.apply({ selection: { anchor: into.lineStart(9) + 3 } });
	assert.deepEqual(into.shown(), [CLOSED[0], CLOSED[1], 'Then Q.', CLOSED[2]]);
	assert.equal(into.entered().length, 1, 'the page hears of it');

	const past = closed();
	past.apply({ selection: { anchor: past.lineStart(10) } });
	past.apply({ selection: { anchor: 0, head: past.text().length } });
	past.apply({ changes: { from: past.lineStart(8), insert: ' ' } });
	assert.deepEqual(past.shown(), CLOSED);

	const newLine = closed();
	const end = newLine.lineStart(9) - 1;
	newLine.apply({
		changes: { from: end, insert: '\n    Let y.' },
		selection: { anchor: end + 11 }
	});
	assert.deepEqual(newLine.shown().slice(1), [CLOSED[1], 'Let y.', 'Then Q.', CLOSED[2]]);

	const deleted = closed();
	const at = deleted.lineStart(9) - 1;
	deleted.apply({ changes: { from: at, to: at + 1 } });
	assert.ok(
		deleted.text().includes('Then Q.'),
		'Delete before a closed part removes one character'
	);
	assert.equal(deleted.shown()[0], CLOSED[0]);
	assert.ok(deleted.shown()[1].includes('Then Q.'));
});

test('A line that the author begins stays a line until the cursor leaves it', () => {
	const page = open();
	const before = page.lineStart(11) - 1;
	page.apply({ changes: { from: before, insert: '\n  So' }, selection: { anchor: before + 5 } });
	assert.deepEqual(page.shown().slice(-2), ['Therefore, P and Q.', 'So We are done.']);
});

test('What is about another text than the one in the editor is not drawn', () => {
	const page = closed();
	const tree = proofTrees(proofDocument(LINES, STEPS), page.proj);
	page.apply({ changes: { from: 0, to: page.text().length, insert: 'distill theorem t' } });
	page.apply({ effects: setTrees.of(tree) });
	assert.equal(page.drawn(MarkWidget).length, 0);
	page.apply({ changes: { from: 0, to: page.text().length, insert: page.proj.text } });
	page.apply({ effects: setTrees.of(tree) });
	assert.equal(page.drawn(MarkWidget).length, 5);
});

test('The buttons of a proof are drawn again when it gets its first explanation', () => {
	const line = (steps: InteractiveStep[]) => {
		const doc = proofDocument(LINES, steps);
		return new ProofWidget(proofTrees(doc, projectView(doc, 'english'))[0], () => {});
	};
	const without = STEPS.map((s) =>
		s.id === '2' ? { ...s, children: [], hasExpansion: false } : s
	);
	assert.ok(!line(without).eq(line(STEPS)));
	assert.ok(line(STEPS).eq(line(STEPS)));
});

test('An explanation that is written into the proof takes the place of its sentence, as an edit of the author', () => {
	const line = 3;
	const step = (id: string, english: string, from: number, ...children: InteractiveStep[]) => ({
		...leanStep(id, english, [line, line], ...children),
		leanSpans: [
			{ startLine: line, startChar: from, endLine: line, endChar: from + english.length }
		],
		kind: 'have' as const,
		isCovered: true,
		sourceMode: 'english' as const
	});
	const reasons = ['So R.', 'Because of R, Q.'].map((s, i) =>
		detailOf(leanStep(`d${i}`, s, [line, line]))
	);
	const doc = proofDocument(
		[
			'import Distill',
			'open Distill Distill.English',
			'distill theorem t',
			'  Then P. Then Q. So P and Q.'
		],
		[step('0', 'Then P.', 2), step('1', 'Then Q.', 10, ...reasons), step('2', 'So P and Q.', 18)],
		checked,
		undefined,
		{
			span: lineSpan(2, 3),
			headerSpan: lineSpan(2),
			bodySpan: lineSpan(3),
			headerOrigin: 'english',
			englishHeader: null
		}
	);
	const proj = projectView(doc, 'english');
	const { field, extension } = levels(() => {});
	let state = EditorState.create({ doc: proj.text, extensions: [extension] });
	const view = {
		get state() {
			return state;
		},
		dispatch: (spec: TransactionSpec) => {
			assert.equal(spec.userEvent, 'input');
			state = state.update(spec).state;
		},
		focus: () => {}
	} as unknown as EditorView;
	const [tree] = proofTrees(doc, proj);
	const [{ id }] = tree.explanations;
	const opened = {
		...doc,
		folds: withFold(undefined, [tree], { kind: 'explanation', id, isOpen: true })
	};
	view.dispatch({ effects: setTrees.of(proofTrees(opened, proj)), userEvent: 'input' });
	const widgets: PassageWidget[] = [];
	state.field(field).decorations.between(0, state.doc.length, (_f, _t, { spec }) => {
		if (spec.widget instanceof PassageWidget) widgets.push(spec.widget);
	});
	assert.equal(widgets.length, 1);
	widgets[0].write!(view);
	assert.ok(
		state.doc.toString().endsWith('\n  Then P. So R.\n  Because of R, Q. So P and Q.'),
		state.doc.toString()
	);
	// The places of the tree are about the text before, so a second click does nothing.
	const after = state.doc.toString();
	widgets[0].write!(view);
	assert.equal(state.doc.toString(), after);
});

test('Who types after the heading of a closed part opens it, and who types before the part does not', () => {
	const after = closed();
	const end = after.lineStart(3) + '  We show that P.'.length;
	after.apply({
		changes: { from: end, insert: ' ' },
		selection: { anchor: end + 1 },
		userEvent: 'input'
	});
	assert.equal(after.entered().length, 1);
	assert.ok(after.shown().includes('Let x.'));
	const before = closed();
	const start = before.lineStart(3) + 2;
	before.apply({
		changes: { from: start, insert: 'X' },
		selection: { anchor: start + 1 },
		userEvent: 'input'
	});
	assert.deepEqual(before.entered(), []);
});
