import test from 'node:test';
import assert from 'node:assert/strict';
import type { Diagnostic, InteractiveStep, ProofPart, TextPart } from '../lean/client.ts';
import { changeLevel, proofLevels, toLoad, type Part, type ProofLevels } from './levels.ts';
import { checked, detailOf, leanStep, lineSpan, proofDocument } from './proofFixture.ts';
import {
	applyBlockOp,
	mapViewChangeToOp,
	projectView,
	serializeBlocks,
	type BlockDocument
} from './hybridDocument.ts';

/* ── A proof whose parts are indented ── */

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
const levelsOf = (doc: BlockDocument, problems: Diagnostic[] = []): ProofLevels =>
	proofLevels(doc, projectView(doc, 'english'), problems)[0];
const partsOf = (doc = proofDocument(LINES, steps()), problems: Diagnostic[] = []) =>
	levelsOf(doc, problems).parts;
const summary = (parts: Part[]) =>
	parts.map((p) => [p.hidden.from.line, p.hidden.to.line, p.count, p.depth, p.status]);

test('Steps that have others inside them are parts, each inside of those around it', () => {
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
		[3, 7, 4, 0, 'shown'],
		[5, 6, 1, 1, 'shown'],
		[8, 9, 1, 0, 'shown']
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
		[4, 5, 1, 0, 'shown'],
		[6, 7, 1, 0, 'shown']
	]);
});

test('A part has the worst status of what is in it, however deep that is', () => {
	const statuses = (parts: Part[]) => parts.map((p) => p.status);
	const withLast = (change: object) =>
		proofDocument(LINES, steps({ ...leanStep('1.0', 'Then Q.', [7, 7]), ...change }));
	const fine = ['shown', 'shown'];
	assert.deepEqual(statuses(partsOf(withLast({ admitted: true }))), [...fine, 'open']);
	assert.deepEqual(statuses(partsOf(withLast({ kind: 'gap' }))), [...fine, 'open']);
	assert.deepEqual(statuses(partsOf(withLast({ kind: 'opaque' }))), [...fine, 'unexplained']);
	assert.deepEqual(statuses(partsOf(withLast({ verifiedGivenAdmitted: [1] }))), [...fine, 'given']);
	assert.deepEqual(statuses(partsOf(undefined, [problem(6, 1)])), ['error', 'error', 'shown']);
	assert.deepEqual(statuses(partsOf(undefined, [problem(6, 2)])), [...fine, 'shown'], 'only style');
	const unfinished = proofDocument(LINES, steps(), { ...checked, status: 'partial' });
	assert.deepEqual(statuses(partsOf(unfinished, [problem(6, 2)])), ['open', 'open', 'shown']);
});

/* ── A proof that goes through its parts in one list of sentences ── */

const text = (words: string): TextPart[] => [{ kind: 'text', text: words }];
/** What a file with English in it begins with. */
const TOP = ['import Distill', 'open Distill Distill.English', 'distill theorem t'];
/** The sentences of a proof in English, a line for each paragraph. */
const paragraphs = (lines: string[][]) => ({
	lines: [...TOP, ...lines.map((l) => `  ${l.join(' ')}`)],
	steps: lines.flatMap((sentences, i) => {
		let at = 2;
		return sentences.map((s, j): InteractiveStep => {
			const line = i + TOP.length;
			const span = { startLine: line, startChar: at, endLine: line, endChar: at + s.length };
			at += s.length + 1;
			const why = detailOf({
				...leanStep(`d${i}.${j}`, `Reason of ${s}`, [line, line]),
				leanSource: 'omega'
			});
			return {
				...leanStep(`s${i}.${j}`, s, [line, line], why),
				leanSpans: [span],
				sourceMode: 'english'
			};
		});
	})
});
const part = (ids: string[], says: string, more: Partial<ProofPart> = {}): ProofPart => ({
	steps: ids,
	hasHeading: false,
	lead: [],
	shown: text(`We have that ${says}.`),
	announced: text(`We show that ${says}.`),
	isFinished: true,
	children: [],
	...more
});
const PROOF = [
	['Suppose Q.', 'Then P.'],
	['Conversely, suppose P.'],
	['Case 1: A.', 'Then Q.'],
	['Case 2: B.', 'Then R.', 'So Q.']
];
const PARTS = [
	part(['s0.0', 's0.1'], 'if Q then P', { lead: text('We show both directions.') }),
	part(['s1.0', 's2.0', 's2.1', 's3.0', 's3.1', 's3.2'], 'if P then Q', {
		children: [
			part(['s2.0', 's2.1'], 'Q', { hasHeading: true }),
			part(['s3.0', 's3.1', 's3.2'], 'Q', { hasHeading: true })
		]
	})
];
const directions = (
	proof = PROOF,
	parts = PARTS,
	verification = checked,
	before?: BlockDocument,
	change: (steps: InteractiveStep[]) => InteractiveStep[] = (s) => s
) => {
	const { lines, steps } = paragraphs(proof);
	return proofDocument(lines, change(steps), verification, before, {
		span: lineSpan(2, lines.length - 1),
		headerSpan: lineSpan(2),
		bodySpan: lineSpan(TOP.length, lines.length - 1),
		headerOrigin: 'english',
		englishHeader: null,
		parts
	});
};
const go = (doc: BlockDocument, by: 'less' | 'more', times = 1): BlockDocument =>
	times === 0
		? doc
		: go(
				changeLevel(doc, [levelsOf(doc)], {
					kind: 'set',
					declId: 'decl:t',
					to: levelsOf(doc)[by]!
				}),
				by,
				times - 1
			);

test('Directions and cases are parts, from the first sentence to the last one', () => {
	const at = ({ hidden: { from, to } }: Part) => [
		[from.line, from.character],
		[to.line, to.character]
	];
	const { parts, line } = levelsOf(directions());
	assert.equal(line, 2);
	assert.deepEqual(parts.map(at), [
		[
			[3, 2],
			[3, 20]
		],
		[
			[4, 2],
			[6, 26]
		],
		// The heading of a case stays.
		[
			[5, 12],
			[5, 20]
		],
		[
			[6, 12],
			[6, 26]
		]
	]);
	assert.deepEqual(
		parts.map((p) => p.depth),
		[0, 0, 1, 1]
	);
});

test('Each level opens the next layer of the tree, and one that opens nothing new is left out', () => {
	let doc = directions();
	const source = serializeBlocks(doc);
	assert.equal(levelsOf(doc).label, 'As written');
	assert.ok(!levelsOf(doc).isMarked, 'a proof is first shown as it was written');
	doc = go(doc, 'less', 2);
	const labels = [];
	const closed = [];
	const seen = [];
	for (;;) {
		const now = levelsOf(doc);
		labels.push(now.label);
		closed.push(now.parts.filter((p) => p.isClosed).length);
		seen.push(projectView(doc, 'english').lines.length);
		assert.equal(serializeBlocks(doc), source, 'the text is the same at every level');
		assert.ok(now.isMarked, '"more" takes nothing away, and so the headings stay');
		if (!now.more) break;
		doc = go(doc, 'more');
	}
	assert.deepEqual(labels, [
		'Outline',
		'Longer outline',
		'Whole proof',
		'With reasons',
		'All details'
	]);
	assert.deepEqual(closed, [4, 2, 0, 0, 0]);
	assert.deepEqual(seen, [7, 7, 7, 15, 15], 'what Lean did is no line of the text');

	const flat = levelsOf(directions([['Then P.']], []));
	assert.equal(flat.less, undefined, 'without parts there is no outline');
	assert.equal(flat.top, undefined);
	assert.equal(flat.more?.label, 'With reasons');
});

test('A heading with nothing below it is a sentence and no part', () => {
	const short = [['Case 1: A.'], ['Case 2: B.', 'Then Q.']];
	const parts = [
		part(['s0.0'], 'Q', { hasHeading: true }),
		part(['s1.0', 's1.1'], 'Q', { hasHeading: true })
	];
	assert.equal(levelsOf(directions(short, parts)).parts.length, 1);
});

test('A closed part only says that something is shown if all of it is', () => {
	const said = (doc: BlockDocument) => levelsOf(doc).parts.map((p) => p.said!.closed);
	assert.deepEqual(said(directions())[0], text('We have that if Q then P.'));
	const open = directions(PROOF, PARTS, { ...checked, status: 'partial', hasSorry: true });
	for (const words of said(open))
		assert.ok(words[0].kind === 'text' && words[0].text.startsWith('We show that'));
	const unfinished = [PARTS[0], { ...PARTS[1], isFinished: false }];
	assert.deepEqual(
		levelsOf(directions(PROOF, unfinished)).parts.map((p) => p.status),
		['shown', 'open', 'shown', 'shown']
	);
});

test('No level hides what is wrong, and a reader who closes it sees that it is', () => {
	const wrongLast = (s: InteractiveStep[]) =>
		s.map((x) => (x.id === 's3.1' ? { ...x, admitted: true } : x));
	let doc = directions(PROOF, PARTS, { ...checked, status: 'partial' }, undefined, wrongLast);
	doc = go(doc, 'less', 2);
	const closed = () => levelsOf(doc).parts.map((p) => p.isClosed);
	assert.deepEqual(closed(), [true, false, true, false]);
	assert.equal(levelsOf(doc).less, undefined);
	const { id } = levelsOf(doc).parts[1];
	doc = changeLevel(doc, [levelsOf(doc)], { kind: 'part', declId: 'decl:t', id, isClosed: true });
	const now = levelsOf(doc).parts[1];
	assert.deepEqual([now.isClosed, now.status, now.hasToOpen], [true, 'open', false]);
});

test('What goes wrong in a closed part opens it', () => {
	const doc = go(directions(), 'less', 2);
	const { parts } = levelsOf(doc, [problem(6, 1)]);
	assert.deepEqual(
		parts.map((p) => [p.isClosed, p.hasToOpen]),
		[
			[true, false],
			[false, true],
			[true, false],
			[false, true]
		]
	);
	const ids = parts.filter((p) => p.hasToOpen).map((p) => p.id);
	const opened = changeLevel(doc, [levelsOf(doc)], { kind: 'enter', ids });
	assert.deepEqual(
		levelsOf(opened).parts.map((p) => p.isClosed),
		[true, false, true, false],
		'it stays open once it is right again'
	);
});

test('What is closed stays closed when something else is edited', () => {
	let doc = directions();
	const [, , , second] = levelsOf(doc).parts;
	doc = changeLevel(doc, [levelsOf(doc)], {
		kind: 'part',
		declId: 'decl:t',
		id: second.id,
		isClosed: true
	});
	// A sentence before it, and a paragraph above it: all numbers of Lean have changed.
	const proof = [['Suppose Q.', 'Note R.', 'Then P.'], ['Remark.'], ...PROOF.slice(1)];
	const proj = projectView(doc, 'english');
	const { lines } = paragraphs(proof);
	const op = mapViewChangeToOp(doc, 'english', proj, {
		fromLine: 3,
		toLineExclusive: 4,
		replacementLines: lines.slice(3, 5),
		fullText: lines.join('\n')
	})!;
	const edited = applyBlockOp(doc, op);
	const typed = levelsOf(edited).parts;
	assert.equal(typed.at(-1)!.isClosed, true, 'also before Lean has answered');
	const moved = (ids: string[]) => ids.map((id) => id.replace(/^s(\d)/, (_, n) => `s${+n + 1}`));
	const parts = [
		part(['s0.0', 's0.1', 's0.2'], 'if Q then P'),
		{
			...PARTS[1],
			steps: ['s1.0', ...moved(PARTS[1].steps)],
			children: PARTS[1].children.map((c) => ({ ...c, steps: moved(c.steps) }))
		}
	];
	const after = levelsOf(directions(proof, parts, checked, edited)).parts;
	assert.deepEqual(
		after.map((p) => p.isClosed),
		[false, false, false, true]
	);
	assert.equal(after[3].id, second.id);
});

test('"More" keeps what a reader has opened, and "less" closes the deepest layer first', () => {
	const toggle = (doc: BlockDocument, nth: number, isClosed: boolean) =>
		changeLevel(doc, [levelsOf(doc)], {
			kind: 'part',
			declId: 'decl:t',
			id: levelsOf(doc).parts[nth].id,
			isClosed
		});
	const closed = (doc: BlockDocument) => levelsOf(doc).parts.map((p) => p.isClosed);
	const outline = go(directions(), 'less', 2);
	// The second direction and its first case, but not the first direction.
	const own = toggle(toggle(outline, 1, false), 2, false);
	assert.deepEqual(closed(own), [true, false, false, true]);
	assert.deepEqual(
		[levelsOf(own).label, levelsOf(own).more?.label],
		['Your own view', 'Longer outline']
	);
	assert.deepEqual(closed(go(own, 'more')), [false, false, false, true]);
	assert.deepEqual(closed(go(own, 'more', 2)), [false, false, false, false]);
	assert.deepEqual(closed(go(own, 'less')), [true, false, true, true]);
	assert.deepEqual(closed(go(own, 'less', 2)), [true, true, true, true]);
});

test('The way back to what the author wrote is one step, from everywhere', () => {
	const written = projectView(directions(), 'english').text;
	for (const doc of [go(directions(), 'less', 2), go(directions(), 'more', 2)]) {
		const to = levelsOf(doc).written;
		const back = changeLevel(doc, [levelsOf(doc)], { kind: 'set', declId: 'decl:t', to });
		assert.equal(levelsOf(back).label, 'As written');
		assert.ok(!levelsOf(back).isMarked);
		assert.equal(projectView(back, 'english').text, written);
	}
});

test('Details that Lean has not sent are asked for when they are open, and once they are there no more', () => {
	const unsent = (s: InteractiveStep[]) => s.map((x) => ({ ...x, children: [] }));
	const doc = directions([['Then P.']], [], checked, undefined, unsent);
	assert.deepEqual(toLoad(doc), []);
	const [asked, ...others] = toLoad(go(doc, 'more'));
	assert.deepEqual([asked.declName, asked.leanId, others.length], ['t', 's0.0', 0]);
	assert.deepEqual(toLoad(go(directions([['Then P.']], []), 'more')), []);
});

test('"We show both directions" is said once', () => {
	const splits = (s: InteractiveStep[]) =>
		s.map((x) =>
			x.id !== 's0.0'
				? x
				: {
						...x,
						children: [
							detailOf({ ...leanStep('c', 'We show both directions.', [1, 1]), kind: 'split' })
						]
					}
		);
	const lines = (parts: ProofPart[]) =>
		projectView(go(directions(PROOF, parts, checked, undefined, splits), 'more'), 'english').lines;
	const count = (ls: string[]) => ls.filter((l) => l.includes('both directions')).length;
	assert.equal(count(lines(PARTS)), 0);
	assert.equal(count(lines([])), 1);
});
