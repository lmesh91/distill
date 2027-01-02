import test from 'node:test';
import assert from 'node:assert/strict';
import type { Diagnostic, InteractiveStep, ProofPart, TextPart } from '../lean/client.ts';
import {
	isProofClosed,
	proofTrees,
	toLoad,
	type Part,
	type ProofTree,
	type Said
} from './levels.ts';
import {
	checked,
	detailOf,
	folded,
	leanStep,
	lineSpan,
	proofDocument,
	shownProof,
	treeOf
} from './proofFixture.ts';
import {
	applyBlockOp,
	mapViewChangeToOp,
	projectView,
	serializeBlocks,
	withDetails,
	type BlockDocument
} from './hybridDocument.ts';
import type { StepNode } from './types.ts';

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
const partsOf = (doc = proofDocument(LINES, steps()), problems: Diagnostic[] = []) =>
	proofTrees(doc, projectView(doc, 'english'), problems)[0].parts;

test('Steps that have others indented under them are parts, each inside of those around it', () => {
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
	assert.deepEqual(
		partsOf().map((p) => [p.from.line, p.hidden.from.line, p.hidden.to.line, p.depth, p.status]),
		[
			[3, 3, 7, 0, 'shown'],
			[5, 5, 6, 1, 'shown'],
			[8, 8, 9, 0, 'shown']
		]
	);
	// What the author has said stays, and Distill has nothing to add.
	assert.deepEqual(
		partsOf().map((p) => [view[p.from.line].slice(p.hidden.from.character), p.closed]),
		[
			['', []],
			['', []],
			['', []]
		]
	);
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
	assert.deepEqual(
		partsOf(doc).map((p) => [p.hidden.from.line, p.hidden.to.line]),
		[
			[4, 5],
			[6, 7]
		]
	);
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

test('An indented case only says that something is shown if the whole proof is checked', () => {
	const said = (words: string): TextPart[] => [{ kind: 'text', text: words }];
	const parts: ProofPart[] = [
		{
			steps: ['1'],
			hasHeading: true,
			lead: [],
			shown: said('Therefore, Q.'),
			announced: said('We show that Q.'),
			isFinished: true,
			children: []
		}
	];
	const closed = (verification = checked) =>
		partsOf(proofDocument(LINES, steps(), verification, undefined, { parts })).at(-1)!.closed;
	assert.deepEqual(closed(), parts[0].shown);
	assert.deepEqual(closed({ ...checked, status: 'partial' }), parts[0].announced);
});

test('The part that a proof stops in is open, and so is every part around it', () => {
	const lines = LINES.slice(0, 5);
	const unfinished = [
		leanStep('0', 'We show that P.', [1, 4], leanStep('0.0', 'Let x.', [2, 2]), inner)
	];
	const doc = (endsUnfinished: boolean) =>
		proofDocument(lines, unfinished, undefined, undefined, { endsUnfinished });
	const statuses = (isOpen: boolean) => partsOf(doc(isOpen)).map((p) => p.status);
	assert.deepEqual(statuses(false), ['shown', 'shown']);
	assert.deepEqual(statuses(true), ['open', 'open']);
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
				kind: 'have',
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

/** What a reader sees of a proof, with what Distill has written in ⟨ ⟩. Every closed part is a line, and so is every paragraph. */
function page(doc: BlockDocument): string[] {
	const tree = treeOf(doc);
	const { lines } = projectView(doc, 'english');
	const words = (parts: TextPart[]) => parts.map((p) => (p.kind === 'atom' ? '' : p.text)).join('');
	const out: string[] = [];
	let hiddenTo = { line: -1, character: 0 };
	for (let n = tree.line + 1; n < lines.length; n++) {
		let text = '';
		for (let c = 0; c <= lines[n].length; c++) {
			for (const p of tree.parts) {
				const { from, to } = p.hidden;
				const isHere = from.line === n && from.character === c;
				const isShown = hiddenTo.line < n || (hiddenTo.line === n && hiddenTo.character <= c);
				if (!p.isClosed || !isHere || !isShown) continue;
				text += `⟨${words(p.closed)}⟩`;
				hiddenTo = to;
			}
			if (hiddenTo.line < n || (hiddenTo.line === n && hiddenTo.character <= c))
				text += lines[n][c] ?? '';
		}
		if (!text.trim()) continue;
		if (tree.runOn.has(n) && out.length) out.push(`${out.pop()} ${text.trim()}`);
		else out.push(text.trim());
	}
	return out;
}
const wordsOf = ({ text }: Said) => text.map((t) => (t.kind === 'atom' ? '' : t.text)).join('');
const ids = (tree: ProofTree) => tree.parts.map((p) => p.id);
const all = (doc: BlockDocument, to: 'written' | 'open' | 'closed') =>
	folded(doc, { kind: 'all', declId: 'decl:t', to });
const closing = (doc: BlockDocument, nth: number, isOpen = false) =>
	folded(doc, { kind: 'part', id: ids(treeOf(doc))[nth], isOpen });
const WRITTEN = PROOF.map((l) => l.join(' '));

test('At first a proof is exactly what its author has written', () => {
	const doc = directions();
	const tree = treeOf(doc);
	assert.deepEqual(page(doc), WRITTEN);
	assert.ok(tree.isAsWritten);
	assert.ok(!tree.parts.some((p) => p.isClosed) && !tree.explanations.some((e) => e.isOpen));
	assert.equal(projectView(doc, 'english').text, serializeBlocks(doc));
});

test('A closed part is one sentence in its place, and only the heading in it is from the author', () => {
	assert.deepEqual(page(closing(directions(), 1)), [WRITTEN[0], '⟨We have that if P then Q.⟩']);
	const cases = closing(closing(directions(), 2), 3);
	assert.deepEqual(page(cases), [
		...WRITTEN.slice(0, 2),
		'Case 1: A.⟨We have that Q.⟩',
		'Case 2: B.⟨We have that Q.⟩'
	]);
	const proof = folded(directions(), { kind: 'proof', declId: 'decl:t', isOpen: false });
	assert.deepEqual(page(proof), ['⟨We have that if Q then P.⟩', '⟨We have that if P then Q.⟩']);
	assert.ok(isProofClosed(treeOf(proof)));
	assert.deepEqual(treeOf(proof).lead, text('We show both directions.'));
});

test('Closing and opening gives back the same, and never changes the text', () => {
	const doc = directions();
	const source = serializeBlocks(doc);
	const shown = (d: BlockDocument) => [page(d), shownProof(d), serializeBlocks(d)];
	const before = shown(doc);
	for (const [i] of treeOf(doc).parts.entries()) {
		const closed = closing(doc, i);
		assert.notDeepEqual(page(closed), page(doc));
		assert.equal(serializeBlocks(closed), source);
		assert.deepEqual(shown(closing(closed, i, true)), before);
	}
	for (const { id } of treeOf(doc).explanations) {
		const open = folded(doc, { kind: 'explanation', id, isOpen: true });
		assert.equal(serializeBlocks(open), source);
		assert.equal(projectView(open, 'english').text, projectView(doc, 'english').text);
		assert.deepEqual(shown(folded(open, { kind: 'explanation', id, isOpen: false })), before);
	}
	for (const to of ['open', 'closed'] as const)
		assert.deepEqual(shown(all(all(doc, to), 'written')), before);
});

test('A part that is opened shows what is in it as it was left', () => {
	let doc = closing(directions(), 2);
	const proof = (isOpen: boolean) => folded(doc, { kind: 'proof', declId: 'decl:t', isOpen });
	const inner = page(doc);
	doc = closing(doc, 1);
	assert.equal(page(doc).length, 2);
	assert.deepEqual(page(closing(doc, 1, true)), inner);
	doc = closing(doc, 1, true);
	doc = proof(false);
	assert.equal(page(doc).length, 2);
	assert.deepEqual(page(proof(true)), inner);
	// One direction by itself
	assert.ok(!isProofClosed(treeOf(closing(doc, 0, true))));
});

test('Every sentence has one mark at its start, and its passage comes after all of it', () => {
	const { explanations } = treeOf(directions([['Then A, so B.', 'So C.']], []));
	assert.deepEqual(
		explanations.map((e) => [e.from.character, e.to.character]),
		[
			[2, 15],
			[16, 21]
		]
	);
	assert.deepEqual(
		explanations.map((e) => e.passage.map((s) => [s.text, s.below])),
		[[[text('Reason of Then A, so B.'), []]], [[text('Reason of So C.'), []]]]
	);
	// Nothing where nothing can be added
	const bare = (s: InteractiveStep[]) =>
		s.map((x) => ({ ...x, children: [], hasExpansion: false }));
	assert.deepEqual(treeOf(directions(PROOF, PARTS, checked, undefined, bare)).explanations, []);
});

test('A place in the text has one mark at most: what begins a part is explained with the next sentence', () => {
	const reasons = (doc: BlockDocument) =>
		treeOf(doc).explanations.map((e) => {
			const { lines } = projectView(doc, 'english');
			const words = lines[e.from.line].slice(e.from.character, e.to.character);
			return [words, ...e.passage.map((s) => wordsOf(s).replace('Reason of ', ''))];
		});
	assert.deepEqual(reasons(directions()), [
		['Then P.', 'Then P.', 'Suppose Q.'],
		['Then Q.', 'Then Q.', 'Conversely, suppose P.', 'Case 1: A.'],
		['Then R.', 'Then R.', 'Case 2: B.'],
		['So Q.', 'So Q.']
	]);
	// A part of one sentence has nothing to close, and two that begin together are closed by one mark.
	assert.deepEqual(reasons(directions([['So Q.']], [part(['s0.0'], 'Q')])), [['So Q.', 'So Q.']]);
	const nested = [part(['s0.0', 's0.1'], 'Q', { children: [part(['s0.0', 's0.1'], 'Q')] })];
	assert.equal(treeOf(directions([['Then P.', 'So Q.']], nested)).parts.length, 1);
});

test('What the cases rest on is a sentence of its own before the first of them, and why it is so is below it', () => {
	const proof = [['Suppose P.'], ['Case 1: A.', 'Then Q.'], ['Case 2: B.', 'So Q.'], ['Then R.']];
	const twice = [...proof, ['Case 1: C.', 'So S.'], ['Case 2: D.', 'So S.']];
	const cases = (...of: string[]) =>
		of.map((s) => part([`${s}.0`, `${s}.1`], 'Q', { hasHeading: true }));
	/** Lean finds it with the last case, and says which sentence is the first. Why there is no other one is below it. */
	const saying = (said: Record<string, [string, string]>) => (steps: InteractiveStep[]) =>
		steps.map((s): InteractiveStep => {
			if (!said[s.englishSource!]) return s;
			const [words, first] = said[s.englishSource!];
			const { leanSpans } = steps.find((one) => one.englishSource === first)!;
			const all = detailOf({
				...leanStep(`c${s.id}`, words, [5, 5], ...s.children),
				kind: 'cases'
			});
			return { ...s, children: [{ ...all, leanSpans, leanSource: 'omega' }] };
		});
	const both: Record<string, [string, string]> = {
		'Case 2: B.': ['Either A or B.', 'Case 1: A.'],
		'Case 2: D.': ['Either C or D.', 'Case 1: C.']
	};
	const doc = directions(twice, cases('s1', 's2', 's4', 's5'), checked, undefined, saying(both));
	const { between, explanations } = treeOf(doc);
	const { lines } = projectView(doc, 'english');
	assert.deepEqual(
		between.map((b) => [wordsOf(b.said), b.written, lines[b.at.line].slice(b.at.character)]),
		[
			['Either A or B.', 'Either A or B.', 'Case 1: A. Then Q.'],
			['Either C or D.', 'Either C or D.', 'Case 1: C. So S.']
		]
	);
	assert.deepEqual(between[0].said.below.map(wordsOf), ['Reason of Case 2: B.']);
	// Nothing of it is in the explanation of another sentence.
	const elsewhere = explanations.flatMap((e) => e.passage.map(wordsOf));
	assert.ok(!elsewhere.some((w) => w.includes('Either') || w.includes('Case 2')));
	// It opens with everything else, and is there when all is closed.
	assert.ok(treeOf(all(doc, 'open')).between.every((b) => b.said.isOpen));
	assert.ok(treeOf(all(doc, 'closed')).between.every((b) => !b.said.isOpen));
	assert.ok(treeOf(doc).isAsWritten && !treeOf(all(doc, 'open')).isAsWritten);
	// While the last case has nothing below it, it is no part yet.
	const begun = directions(
		[['Case 1: A.', 'Then Q.'], ['Case 2: B.']],
		cases('s0'),
		checked,
		undefined,
		saying(both)
	);
	assert.deepEqual(
		treeOf(begun).between.map((b) => b.at.line),
		[treeOf(begun).line + 1]
	);
});

test('Each case of an explanation begins a line', () => {
	const cases = ['In the case where A:', 'In the case where B:'].map((s, i) => ({
		...leanStep(`c${i}`, s, [1, 1], detailOf(leanStep(`c${i}.0`, 'Then P.', [1, 1]))),
		kind: 'branch' as const
	}));
	const split = leanStep('c', 'We consider two cases.', [1, 1]);
	const step = leanStep('0', 'Then P.', [1, 1], ...[split, ...cases].map(detailOf));
	const [{ passage }] = treeOf(
		proofDocument(['theorem t : P := by', '  tac'], [step])
	).explanations;
	assert.deepEqual(
		passage.map((s) => Boolean(s.isCase)),
		[false, true, true]
	);
});

test('All explanations open at once, and none of them is Lean', () => {
	const { explanations } = treeOf(all(directions(), 'open'));
	assert.ok(explanations.length > 0 && explanations.every((e) => e.isOpen));
	assert.ok(!JSON.stringify(explanations).includes('omega'));
	// What Distill has no words for says so.
	const step = leanStep('0', 'Then P.', [1, 1], {
		...detailOf(leanStep('u', 'have h : P := by omega', [1, 1])),
		kind: 'explanation_unavailable'
	});
	const [{ passage }] = treeOf(
		proofDocument(['theorem t : P := by', '  tac'], [step])
	).explanations;
	assert.deepEqual(
		passage.map((s) => [s.text, s.below]),
		[[text('Distill has no words for this yet.'), []]]
	);
});

test('A theorem is explained once when all is open, and wherever a reader asks for it', () => {
	const because = (id: string, claim: string, fact: string) =>
		detailOf(
			leanStep(id, claim, [1, 1], {
				...detailOf(leanStep(`${id}.0`, fact, [1, 1])),
				kind: 'lemma'
			})
		);
	const prime = 'We use that a prime that divides a power divides its base.';
	const step = leanStep(
		'0',
		'Then P.',
		[1, 1],
		because('a', 'So 3 divides a.', prime),
		because('b', 'So 3 divides b.', prime),
		because('c', 'This is a contradiction.', 'We use that no number divides both.')
	);
	const doc = proofDocument(['theorem t : P := by', '  tac'], [step]);
	const isOpen = (d: BlockDocument) =>
		treeOf(d).explanations[0].passage.map((s) => [s.isOpen, s.below.length]);
	const open = all(doc, 'open');
	assert.deepEqual(isOpen(open), [
		[true, 1],
		[false, 1],
		[true, 1]
	]);
	const { id } = treeOf(open).explanations[0].passage[1];
	assert.equal(isOpen(folded(open, { kind: 'explanation', id, isOpen: true }))[1][0], true);
	// Also what Lean sends later
	assert.equal(isOpen({ ...open, folds: { ...open.folds!, opened: {} } })[1][0], false);
});

test('Lines of one paragraph run on, and a part, an empty line and other text begin a new one', () => {
	const proof = [['Suppose Q.'], ['Then R.'], ['Then P.'], ['Conversely, suppose P.'], ['So Q.']];
	const parts = [part(['s0.0', 's1.0', 's2.0'], 'if Q'), part(['s3.0', 's4.0'], 'if P')];
	assert.deepEqual(page(directions(proof, parts)), [
		'Suppose Q. Then R. Then P.',
		'Conversely, suppose P. So Q.'
	]);
	// What comes after the last part is not in it.
	assert.deepEqual(page(directions(proof, [part(['s0.0', 's1.0'], 'if Q')])), [
		'Suppose Q. Then R.',
		'Then P. Conversely, suppose P. So Q.'
	]);
	const { runOn } = treeOf(directions([['Then A.'], [''], ['Then B.'], ['-- a comment']], []));
	assert.deepEqual([...runOn], []);
});

test('A heading with nothing below it is a sentence and no part', () => {
	const short = [['Case 1: A.'], ['Case 2: B.', 'Then Q.']];
	const parts = [
		part(['s0.0'], 'Q', { hasHeading: true }),
		part(['s1.0', 's1.1'], 'Q', { hasHeading: true })
	];
	assert.equal(treeOf(directions(short, parts)).parts.length, 1);
});

test('A closed part only says that something is shown if all of it is, and has the status of the worst step', () => {
	const said = (doc: BlockDocument) => treeOf(doc).parts.map((p) => p.closed);
	assert.deepEqual(said(directions())[0], text('We have that if Q then P.'));
	const open = directions(PROOF, PARTS, { ...checked, status: 'partial', hasSorry: true });
	for (const words of said(open))
		assert.ok(words[0].kind === 'text' && words[0].text.startsWith('We show that'));
	const unfinished = [PARTS[0], { ...PARTS[1], isFinished: false }];
	const statuses = treeOf(directions(PROOF, unfinished)).parts.map((p) => p.status);
	assert.deepEqual(statuses, ['shown', 'open', 'shown', 'shown']);
	// What is not shown is never hidden, and neither is a part that has it inside.
	const wrong = (s: InteractiveStep[]) =>
		s.map((x) => (x.id === 's3.1' ? { ...x, admitted: true } : x));
	const closed = all(directions(PROOF, PARTS, checked, undefined, wrong), 'closed');
	assert.deepEqual(
		treeOf(closed).parts.map((p) => [p.isClosed, p.status]),
		[
			[true, 'shown'],
			[false, 'open'],
			[true, 'shown'],
			[false, 'open']
		]
	);
	assert.ok(isProofClosed(treeOf(closed)), 'all is closed that can be');
	const left = partsOf(
		proofDocument(LINES, steps({ ...leanStep('1.0', 'Then Q.', [7, 7]), kind: 'gap' }))
	);
	assert.deepEqual(
		left.map((p) => p.canClose),
		[true, true, false]
	);
});

test('What is closed and open stays so when something else is edited', () => {
	let doc = closing(directions(), 3);
	const last = treeOf(doc).explanations.find((e) => e.from.line === 5)!;
	doc = folded(doc, { kind: 'explanation', id: last.id, isOpen: true });
	// A sentence before it, and a paragraph above it: all numbers of Lean have changed.
	const proof = [['Suppose Q.', 'Note R.', 'Then P.'], ['Remark.'], ...PROOF.slice(1)];
	const { lines } = paragraphs(proof);
	const op = mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), {
		fromLine: 3,
		toLineExclusive: 4,
		replacementLines: lines.slice(3, 5),
		fullText: lines.join('\n')
	})!;
	const edited = applyBlockOp(doc, op);
	const isLastClosed = (d: BlockDocument) => treeOf(d).parts.map((p) => p.isClosed);
	assert.equal(isLastClosed(edited).at(-1), true, 'also before Lean has answered');
	const moved = (ids: string[]) => ids.map((id) => id.replace(/^s(\d)/, (_, n) => `s${+n + 1}`));
	const parts = [
		part(['s0.0', 's0.1', 's0.2'], 'if Q then P'),
		{
			...PARTS[1],
			steps: ['s1.0', ...moved(PARTS[1].steps)],
			children: PARTS[1].children.map((c) => ({ ...c, steps: moved(c.steps) }))
		}
	];
	const after = directions(proof, parts, checked, edited);
	assert.deepEqual(isLastClosed(after), [false, false, false, true]);
	const open = treeOf(after).explanations.filter((e) => e.isOpen);
	assert.deepEqual(
		open.map((e) => [e.id, e.from.line]),
		[[last.id, 6]]
	);
});

test('The cursor or an edit opens the parts that it goes into, and no others', () => {
	const doc = all(directions(), 'closed');
	const inside = ids(treeOf(doc)).slice(1, 3);
	const entered = folded(doc, { kind: 'enter', ids: inside });
	assert.deepEqual(
		treeOf(entered).parts.map((p) => p.isClosed),
		[true, false, false, true]
	);
});

test('Explanations that Lean has not sent are asked for when they are open, and once they are there no more', () => {
	const unsent = (s: InteractiveStep[]) => s.map((x) => ({ ...x, children: [] }));
	const doc = directions([['Then P.', 'So Q.']], [], checked, undefined, unsent);
	assert.deepEqual(toLoad([treeOf(doc)]), []);
	const open = all(doc, 'open');
	const asked = toLoad([treeOf(open)]);
	assert.deepEqual(
		asked.map((a) => [a.declName, a.leanId]),
		[
			['t', 's0.0'],
			['t', 's0.1']
		]
	);
	const [, second] = asked;
	const [detail] = treeOf(directions([['So Q.']], [])).explanations;
	assert.ok(detail);
	// Lean has found nothing, so nothing says that there is something.
	const empty = withDetails(open, second.stepId, second.leanId, []);
	assert.deepEqual(
		toLoad([treeOf(empty)]).map((a) => a.leanId),
		['s0.0']
	);
	assert.equal(treeOf(empty).explanations.length, 1);
	const because: StepNode = {
		id: 'd',
		origin: 'generated',
		kind: 'justification',
		language: 'english',
		status: 'verified',
		rawLines: [],
		indent: '  ',
		nestingDepth: 1,
		englishLines: ['Because.'],
		leanLines: null,
		children: []
	};
	const sent = withDetails(open, second.stepId, second.leanId, [because]);
	// That there are no other cases is shown in a place of its own. It is there, so nobody asks for it once more.
	const onlyCases = withDetails(open, second.stepId, second.leanId, [
		{ ...because, kind: 'cases' }
	]);
	assert.deepEqual(
		toLoad([treeOf(onlyCases)]).map((a) => a.leanId),
		['s0.0']
	);
	assert.deepEqual(
		toLoad([treeOf(sent)]).map((a) => a.leanId),
		['s0.0']
	);
	assert.deepEqual(
		treeOf(sent).explanations.map((e) => e.passage.length),
		[0, 1]
	);
	// The first sentence on the line changes. What is open below the second stays there, and is asked for again when Lean has answered.
	const { lines } = projectView(sent, 'english');
	const n = lines.findIndex((l) => l.includes('So Q.'));
	const after = lines.map((l, i) => (i === n ? l.replace('Then P.', 'Then P or R.') : l));
	const change = {
		fromLine: n,
		toLineExclusive: n + 1,
		replacementLines: [after[n]],
		fullText: after.join('\n')
	};
	const edited = applyBlockOp(
		sent,
		mapViewChangeToOp(sent, 'english', projectView(sent, 'english'), change)!
	);
	const inside = (d: BlockDocument) => treeOf(d).explanations.map((e) => e.passage.length);
	const again = directions([['Then P or R.', 'So Q.']], [], checked, edited, unsent);
	assert.equal(inside(edited).at(-1), 1);
	assert.equal(inside(again).at(-1), 1);
	assert.ok(toLoad([treeOf(again)]).some((a) => a.leanId === 's0.1'));
	// If it has nothing to send any more, nothing of that is left.
	const none = (s: InteractiveStep[]) => unsent(s).map((x) => ({ ...x, hasExpansion: false }));
	assert.deepEqual(inside(directions([['Then P or R.', 'So Q.']], [], checked, edited, none)), []);
});

test('An explanation can be written into the proof if all of it is in words and nothing below the sentence needs it', () => {
	const written = (change?: (steps: InteractiveStep[]) => InteractiveStep[]) =>
		treeOf(directions([['Then P.', 'So Q.']], [], checked, undefined, change)).explanations.map(
			(e) => e.written
		);
	assert.deepEqual(written(), ['Reason of Then P.', 'Reason of So Q.']);
	const so = (s: InteractiveStep) => detailOf(leanStep(`${s.id}.1`, 'So that is it.', [3, 3]));
	const two = (s: InteractiveStep[]) => s.map((x) => ({ ...x, children: [...x.children, so(x)] }));
	assert.equal(written(two)[0], 'Reason of Then P.\n  So that is it.');
	// What Lean has not read, and a sentence that says more than its explanation
	const unread = (s: InteractiveStep[]) =>
		s.map((x) => ({ ...x, children: x.children.map((c) => ({ ...c, isRead: false })) }));
	assert.deepEqual(written(unread), [undefined, undefined]);
	const saysMore = (s: InteractiveStep[]) =>
		s.map((x) => ({ ...x, children: x.children.map((c) => ({ ...c, isCovering: false })) }));
	assert.deepEqual(written(saysMore), [undefined, undefined]);
	const inLean = (s: InteractiveStep[]) =>
		s.map((x) => ({
			...x,
			children: x.children.map((c) => ({ ...c, kind: 'explanation_unavailable' as const }))
		}));
	assert.deepEqual(written(inLean), [undefined, undefined]);
	// What Distill says of a step in Lean is a translation, and the step stays Lean.
	assert.ok(treeOf(proofDocument(LINES, steps())).explanations.every((e) => !e.written));
});

test('"We show both directions" is said of the whole proof, and not again below a sentence', () => {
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
		shownProof(all(directions(PROOF, parts, checked, undefined, splits), 'open'));
	const count = (ls: string[]) => ls.filter((l) => l.includes('both directions')).length;
	assert.equal(count(lines(PARTS)), 0);
	assert.equal(count(lines([])), 1);
});

/* ── While somebody types ── */

test('An edit leaves what is known of the other sentences on its line until Lean answers', () => {
	const doc = directions();
	const { lines } = projectView(doc, 'english');
	const n = lines.findIndex((l) => l.includes('Case 2'));
	const typed = (from: string, to: string) => {
		const after = lines.map((l, i) => (i === n ? l.replace(from, to) : l));
		const op = mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), {
			fromLine: n,
			toLineExclusive: n + 1,
			replacementLines: [after[n]],
			fullText: after.join('\n')
		});
		assert.ok(op);
		const next = applyBlockOp(doc, op);
		assert.equal(projectView(next, 'english').lines[n], after[n]);
		return treeOf(next);
	};
	const words = (tree: ProofTree, doc: string) =>
		tree.explanations
			.filter((e) => e.from.line === n)
			.map((e) => doc.slice(e.from.character, e.to.character));
	const before = treeOf(doc);
	// At the end of the line: nothing else changes, and the names stay, so what is open stays open.
	const atEnd = typed('So Q.', 'So Q. Th');
	assert.deepEqual(words(atEnd, lines[n] + ' Th'), ['Then R.', 'So Q.']);
	assert.deepEqual(
		atEnd.explanations.map((e) => e.id),
		before.explanations.map((e) => e.id)
	);
	assert.deepEqual(ids(atEnd), ids(before));
	// Within a sentence: nobody knows what the new one leaves to the reader. What is there is about the heading above it, and the next sentence has moved.
	const inside = typed('Then R.', 'Then not R.');
	assert.deepEqual(words(inside, lines[n].replace('Then R.', 'Then not R.')), [
		'Then not R.',
		'So Q.'
	]);
	const why = (tree: ProofTree) =>
		tree.explanations.filter((e) => e.from.line === n).map((e) => e.passage.map(wordsOf));
	assert.deepEqual(why(inside), [['Reason of Case 2: B.'], ['Reason of So Q.']]);
	// In the heading: the part is still there, so the line does not move.
	assert.deepEqual(ids(typed('Case 2: B.', 'Case 2: BC.')), ids(before));
});

test('The end of a heading can be deleted letter by letter, and its part stays where it is', () => {
	let doc = directions();
	const part = () => treeOf(doc).parts.find((p) => p.id === whole.id);
	const whole = treeOf(doc).parts.at(-1)!;
	for (const [from, to] of [
		['Case 2: B. ', 'Case 2: B '],
		['Case 2: B ', 'Case 2:  '],
		['Case 2:  ', 'Case 2: '],
		['Case 2: ', 'Case 2:']
	]) {
		const { lines } = projectView(doc, 'english');
		const n = lines.findIndex((l) => l.includes('Case 2'));
		const after = lines.map((l, i) => (i === n ? l.replace(from, to) : l));
		const change = {
			fromLine: n,
			toLineExclusive: n + 1,
			replacementLines: [after[n]],
			fullText: after.join('\n')
		};
		doc = applyBlockOp(
			doc,
			mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), change)!
		);
		assert.deepEqual(part()?.from, whole.from, `after '${to}'`);
	}
});

test('What is below an edit is not said to be shown until Lean answers, and what is above it is', () => {
	const closed = all(directions(), 'closed');
	const { lines } = projectView(closed, 'english');
	const said = (doc: BlockDocument) =>
		treeOf(doc).parts.map((p) => p.closed.map((t) => (t.kind === 'atom' ? '' : t.text)).join(''));
	const edit = (n: number) => {
		const after = lines.map((l, i) => (i === n ? `${l} More.` : l));
		const change = {
			fromLine: n,
			toLineExclusive: n + 1,
			replacementLines: [after[n]],
			fullText: after.join('\n')
		};
		return applyBlockOp(
			closed,
			mapViewChangeToOp(closed, 'english', projectView(closed, 'english'), change)!
		);
	};
	assert.ok(said(closed).every((s) => s.startsWith('We have that')));
	const first = lines.findIndex((l) => l.includes('Suppose Q.'));
	const last = lines.findIndex((l) => l.includes('Case 2'));
	assert.ok(said(edit(first)).every((s) => s.startsWith('We show that')));
	assert.deepEqual(
		said(edit(last)).map((s) => s.startsWith('We show that')),
		// The first direction, the second one around the edit, and its two cases
		[false, true, false, true]
	);
});

test('Lean that ends a section is no gap unless it is `sorry`', () => {
	const ending = (closer: string) =>
		partsOf(
			proofDocument(LINES, [
				{
					...steps()[0],
					sourceMode: 'english',
					leanFrame: { opener: [], bullet: true, closer: [closer] }
				},
				...steps().slice(1)
			])
		)[0]?.status;
	assert.equal(ending('exact .inl h'), 'shown');
	assert.equal(ending('sorry'), 'open');
});

/** A sentence that Lean has sent when an explanation was opened, and that could stand in its place */
const sentBecause = (words: string, ...children: StepNode[]): StepNode => ({
	id: words,
	origin: 'generated',
	kind: 'justification',
	language: 'english',
	status: 'verified',
	rawLines: [],
	indent: '  ',
	nestingDepth: 1,
	englishLines: [words],
	leanLines: null,
	isRead: true,
	isCovering: true,
	children
});

test('An explanation can only be written into the text that Lean has given it for', () => {
	const unsent = (s: InteractiveStep[]) => s.map((x) => ({ ...x, children: [] }));
	const open = all(directions([['Then P.'], ['So Q.']], [], checked, undefined, unsent), 'open');
	const load = (doc: BlockDocument, words: string) =>
		toLoad([treeOf(doc)])
			.filter((m) => m.leanId === 's1.0')
			.reduce((d, m) => withDetails(d, m.stepId, m.leanId, [sentBecause(words)]), doc);
	const written = (doc: BlockDocument) => treeOf(doc).explanations.flatMap((e) => e.written ?? []);
	const loaded = load(open, 'Because P.');
	assert.deepEqual(written(loaded), ['Because P.']);
	// What comes before the sentence changes, and the sentence does not.
	const { lines } = projectView(loaded, 'english');
	const n = lines.findIndex((l) => l.includes('Then P.'));
	const after = lines.map((l, i) => (i === n ? l.replace('Then P.', 'Then R.') : l));
	const change = {
		fromLine: n,
		toLineExclusive: n + 1,
		replacementLines: [after[n]],
		fullText: after.join('\n')
	};
	const edited = applyBlockOp(
		loaded,
		mapViewChangeToOp(loaded, 'english', projectView(loaded, 'english'), change)!
	);
	const inside = (d: BlockDocument) => treeOf(d).explanations.map((e) => e.passage.length);
	assert.equal(inside(edited).at(-1), 1, 'it stays on the page');
	assert.deepEqual(written(edited), [], 'before Lean has answered');
	const answered = directions([['Then R.'], ['So Q.']], [], checked, edited, unsent);
	assert.equal(inside(answered).at(-1), 1, 'it still stays on the page');
	assert.deepEqual(written(answered), [], 'before Lean has sent the new one');
	assert.deepEqual(written(load(answered, 'Because R.')), ['Because R.']);
});

test('What comes after "open all" is open, too, and what the reader has closed stays closed', () => {
	const unsent = (s: InteractiveStep[]) => s.map((x) => ({ ...x, children: [] }));
	const nested = () => [
		sentBecause('Because.', sentBecause('For this reason.', sentBecause('And that one.')))
	];
	const load = (doc: BlockDocument) =>
		toLoad([treeOf(doc)]).reduce((d, m) => withDetails(d, m.stepId, m.leanId, nested()), doc);
	const isOpen = (doc: BlockDocument) => {
		const first = treeOf(doc).explanations[0].passage[0];
		return [first.isOpen, first.below[0].isOpen];
	};
	const doc = directions([['Then P.']], [], checked, undefined, unsent);
	const opened = load(all(doc, 'open'));
	assert.deepEqual(isOpen(opened), [true, true]);
	const { id } = treeOf(opened).explanations[0].passage[0];
	const closed = folded(opened, { kind: 'explanation', id, isOpen: false });
	assert.deepEqual(isOpen(closed), [false, true]);
	assert.deepEqual(isOpen(all(closed, 'closed')), [false, false]);
	// Only one explanation was opened, and what is in it is for the next click.
	const top = treeOf(doc).explanations[0].id;
	assert.deepEqual(isOpen(load(folded(doc, { kind: 'explanation', id: top, isOpen: true }))), [
		false,
		false
	]);
	assert.ok(treeOf(all(opened, 'written')).isAsWritten);
});

test('What was just edited is not hidden before Lean has looked at it', () => {
	const doc = directions();
	const { lines } = projectView(doc, 'english');
	const n = lines.findIndex((l) => l.includes('Case 2'));
	const after = lines.map((l, i) => (i === n ? `${l} Then False.` : l));
	const change = {
		fromLine: n,
		toLineExclusive: n + 1,
		replacementLines: [after[n]],
		fullText: after.join('\n')
	};
	const edited = applyBlockOp(
		doc,
		mapViewChangeToOp(doc, 'english', projectView(doc, 'english'), change)!
	);
	// The part with the edit, and the one around it
	const isClosed = treeOf(all(edited, 'closed')).parts.map((p) => p.isClosed);
	assert.deepEqual(isClosed, [true, false, true, false]);
	assert.ok(treeOf(all(doc, 'closed')).parts.every((p) => p.isClosed));
});
