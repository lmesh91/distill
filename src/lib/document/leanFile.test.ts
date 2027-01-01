import assert from 'node:assert/strict';
import test from 'node:test';
import type { InteractiveStep } from '../lean/client.ts';
import {
	leanFileOf,
	placeInFile,
	projectView,
	rangeInView,
	serializeBlocks
} from './hybridDocument.ts';
import { leanStep, proofDocument } from './proofFixture.ts';

const inEnglish = (step: InteractiveStep, lean: string, at: number): InteractiveStep => ({
	...step,
	leanSpans: [{ ...step.leanSpans[0], startChar: at }],
	sourceMode: 'english',
	leanSource: lean
});
const proofOf = (lines: string[], steps: InteractiveStep[]) => {
	const doc = proofDocument(lines, steps);
	return { doc, view: projectView(doc, 'lean') };
};

test('the steps of one level begin in one column for Lean, however their author has indented them', () => {
	const lines = [
		'theorem t : P ∧ Q := by',
		'    We have that P.',
		'      We have that Q.',
		'  Therefore, P and Q.'
	];
	const { doc, view } = proofOf(lines, [
		inEnglish(leanStep('0', 'We have that P.', [1, 1]), 'have hp : P := p', 4),
		inEnglish(leanStep('1', 'We have that Q.', [2, 2]), 'have hq : Q := q', 6),
		inEnglish(leanStep('2', 'Therefore, P and Q.', [3, 3]), 'exact ⟨hp, hq⟩', 2)
	]);
	const file = leanFileOf(doc, view);
	assert.deepEqual(file.text.split('\n').slice(1), [
		'    have hp : P := p',
		'    have hq : Q := q',
		'    exact ⟨hp, hq⟩'
	]);
	assert.deepEqual(file.moved, [0, 0, -2, 2]);
	// The view and the document keep what the author has.
	assert.equal(view.lines[2], '      have hq : Q := q');
	assert.ok(serializeBlocks(doc).endsWith(lines.join('\n')));
	// What Lean says about `hq` is shown there, and the cursor there is at `hq` for Lean.
	const inFile = { start: { line: 2, character: 9 }, end: { line: 2, character: 11 } };
	const inView = { start: { line: 2, character: 11 }, end: { line: 2, character: 13 } };
	assert.deepEqual(rangeInView(file, inFile), inView);
	assert.deepEqual(placeInFile(file, inView.start), inFile.start);
});

test('the lines that Lean adds around the steps of a claim are in the column of these steps', () => {
	const lines = ['theorem t : P := by', '  We claim that P.', '        Then Q.', '  Therefore, P.'];
	const claim = leanStep(
		'0',
		'We claim that P.',
		[1, 1],
		inEnglish(leanStep('0.0', 'Then Q.', [2, 2]), 'have hq : Q := q', 8)
	);
	const { doc, view } = proofOf(lines, [
		{
			...inEnglish(claim, 'have hp : P := by', 2),
			leanFrame: { opener: ['have hp : P := by'], bullet: false, closer: ['  exact hq'] }
		},
		inEnglish(leanStep('1', 'Therefore, P.', [3, 3]), 'exact hp', 2)
	]);
	assert.deepEqual(leanFileOf(doc, view).text.split('\n').slice(1), [
		'  have hp : P := by',
		'    have hq : Q := q',
		'    exact hq',
		'  exact hp'
	]);
});

test('a case of which the author has indented the steps further does not keep the others from being regular', () => {
	const lines = [
		'theorem t : P := by',
		'  Case 1: A.',
		'        Then P.',
		'  Case 2: B.',
		'    Then P.'
	];
	const caseOf = (id: string, title: string, at: number, inside: number) => ({
		...inEnglish(
			leanStep(
				id,
				title,
				[at, at],
				inEnglish(leanStep(`${id}.0`, 'Then P.', [at + 1, at + 1]), 'exact p', inside)
			),
			'',
			2
		),
		leanFrame: { opener: [], bullet: true, closer: [] }
	});
	const { doc, view } = proofOf(lines, [
		caseOf('0', 'Case 1: A.', 1, 8),
		caseOf('1', 'Case 2: B.', 3, 4)
	]);
	const file = leanFileOf(doc, view);
	assert.deepEqual(view.lines.slice(1), ['  ·     exact p', '  · exact p']);
	assert.deepEqual(file.text.split('\n').slice(1), ['  · exact p', '  · exact p']);
	assert.deepEqual(file.moved, [0, -4, 0]);
});

test('the lines of a string stay as they are, since their spaces belong to it', () => {
	const lines = [
		'theorem t : P := by',
		'    Then P.',
		'  We claim that Q.',
		'    have s := "',
		'      x"'
	];
	const claim = leanStep('1', 'We claim that Q.', [2, 4], {
		...leanStep('1.0', lines.slice(3).join('\n'), [3, 4]),
		sourceMode: 'lean'
	});
	const { doc, view } = proofOf(lines, [
		inEnglish(leanStep('0', 'Then P.', [1, 1]), 'have hp : P := p', 4),
		{
			...inEnglish(claim, 'have hq : Q := by', 2),
			leanFrame: { opener: ['have hq : Q := by'], bullet: false, closer: [] }
		}
	]);
	assert.deepEqual(leanFileOf(doc, view).text.split('\n').slice(1), [
		'    have hp : P := p',
		'    have hq : Q := by',
		'      have s := "',
		'      x"'
	]);
});
