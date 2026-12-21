import test from 'node:test';
import assert from 'node:assert/strict';
import {
	applyBlockOp,
	cloneBlockDocument,
	createUnstructuredDocument,
	getDeclBlocks,
	mapViewChangeToOp,
	projectView,
	reconcileInspection,
	reconcileSteps,
	serializeBlocks,
	type BlockDocument,
	type ReconcilableStep,
	type StepUIState
} from './hybridDocument.ts';

function mkStep(
	idx: number,
	kind: string,
	sourceText: string,
	goalFingerprint: string,
	anchorHash: string,
	parentGoalAnchor = 'root'
): ReconcilableStep {
	return {
		id: `step:subset_inter:${idx}`,
		kind,
		sourceText,
		goalFingerprint,
		anchorHash,
		parentGoalAnchor
	};
}

test('Condition 5: inserting a step at the top preserves all existing DocumentIds and UI state', () => {
	const s0 = mkStep(0, 'intro', 'intro x hx', 'C ⊆ A ∩ B', 'a100');
	const s1 = mkStep(1, 'have', 'have ha : x ∈ A := hCA x hx', 'x ∈ A ∩ B', 'a200');
	const s2 = mkStep(2, 'close', 'exact ⟨ha, hb⟩', 'x ∈ A ∩ B', 'a300');

	const init = reconcileSteps('subset_inter', [], [s0, s1, s2]);
	const [id0, id1, id2] = init.steps.map((s) => s.stableId);
	const ui: StepUIState = { expanded: new Set([id1]), selectedId: id2 };

	// Insert a new step BEFORE s0 (positional IDs all shift by +1!)
	const inserted = mkStep(
		0,
		'step',
		'By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.',
		'C ⊆ A ∩ B',
		'a050'
	);
	const shifted0 = { ...s0, id: 'step:subset_inter:1' };
	const shifted1 = { ...s1, id: 'step:subset_inter:2' };
	const shifted2 = { ...s2, id: 'step:subset_inter:3' };

	const after = reconcileSteps(
		'subset_inter',
		init.steps,
		[inserted, shifted0, shifted1, shifted2],
		ui,
		init.nextCounter
	);

	assert.equal(after.steps[0].matchKind, 'inserted');
	assert.notEqual(after.steps[0].stableId, id0);
	assert.equal(after.steps[1].stableId, id0);
	assert.equal(after.steps[2].stableId, id1);
	assert.equal(after.steps[3].stableId, id2);
	assert.deepEqual([...after.uiState.expanded], [id1]);
	assert.equal(after.uiState.selectedId, id2);
});

test('Condition 5: deleting a step prunes only its UI state and preserves all remaining steps', () => {
	const s0 = mkStep(0, 'intro', 'intro x hx', 'C ⊆ A ∩ B', 'a100');
	const s1 = mkStep(1, 'have', 'have ha : x ∈ A := hCA x hx', 'x ∈ A ∩ B', 'a200');
	const s2 = mkStep(2, 'have', 'have hb : x ∈ B := hCB x hx', 'x ∈ A ∩ B', 'a250');
	const s3 = mkStep(3, 'close', 'exact ⟨ha, hb⟩', 'x ∈ A ∩ B', 'a300');

	const init = reconcileSteps('subset_inter', [], [s0, s1, s2, s3]);
	const [id0, id1, id2, id3] = init.steps.map((s) => s.stableId);
	const ui: StepUIState = { expanded: new Set([id1, id2]), selectedId: id1 };

	// Delete s1
	const after = reconcileSteps('subset_inter', init.steps, [s0, s2, s3], ui, init.nextCounter);
	assert.deepEqual(
		after.steps.map((s) => s.stableId),
		[id0, id2, id3]
	);
	assert.deepEqual([...after.uiState.expanded], [id2]);
	assert.equal(after.uiState.selectedId, null);
});

test('Condition 5: editing a step in place (or converting Lean <-> English) preserves its DocumentId', () => {
	const s0 = mkStep(0, 'intro', 'intro x hx', 'C ⊆ A ∩ B', 'a100');
	const s1 = mkStep(1, 'have', 'have ha : x ∈ A := hCA x hx', 'x ∈ A ∩ B', 'a200');
	const s2 = mkStep(2, 'close', 'exact ⟨ha, hb⟩', 'x ∈ A ∩ B', 'a300');

	const init = reconcileSteps('subset_inter', [], [s0, s1, s2]);
	const [id0, id1, id2] = init.steps.map((s) => s.stableId);
	const ui: StepUIState = { expanded: new Set([id1]), selectedId: id1 };

	// Convert s1 from Lean to English (anchorHash changes, same kind & goalFingerprint)
	const s1English = mkStep(
		1,
		'have',
		'Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.',
		'x ∈ A ∩ B',
		'a201_eng'
	);

	const after = reconcileSteps(
		'subset_inter',
		init.steps,
		[s0, s1English, s2],
		ui,
		init.nextCounter
	);
	assert.deepEqual(
		after.steps.map((s) => s.stableId),
		[id0, id1, id2]
	);
	assert.equal(after.steps[1].matchKind, 'edited');
	assert.deepEqual([...after.uiState.expanded], [id1]);
	assert.equal(after.uiState.selectedId, id1);
});

test('Condition 5: repeated identical steps in different branches stay distinct', () => {
	const b1 = mkStep(0, 'close', 'exact hx', 'x ∈ A', 'a999', 'branch_left');
	const b2 = mkStep(1, 'close', 'exact hx', 'x ∈ A', 'a999', 'branch_right');

	const init = reconcileSteps('cases_thm', [], [b1, b2]);
	const [idLeft, idRight] = init.steps.map((s) => s.stableId);
	assert.notEqual(idLeft, idRight);

	// Delete left branch; right branch must keep idRight
	const after = reconcileSteps(
		'cases_thm',
		init.steps,
		[b2],
		{ expanded: new Set([idRight]), selectedId: idRight },
		init.nextCounter
	);
	assert.equal(after.steps[0].stableId, idRight);
	assert.equal(after.uiState.selectedId, idRight);
});

test('Condition 5: re-running reconciliation on unchanged steps is an exact identity map', () => {
	const steps = [
		mkStep(0, 'intro', 'intro x hx', 'A ⊆ A', 'a1'),
		mkStep(1, 'close', 'exact hx', 'x ∈ A', 'a2')
	];
	const first = reconcileSteps('subset_rfl', [], steps);
	const second = reconcileSteps('subset_rfl', first.steps, steps, first.uiState, first.nextCounter);
	assert.deepEqual(
		second.steps.map((s) => s.stableId),
		first.steps.map((s) => s.stableId)
	);
	assert.ok(second.steps.every((s) => s.matchKind === 'exact'));
});

test('Condition 5: unrelated delete + insert of same kind does not steal stableId', () => {
	const prev = [
		{
			stableId: 'step:thm:r1',
			matchKind: 'inserted' as const,
			step: { id: 's0', anchorHash: 'h0', kind: 'intro', sourceText: 'Let x ∈ A.' }
		},
		{
			stableId: 'step:thm:r2',
			matchKind: 'inserted' as const,
			step: {
				id: 's1',
				anchorHash: 'h1',
				kind: 'have',
				sourceText: 'Because x ∈ A, we have x ∈ B.'
			}
		},
		{
			stableId: 'step:thm:r3',
			matchKind: 'inserted' as const,
			step: { id: 's2', anchorHash: 'h2', kind: 'close', sourceText: 'Since x ∈ B, x ∈ B.' }
		}
	];
	const next = [
		{ id: 's0', anchorHash: 'h0', kind: 'intro', sourceText: 'Let x ∈ A.' },
		{ id: 's1', anchorHash: 'h_new', kind: 'have', sourceText: 'We conclude y ∈ Z.' },
		{ id: 's2', anchorHash: 'h2', kind: 'close', sourceText: 'Since x ∈ B, x ∈ B.' }
	];
	const res = reconcileSteps(
		'thm',
		prev,
		next,
		{ expanded: new Set(['step:thm:r2']), selectedId: 'step:thm:r2' },
		4
	);
	assert.equal(res.steps[0].stableId, 'step:thm:r1');
	assert.notEqual(
		res.steps[1].stableId,
		'step:thm:r2',
		'unrelated inserted step must NOT steal deleted step stableId'
	);
	assert.equal(res.steps[1].matchKind, 'inserted');
	assert.equal(res.steps[2].stableId, 'step:thm:r3');
	assert.equal(res.uiState.expanded.has('step:thm:r2'), false);
	assert.equal(res.uiState.selectedId, null);
});

test('Iter1 F2a: English projection preserves induction and cases child steps', () => {
	const raw = [
		'theorem t_cases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by',
		'  cases h with',
		'  | inl hp => right; exact hp',
		'  | inr hq => left; exact hq'
	].join('\n');
	const doc0 = createUnstructuredDocument(raw);
	const doc1 = reconcileInspection(
		doc0,
		{
			schemaVersion: 2,
			semanticTokens: [],
			lines: [],
			declarations: [
				{
					id: 'decl:t_cases',
					declName: 't_cases',
					role: 'theorem',
					span: { startLine: 0, startChar: 0, endLine: 3, endChar: 28 },
					headerSpan: { startLine: 0, startChar: 0, endLine: 0, endChar: 54 },
					bodySpan: { startLine: 1, startChar: 2, endLine: 3, endChar: 28 },
					headerOrigin: 'lean',
					isTermProof: false,
					englishHeader: 'distill theorem t cases\n  Let P, Q : Prop.\n  Suppose that P ∨ Q.\n  Then Q ∨ P.',
					leanHeader: 'theorem t_cases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by',
					verification: { status: 'verified', statementVerified: true, proofVerified: true, hasSorry: false, hasGaps: false, skippedPasses: [] },
					steps: [
						{
							id: 'step:t_cases:0',
							kind: 'split',
							text: [{ kind: 'text', text: 'We consider two cases.' }],
							leanSpans: [{ startLine: 1, startChar: 2, endLine: 3, endChar: 28 }],
							sourceMode: 'lean',
							origin: 'authored',
							englishSource: 'We consider two cases.', originRelation: '1:1', nodeIds: [], implicitDetails: [], hasExpansion: true,
							children: [
								{
									id: 'step:t_cases:0.0',
									kind: 'branch',
									text: [{ kind: 'text', text: 'First, we show that Q ∨ P.' }],
									leanSpans: [{ startLine: 2, startChar: 4, endLine: 2, endChar: 28 }],
									sourceMode: 'lean',
									origin: 'authored',
									englishSource: 'First, we show that Q ∨ P.', originRelation: '1:1', nodeIds: [], implicitDetails: [], hasExpansion: true,
									children: [
										{
											id: 'step:t_cases:0.0.0',
											kind: 'close',
											text: [{ kind: 'text', text: 'Since P, Q ∨ P.' }],
											leanSpans: [{ startLine: 2, startChar: 14, endLine: 2, endChar: 28 }],
											sourceMode: 'lean',
											origin: 'authored',
											englishSource: 'Since P, Q ∨ P.', originRelation: '1:1', nodeIds: [], implicitDetails: [], children: [], hasExpansion: false
										}
									]
								}
							]
						}
					]
				}
			]
		},
		[]
	);
	const eng = projectView(doc1, 'english').text;
	assert.ok(eng.includes('We consider two cases.'), 'should include split header');
	assert.ok(eng.includes('Since P, Q ∨ P.'), `must preserve child steps in English text, got:\n${eng}`);
});

test('Iter1 F4c: multi-line Lean def does not emit duplicate opaque body step', () => {
	const raw = [
		'def powerSet (A : Nat) : Nat :=',
		'  A + 1'
	].join('\n');
	const doc0 = createUnstructuredDocument(raw);
	const doc1 = reconcileInspection(
		doc0,
		{
			schemaVersion: 2,
			semanticTokens: [],
			lines: [],
			declarations: [
				{
					id: 'decl:powerSet',
					declName: 'powerSet',
					role: 'definition',
					span: { startLine: 0, startChar: 0, endLine: 1, endChar: 7 },
					headerSpan: { startLine: 0, startChar: 0, endLine: 0, endChar: 30 },
					headerOrigin: 'lean',
					isTermProof: true,
					englishHeader: 'distill def powerSet (A : Nat)\n  : Nat := A + 1',
					leanHeader: raw,
					verification: { status: 'verified', statementVerified: true, proofVerified: true, hasSorry: false, hasGaps: false, skippedPasses: [] },
					steps: []
				}
			]
		},
		[]
	);
	const eng = projectView(doc1, 'english').text;
	assert.ok(!eng.includes('⋯'), `multi-line def must not emit duplicate ⋯ line, got:\n${eng}`);
});

test('Iter4 F8: appending a new theorem in Code view preserves authored English prose of prior declarations', () => {
	const raw = [
		'import Distill',
		'open Distill Distill.English',
		'',
		'distill theorem subset property of intersection',
		'  Let A, B, and C be sets.',
		'  Suppose that C ⊆ A and C ⊆ B.',
		'  Then C ⊆ A ∩ B.',
		'proof',
		'  Let x ∈ C.',
		'  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.',
		'  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.'
	].join('\n');
	const initial = createUnstructuredDocument(raw);
	const fakeInspection: any = {
		declarations: [
			{
				id: 'decl:sub_inter',
				declName: 'sub_inter',
				role: 'theorem',
				sourceMode: 'english',
				span: { startLine: 3, startChar: 0, endLine: 10, endChar: 60 },
				englishHeader: raw.split('\n').slice(3, 8).join('\n'),
				leanHeader: 'theorem sub_inter : True := by',
				steps: [
					{ id: 's0', kind: 'intro', sourceMode: 'english', englishSource: 'Let x ∈ C.', leanSource: 'intro x hx', leanSpans: [{ startLine: 8, startChar: 2, endLine: 8, endChar: 12 }], children: [], implicitDetails: [] },
					{ id: 's1', kind: 'have', sourceMode: 'english', englishSource: 'Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.', leanSource: 'have hB : x ∈ B := h2 x hx', leanSpans: [{ startLine: 9, startChar: 2, endLine: 9, endChar: 85 }], children: [], implicitDetails: [] },
					{ id: 's2', kind: 'close', sourceMode: 'english', englishSource: 'Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.', leanSource: 'exact ⟨hA, hB⟩', leanSpans: [{ startLine: 10, startChar: 2, endLine: 10, endChar: 69 }], children: [], implicitDetails: [] }
				]
			}
		]
	};
	const doc = reconcileInspection(initial, fakeInspection, []);
	const leanProj = projectView(doc, 'lean');
	const extraLines = ['', 'theorem ui_extra (P : Prop) (hp : P) : P := by', '  exact hp'];
	const appendedLean = leanProj.text + '\n' + extraLines.join('\n');
	const op = mapViewChangeToOp(doc, 'lean', leanProj, {
		fromLine: leanProj.lines.length,
		toLineExclusive: leanProj.lines.length,
		replacementLines: extraLines,
		fullText: appendedLean
	});
	assert.ok(op, 'expected a BlockOp');
	const edited = applyBlockOp(doc, op!);
	const engAfter = projectView(edited, 'english').text;
	assert.ok(engAfter.includes('Similarly, because C ⊆ B'), 'Expected prior authored English prose to be preserved after appending in Code view, got:\n' + engAfter);
});

test('Iter5 F5: error-free Lean step with trailing comment or bare bullet must not leak raw Lean in Document view', () => {
	const raw = [
		'theorem t (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by',
		'  refine ⟨?_, ?_⟩ -- two parts',
		'  ·',
		'    exact hp',
		'  · exact hq'
	].join('\n');
	const initial = createUnstructuredDocument(raw);
	const fakeInspection: any = {
		declarations: [
			{
				id: 'decl:t',
				declName: 't',
				role: 'theorem',
				headerOrigin: 'lean',
				isTermProof: false,
				span: { startLine: 0, startChar: 0, endLine: 4, endChar: 12 },
				headerSpan: { startLine: 0, startChar: 0, endLine: 0, endChar: 54 },
				bodySpan: { startLine: 1, startChar: 2, endLine: 4, endChar: 12 },
				englishHeader: 'distill theorem t\n  Then P ∧ Q.',
				steps: [
					{ id: 's0', kind: 'split', sourceMode: 'lean', englishSource: 'We prove both parts.', leanSource: 'refine ⟨?_, ?_⟩', leanSpans: [{ startLine: 1, startChar: 2, endLine: 1, endChar: 17 }], children: [], implicitDetails: [] },
					{ id: 's1', kind: 'close', sourceMode: 'lean', englishSource: 'Therefore, P.', leanSource: 'exact hp', leanSpans: [{ startLine: 3, startChar: 4, endLine: 3, endChar: 12 }], children: [], implicitDetails: [] },
					{ id: 's2', kind: 'close', sourceMode: 'lean', englishSource: 'Therefore, Q.', leanSource: 'exact hq', leanSpans: [{ startLine: 4, startChar: 4, endLine: 4, endChar: 12 }], children: [], implicitDetails: [] }
				]
			}
		]
	};
	const doc = reconcileInspection(initial, fakeInspection, []);
	const eng = projectView(doc, 'english').text;
	assert.ok(!eng.includes('refine ⟨?_, ?_⟩'), 'raw refine tactic leaked into Document view:\n' + eng);
	assert.ok(!eng.includes('⋯ ·'), 'raw bare bullet leaked into Document view:\n' + eng);
});

test('Iter6 F10: stale english-header inspection must NOT overwrite a replaced pure-Lean buffer', () => {
	const freshLean = [
		'import Distill.English',
		'',
		'namespace UiAdv',
		'def MySet (α : Type) := α → Prop',
		'theorem t (P : Prop) (hp : P) : P := by',
		'  exact hp',
		'end UiAdv'
	].join('\n');
	const doc0 = createUnstructuredDocument(freshLean);
	// Simulate a stale inspection from an earlier English preset landing on line 3
	const staleInspection: any = {
		schemaVersion: 2,
		semanticTokens: [],
		lines: [],
		declarations: [
			{
				id: 'decl:subset_property_of_intersection',
				declName: 'subset_property_of_intersection',
				role: 'theorem',
				headerOrigin: 'english',
				isTermProof: false,
				span: { startLine: 3, startChar: 0, endLine: 6, endChar: 10 },
				headerSpan: { startLine: 3, startChar: 0, endLine: 4, endChar: 20 },
				englishHeader: 'distill theorem subset property of intersection\n  Then True.',
				leanHeader: 'theorem subset_property_of_intersection : True := by',
				verification: { status: 'verified', statementVerified: true, proofVerified: true, hasSorry: false, hasGaps: false, skippedPasses: [] },
				steps: []
			}
		]
	};
	const doc1 = reconcileInspection(doc0, staleInspection, []);
	const leanText = projectView(doc1, 'lean').text;
	assert.ok(!leanText.includes('subset_property_of_intersection'), 'stale preset overwrote fresh Lean buffer:\n' + leanText);
	assert.ok(leanText.includes('def MySet'), 'fresh Lean def was lost:\n' + leanText);
});

test('S2 F3: parent have step with nested gap child is marked admitted', () => {
	const raw = [
		'theorem t (P Q : Prop) (hq : Q) : P ∧ Q := by',
		'  have hp : P := by',
		'    sorry',
		'  exact ⟨hp, hq⟩'
	].join('\n');
	const doc0 = createUnstructuredDocument(raw);
	const fakeInspection: any = {
		schemaVersion: 2,
		semanticTokens: [],
		lines: [],
		declarations: [
			{
				id: 'decl:t',
				declName: 't',
				role: 'theorem',
				headerOrigin: 'lean',
				isTermProof: false,
				span: { startLine: 0, startChar: 0, endLine: 3, endChar: 16 },
				headerSpan: { startLine: 0, startChar: 0, endLine: 0, endChar: 45 },
				bodySpan: { startLine: 1, startChar: 2, endLine: 3, endChar: 16 },
				englishHeader: 'distill theorem t\n  Then P ∧ Q.',
				leanHeader: 'theorem t (P Q : Prop) (hq : Q) : P ∧ Q := by',
				verification: { status: 'sorry', statementVerified: true, proofVerified: false, hasSorry: true, hasGaps: true, skippedPasses: [] },
				steps: [
					{
						id: 's0',
						kind: 'have',
						sourceMode: 'lean',
						englishSource: 'We claim that P.',
						leanSource: 'have hp : P := by\n    sorry',
						leanSpans: [{ startLine: 1, startChar: 2, endLine: 2, endChar: 9 }],
						children: [
							{
								id: 's0.0',
								kind: 'gap',
								sourceMode: 'lean',
								englishSource: 'Proof omitted.',
								leanSource: 'sorry',
								leanSpans: [{ startLine: 2, startChar: 4, endLine: 2, endChar: 9 }],
								children: [],
								implicitDetails: []
							}
						],
						implicitDetails: []
					},
					{
						id: 's1',
						kind: 'close',
						sourceMode: 'lean',
						englishSource: 'Therefore, P ∧ Q.',
						leanSource: 'exact ⟨hp, hq⟩',
						leanSpans: [{ startLine: 3, startChar: 2, endLine: 3, endChar: 16 }],
						children: [],
						implicitDetails: []
					}
				]
			}
		]
	};
	const doc1 = reconcileInspection(doc0, fakeInspection, []);
	const decl = getDeclBlocks(doc1)[0];
	assert.ok(decl, 'declaration block expected');
	assert.equal(decl.steps[0].status, 'admitted', 'parent have step with nested gap must have status=admitted');
});

test('S2 F4: mixed Lean step inside English distill theorem preserves origin=lean', () => {
	const raw = [
		'distill theorem mix',
		'  Let P : Prop.',
		'  Suppose that P.',
		'  Then P.',
		'proof',
		'  exact ‹P›'
	].join('\n');
	const doc0 = createUnstructuredDocument(raw);
	const fakeInspection: any = {
		schemaVersion: 2,
		semanticTokens: [],
		lines: [],
		declarations: [
			{
				id: 'decl:mix',
				declName: 'mix',
				role: 'theorem',
				headerOrigin: 'english',
				isTermProof: false,
				span: { startLine: 0, startChar: 0, endLine: 5, endChar: 11 },
				headerSpan: { startLine: 0, startChar: 0, endLine: 4, endChar: 5 },
				bodySpan: { startLine: 5, startChar: 2, endLine: 5, endChar: 11 },
				englishHeader: raw.split('\n').slice(0, 5).join('\n'),
				leanHeader: 'theorem mix (P : Prop) (h : P) : P := by',
				verification: { status: 'verified', statementVerified: true, proofVerified: true, hasSorry: false, hasGaps: false, skippedPasses: [] },
				steps: [
					{
						id: 's0',
						kind: 'close',
						sourceMode: 'lean',
						englishSource: 'Therefore, P.',
						leanSource: 'exact ‹P›',
						leanSpans: [{ startLine: 5, startChar: 2, endLine: 5, endChar: 11 }],
						children: [],
						implicitDetails: []
					}
				]
			}
		]
	};
	const doc1 = reconcileInspection(doc0, fakeInspection, []);
	const decl = getDeclBlocks(doc1)[0];
	assert.ok(decl, 'declaration block expected');
	assert.equal(decl.steps[0].language, 'lean', 'mixed Lean step inside distill theorem must have language=lean');
});

test('S3 F6: serializeBlocks injects open Distill.English even when commented out in prelude', () => {
	const doc: BlockDocument = {
		structuredFromLean: true,
		blocks: [
			{ id: 'pre_0', kind: 'prelude', rawLines: ['import Distill', '-- open Distill.English', ''] },
			{
				id: 'decl:foo',
				kind: 'declaration',
				declName: 'foo',
				role: 'theorem',
				headerLanguage: 'english',
				isTermProof: false,
				rawHeaderLines: ['distill theorem foo', '  Then True.', 'proof'],
				englishHeaderLines: ['distill theorem foo', '  Then True.', 'proof'],
				leanHeaderLines: ['theorem foo : True := by'],
				steps: [
					{
						id: 's0',
						origin: 'authored',
						kind: 'close',
						language: 'english',
						status: 'verified',
						rawLines: ['  Therefore, True.'],
						indent: '  ',
						nestingDepth: 0,
						englishLines: ['  Therefore, True.'],
						leanLines: ['  exact trivial'],
						children: [],
						expanded: false
					}
				]
			}
		]
	};
	const serialized = serializeBlocks(doc);
	const hasUncommentedOpen = serialized
		.split('\n')
		.some((l: string) => /^\s*open\b.*\bDistill\.English\b/.test(l.split('--')[0]));
	assert.equal(hasUncommentedOpen, true, 'serializeBlocks must inject active open Distill.English:\n' + serialized);
});

test('S3 F7: cloneBlockDocument deep-copies verifiedGivenAdmitted array', () => {
	const doc: BlockDocument = {
		structuredFromLean: true,
		blocks: [
			{
				id: 'decl:t',
				kind: 'declaration',
				declName: 't',
				role: 'theorem',
				headerLanguage: 'lean',
				isTermProof: false,
				rawHeaderLines: ['theorem t : True := by'],
				englishHeaderLines: null,
				leanHeaderLines: null,
				steps: [
					{
						id: 's0',
						origin: 'authored',
						kind: 'close',
						language: 'lean',
						status: 'verified_given_admitted',
						rawLines: ['  trivial'],
						indent: '  ',
						nestingDepth: 0,
						englishLines: null,
						leanLines: null,
						children: [],
						expanded: false,
						verifiedGivenAdmitted: [1]
					}
				]
			}
		]
	};
	const cloned = cloneBlockDocument(doc);
	getDeclBlocks(cloned)[0].steps[0].verifiedGivenAdmitted!.push(2);
	assert.deepEqual(
		getDeclBlocks(doc)[0].steps[0].verifiedGivenAdmitted,
		[1],
		'mutating clone must not mutate original'
	);
});
