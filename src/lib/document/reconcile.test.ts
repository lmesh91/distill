/* eslint-disable @typescript-eslint/no-explicit-any -- fixtures are partial inspections */
import test from 'node:test';
import assert from 'node:assert/strict';
import {
	applyBlockOp,
	cloneBlockDocument,
	createUnstructuredDocument,
	type DocumentInspection,
	getDeclBlocks,
	getStepAtPath,
	mapViewChangeToOp,
	projectView,
	reconcileInspection,
	serializeBlocks,
	toggleStepExpanded,
	type BlockDocument
} from './hybridDocument.ts';
import { buildPreviewMeta } from '../editor/livePreview.ts';
import { walkAuthoredSteps } from './types.ts';
import { checked, detailOf, leanStep, lineSpan, proofDocument } from './proofFixture.ts';

test('English projection preserves induction and cases child steps', () => {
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
					englishHeader:
						'distill theorem t cases\n  Let P, Q : Prop.\n  Suppose that P ∨ Q.\n  Then Q ∨ P.',
					leanHeader: 'theorem t_cases (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by',
					verification: {
						status: 'verified',
						statementVerified: true,
						proofVerified: true,
						hasSorry: false,
						hasGaps: false,
						skippedPasses: []
					},
					steps: [
						{
							id: 'step:t_cases:0',
							kind: 'split',
							text: [{ kind: 'text', text: 'We consider two cases.' }],
							leanSpans: [{ startLine: 1, startChar: 2, endLine: 3, endChar: 28 }],
							sourceMode: 'lean',
							origin: 'authored',
							englishSource: 'We consider two cases.',
							originRelation: '1:1',
							nodeIds: [],
							hasExpansion: true,
							children: [
								{
									id: 'step:t_cases:0.0',
									kind: 'branch',
									text: [{ kind: 'text', text: 'First, we show that Q ∨ P.' }],
									leanSpans: [{ startLine: 2, startChar: 4, endLine: 2, endChar: 28 }],
									sourceMode: 'lean',
									origin: 'authored',
									englishSource: 'First, we show that Q ∨ P.',
									originRelation: '1:1',
									nodeIds: [],
									hasExpansion: true,
									children: [
										{
											id: 'step:t_cases:0.0.0',
											kind: 'close',
											text: [{ kind: 'text', text: 'Since P, Q ∨ P.' }],
											leanSpans: [{ startLine: 2, startChar: 14, endLine: 2, endChar: 28 }],
											sourceMode: 'lean',
											origin: 'authored',
											englishSource: 'Since P, Q ∨ P.',
											originRelation: '1:1',
											nodeIds: [],
											children: [],
											hasExpansion: false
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
	assert.ok(
		eng.includes('Since P, Q ∨ P.'),
		`must preserve child steps in English text, got:\n${eng}`
	);
});

test('multi-line Lean def does not emit duplicate opaque body step', () => {
	const raw = ['def powerSet (A : Nat) : Nat :=', '  A + 1'].join('\n');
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
					verification: {
						status: 'verified',
						statementVerified: true,
						proofVerified: true,
						hasSorry: false,
						hasGaps: false,
						skippedPasses: []
					},
					steps: []
				}
			]
		},
		[]
	);
	const eng = projectView(doc1, 'english').text;
	assert.ok(!eng.includes('⋯'), `multi-line def must not emit duplicate ⋯ line, got:\n${eng}`);
});

test('appending a new theorem in Code view preserves authored English prose of prior declarations', () => {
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
					{
						id: 's0',
						kind: 'intro',
						sourceMode: 'english',
						englishSource: 'Let x ∈ C.',
						leanSource: 'intro x hx',
						leanSpans: [{ startLine: 8, startChar: 2, endLine: 8, endChar: 12 }],
						children: []
					},
					{
						id: 's1',
						kind: 'have',
						sourceMode: 'english',
						englishSource:
							'Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.',
						leanSource: 'have hB : x ∈ B := h2 x hx',
						leanSpans: [{ startLine: 9, startChar: 2, endLine: 9, endChar: 85 }],
						children: []
					},
					{
						id: 's2',
						kind: 'close',
						sourceMode: 'english',
						englishSource: 'Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.',
						leanSource: 'exact ⟨hA, hB⟩',
						leanSpans: [{ startLine: 10, startChar: 2, endLine: 10, endChar: 69 }],
						children: []
					}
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
	assert.ok(
		engAfter.includes('Similarly, because C ⊆ B'),
		'Expected prior authored English prose to be preserved after appending in Code view, got:\n' +
			engAfter
	);
});

test('a definition in Lean stays as it is typed until it says something', () => {
	const shown = (source: string, english: string) => {
		const lines = source.split('\n');
		const last = lines.length - 1;
		const span = { startLine: 0, startChar: 0, endLine: last, endChar: lines[last].length };
		const decl = {
			id: 'd',
			declName: 'one',
			role: 'definition',
			isTermProof: true,
			span,
			headerSpan: { ...span, endLine: 0 },
			englishHeader: { text: english, doubt: 'meaning' }
		};
		const inspection = { declarations: [decl] } as unknown as DocumentInspection;
		const doc = reconcileInspection(createUnstructuredDocument(source), inspection, []);
		assert.equal(serializeBlocks(doc), source);
		return projectView(doc, 'english').text;
	};
	assert.equal(shown('def one :', 'distill def one\n  : sorry := sorry'), 'def one :');
	const said = 'distill def one\n  We define one to be 1.';
	assert.equal(shown('def one : Nat :=\n1', said), said);
	assert.equal(
		shown('def one : Nat := sorry', 'distill def one\n  : sorry'),
		'distill def one\n  : sorry'
	);
});

test('a heading pasted between two theorems in Document view becomes text', () => {
	const src = [
		'import Distill',
		'',
		'theorem a (P : Prop) (h : P) : P := by',
		'  exact h',
		'',
		'theorem b (P : Prop) (h : P) : P := by',
		'  exact h'
	];
	const declaration = (name: string, startLine: number) => ({
		id: name,
		declName: name,
		role: 'theorem',
		sourceMode: 'lean',
		span: { startLine, startChar: 0, endLine: startLine + 1, endChar: 9 },
		englishHeader: `distill theorem ${name}\nproof`,
		leanHeader: src[startLine],
		steps: [
			{
				id: `${name}0`,
				kind: 'close',
				sourceMode: 'lean',
				text: 'This is assumed.',
				leanSource: 'exact h',
				leanSpans: [{ startLine: startLine + 1, startChar: 2, endLine: startLine + 1, endChar: 9 }],
				children: []
			}
		]
	});
	const inspection: any = { declarations: [declaration('a', 2), declaration('b', 5)] };
	const doc = reconcileInspection(createUnstructuredDocument(src.join('\n')), inspection, []);
	const view = projectView(doc, 'english');
	const end = view.owners.findIndex((o) => o.kind === 'step');
	for (const at of [end, end + 1]) {
		const pasted = ['', '# Heading', '', 'def c := 1'];
		const lines = [...view.lines.slice(0, at + 1), ...pasted, ...view.lines.slice(at + 1)];
		const op = mapViewChangeToOp(doc, 'english', view, {
			fromLine: at,
			toLineExclusive: at + 1,
			replacementLines: [view.lines[at], ...pasted],
			fullText: lines.join('\n'),
			oldLineCount: view.lines.length
		});
		const after = serializeBlocks(applyBlockOp(doc, op!));
		assert.match(after, /^\/- # Heading -\/$/m);
		assert.match(after, /^def c := 1$/m);
		assert.ok(after.startsWith(src.slice(0, 4).join('\n')));
		assert.ok(after.endsWith(src.slice(5).join('\n')));
	}
});

test('error-free Lean step with trailing comment or bare bullet must not leak raw Lean in Document view', () => {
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
					{
						id: 's0',
						kind: 'split',
						sourceMode: 'lean',
						englishSource: 'We prove both parts.',
						leanSource: 'refine ⟨?_, ?_⟩',
						leanSpans: [{ startLine: 1, startChar: 2, endLine: 1, endChar: 17 }],
						children: []
					},
					{
						id: 's1',
						kind: 'close',
						sourceMode: 'lean',
						englishSource: 'Therefore, P.',
						leanSource: 'exact hp',
						leanSpans: [{ startLine: 3, startChar: 4, endLine: 3, endChar: 12 }],
						children: []
					},
					{
						id: 's2',
						kind: 'close',
						sourceMode: 'lean',
						englishSource: 'Therefore, Q.',
						leanSource: 'exact hq',
						leanSpans: [{ startLine: 4, startChar: 4, endLine: 4, endChar: 12 }],
						children: []
					}
				]
			}
		]
	};
	const doc = reconcileInspection(initial, fakeInspection, []);
	const eng = projectView(doc, 'english').text;
	assert.ok(
		!eng.includes('refine ⟨?_, ?_⟩'),
		'raw refine tactic leaked into Document view:\n' + eng
	);
	assert.ok(!eng.includes('⋯ ·'), 'raw bare bullet leaked into Document view:\n' + eng);
});

test('stale english-header inspection must NOT overwrite a replaced pure-Lean buffer', () => {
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
				verification: {
					status: 'verified',
					statementVerified: true,
					proofVerified: true,
					hasSorry: false,
					hasGaps: false,
					skippedPasses: []
				},
				steps: []
			}
		]
	};
	const doc1 = reconcileInspection(doc0, staleInspection, []);
	const leanText = projectView(doc1, 'lean').text;
	assert.ok(
		!leanText.includes('subset_property_of_intersection'),
		'stale preset overwrote fresh Lean buffer:\n' + leanText
	);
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
				verification: {
					status: 'sorry',
					statementVerified: true,
					proofVerified: false,
					hasSorry: true,
					hasGaps: true,
					skippedPasses: []
				},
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
								children: []
							}
						]
					},
					{
						id: 's1',
						kind: 'close',
						sourceMode: 'lean',
						englishSource: 'Therefore, P ∧ Q.',
						leanSource: 'exact ⟨hp, hq⟩',
						leanSpans: [{ startLine: 3, startChar: 2, endLine: 3, endChar: 16 }],
						children: []
					}
				]
			}
		]
	};
	const doc1 = reconcileInspection(doc0, fakeInspection, []);
	const decl = getDeclBlocks(doc1)[0];
	assert.ok(decl, 'declaration block expected');
	assert.equal(
		decl.steps[0].status,
		'admitted',
		'parent have step with nested gap must have status=admitted'
	);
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
				verification: {
					status: 'verified',
					statementVerified: true,
					proofVerified: true,
					hasSorry: false,
					hasGaps: false,
					skippedPasses: []
				},
				steps: [
					{
						id: 's0',
						kind: 'close',
						sourceMode: 'lean',
						englishSource: 'Therefore, P.',
						leanSource: 'exact ‹P›',
						leanSpans: [{ startLine: 5, startChar: 2, endLine: 5, endChar: 11 }],
						children: []
					}
				]
			}
		]
	};
	const doc1 = reconcileInspection(doc0, fakeInspection, []);
	const decl = getDeclBlocks(doc1)[0];
	assert.ok(decl, 'declaration block expected');
	assert.equal(
		decl.steps[0].language,
		'lean',
		'mixed Lean step inside distill theorem must have language=lean'
	);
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
	assert.equal(
		hasUncommentedOpen,
		true,
		'serializeBlocks must inject active open Distill.English:\n' + serialized
	);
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

test('identical lines in two branches keep separate state when editing or folding one', () => {
	const src = [
		'import Distill',
		'open Distill Distill.English',
		'',
		'distill theorem ext_symm',
		'  Let A be a set.',
		'  Then A = A.',
		'proof',
		'  By set extensionality, it suffices to show that A ⊆ A and A ⊆ A.',
		'  First, we show that A ⊆ A.',
		'    Let x ∈ A.',
		'    exact hx',
		'  Next, we show that A ⊆ A.',
		'    Let x ∈ A.',
		'    exact hx'
	].join('\n');
	const insp = {
		declarations: [
			{
				id: 'd1',
				declName: 'ext_symm',
				role: 'theorem',
				headerOrigin: 'english',
				isTermProof: false,
				span: { startLine: 3, startChar: 0, endLine: 13, endChar: 12 },
				headerSpan: { startLine: 3, startChar: 0, endLine: 6, endChar: 5 },
				bodySpan: { startLine: 7, startChar: 2, endLine: 13, endChar: 12 },
				steps: [
					{
						id: 's_ext',
						origin: 'authored',
						kind: 'split',
						sourceMode: 'english',
						englishSource: 'By set extensionality, it suffices to show that A ⊆ A and A ⊆ A.',
						leanSource: 'apply Distill.Set.ext',
						leanSpans: [{ startLine: 7, startChar: 2, endLine: 7, endChar: 68 }],
						children: []
					},
					{
						id: 's_b0',
						origin: 'authored',
						kind: 'goal',
						sourceMode: 'english',
						englishSource: 'First, we show that A ⊆ A.',
						leanSource: '· intro x hx\n  exact hx',
						leanFrame: { opener: [], bullet: true, closer: [] },
						leanSpans: [{ startLine: 8, startChar: 2, endLine: 8, endChar: 28 }],
						children: [
							{
								id: 's_b0_intro',
								origin: 'authored',
								kind: 'intro',
								sourceMode: 'english',
								englishSource: 'Let x ∈ A.',
								leanSource: 'intro x hx',
								leanSpans: [{ startLine: 9, startChar: 4, endLine: 9, endChar: 14 }],
								children: [
									{
										id: 'g_b0_u',
										origin: 'generated',
										kind: 'unfold',
										englishSource: 'By the definition of subset.',
										leanSource: 'dsimp',
										leanSpans: []
									}
								]
							},
							{
								id: 's_b0_close',
								origin: 'authored',
								kind: 'close',
								sourceMode: 'lean',
								englishSource: 'Since x ∈ A, x ∈ A.',
								leanSource: 'exact hx',
								leanSpans: [{ startLine: 10, startChar: 4, endLine: 10, endChar: 12 }],
								children: []
							}
						]
					},
					{
						id: 's_b1',
						origin: 'authored',
						kind: 'goal',
						sourceMode: 'english',
						englishSource: 'Next, we show that A ⊆ A.',
						leanSource: '· intro x hx\n  exact hx',
						leanFrame: { opener: [], bullet: true, closer: [] },
						leanSpans: [{ startLine: 11, startChar: 2, endLine: 11, endChar: 27 }],
						children: [
							{
								id: 's_b1_intro',
								origin: 'authored',
								kind: 'intro',
								sourceMode: 'english',
								englishSource: 'Let x ∈ A.',
								leanSource: 'intro x hx',
								leanSpans: [{ startLine: 12, startChar: 4, endLine: 12, endChar: 14 }],
								children: [
									{
										id: 'g_b1_u',
										origin: 'generated',
										kind: 'unfold',
										englishSource: 'By the definition of subset.',
										leanSource: 'dsimp',
										leanSpans: []
									}
								]
							},
							{
								id: 's_b1_close',
								origin: 'authored',
								kind: 'close',
								sourceMode: 'lean',
								englishSource: 'Since x ∈ A, x ∈ A.',
								leanSource: 'exact hx',
								leanSpans: [{ startLine: 13, startChar: 4, endLine: 13, endChar: 12 }],
								children: []
							}
						]
					}
				]
			}
		]
	} as any;

	let doc = reconcileInspection(createUnstructuredDocument(src), insp, []);
	const decl0 = getDeclBlocks(doc)[0];
	const b0Intro = getStepAtPath(decl0.steps, [1, 0])!;
	const b1Intro = getStepAtPath(decl0.steps, [2, 0])!;
	const b0Close = getStepAtPath(decl0.steps, [1, 1])!;
	const b1Close = getStepAtPath(decl0.steps, [2, 1])!;
	assert.notEqual(b0Intro.id, b1Intro.id);
	assert.notEqual(b0Close.id, b1Close.id);

	// Fold/expand only branch 0's `Let x ∈ A.` and re-reconcile
	doc = toggleStepExpanded(doc, b0Intro.id);
	const doc2 = reconcileInspection(doc, insp, []);
	const decl2 = getDeclBlocks(doc2)[0];
	assert.equal(getStepAtPath(decl2.steps, [1, 0])!.expanded, true);
	assert.equal(getStepAtPath(decl2.steps, [2, 0])!.expanded, false);
	assert.equal(getStepAtPath(decl2.steps, [1, 0])!.id, b0Intro.id);
	assert.equal(getStepAtPath(decl2.steps, [2, 0])!.id, b1Intro.id);

	// Edit branch 0's `exact hx` in Lean view; branch 1's `exact hx` stays untouched
	const leanProj = projectView(doc2, 'lean');
	const proofLines = leanProj.lines.slice(-4);
	assert.deepEqual(proofLines, [
		'  · intro x hx',
		'    exact hx',
		'  · intro x hx',
		'    exact hx'
	]);
	const b0CloseLine = leanProj.owners.findIndex((o) => o.stepId === b0Close.id);
	assert.ok(b0CloseLine >= 0);
	const editedLines = [...leanProj.lines];
	editedLines[b0CloseLine] = '    assumption';
	const op = mapViewChangeToOp(doc2, 'lean', leanProj, {
		fromLine: b0CloseLine,
		toLineExclusive: b0CloseLine + 1,
		replacementLines: ['    assumption'],
		fullText: editedLines.join('\n'),
		oldLineCount: leanProj.lines.length
	});
	assert.ok(op);
	const doc3 = applyBlockOp(doc2, op!);
	const decl3 = getDeclBlocks(doc3)[0];
	assert.deepEqual(getStepAtPath(decl3.steps, [1, 1])!.rawLines, ['    assumption']);
	assert.deepEqual(getStepAtPath(decl3.steps, [2, 1])!.rawLines, ['    exact hx']);
	assert.equal(getStepAtPath(decl3.steps, [2, 1])!.id, b1Close.id);

	// The bullet belongs to the section, so editing the step behind it changes only the step.
	const bulletLine = leanProj.lines.indexOf('  · intro x hx');
	const retyped = leanProj.lines.toSpliced(bulletLine, 1, '  · intro y hy');
	const op4 = mapViewChangeToOp(doc2, 'lean', leanProj, {
		fromLine: bulletLine,
		toLineExclusive: bulletLine + 1,
		replacementLines: ['  · intro y hy'],
		fullText: retyped.join('\n'),
		oldLineCount: leanProj.lines.length
	});
	const doc4 = applyBlockOp(doc2, op4!);
	assert.equal(projectView(doc4, 'lean').text, retyped.join('\n'));
	const decl4 = getDeclBlocks(doc4)[0];
	assert.deepEqual(getStepAtPath(decl4.steps, [1, 0])!.rawLines, ['    intro y hy']);
	assert.deepEqual(getStepAtPath(decl4.steps, [1])!.rawLines, ['  First, we show that A ⊆ A.']);
});

test('folding, deleting, and editing a child at depth >= 2 in both views', () => {
	const src = [
		'import Distill',
		'open Distill Distill.English',
		'',
		'distill theorem nested_goal',
		'  Let A and B be sets.',
		'  Then A ∩ B ⊆ A.',
		'proof',
		'  We show that A ∩ B ⊆ A.',
		'    We show that x ∈ A.',
		'      Since x ∈ A ∩ B, x ∈ A.'
	].join('\n');
	const insp = {
		declarations: [
			{
				id: 'd_nest',
				declName: 'nested_goal',
				role: 'theorem',
				headerOrigin: 'english',
				isTermProof: false,
				span: { startLine: 3, startChar: 0, endLine: 9, endChar: 29 },
				headerSpan: { startLine: 3, startChar: 0, endLine: 6, endChar: 5 },
				bodySpan: { startLine: 7, startChar: 2, endLine: 9, endChar: 29 },
				steps: [
					{
						id: 'g0',
						origin: 'authored',
						kind: 'goal',
						sourceMode: 'english',
						englishSource: 'We show that A ∩ B ⊆ A.',
						leanSource: '· exact hx.1',
						leanSpans: [{ startLine: 7, startChar: 2, endLine: 7, endChar: 25 }],
						children: [
							{
								id: 'g1',
								origin: 'authored',
								kind: 'goal',
								sourceMode: 'english',
								englishSource: 'We show that x ∈ A.',
								leanSource: 'exact hx.1',
								leanSpans: [{ startLine: 8, startChar: 4, endLine: 8, endChar: 23 }],
								children: [
									{
										id: 'g2',
										origin: 'authored',
										kind: 'close',
										sourceMode: 'english',
										englishSource: 'Since x ∈ A ∩ B, x ∈ A.',
										leanSource: 'exact hx.1',
										leanSpans: [{ startLine: 9, startChar: 6, endLine: 9, endChar: 29 }],
										children: [
											{
												id: 'det_g2',
												origin: 'generated',
												kind: 'justification',
												englishSource: 'By left projection.',
												leanSource: 'exact hx.1',
												leanSpans: []
											}
										]
									}
								]
							}
						]
					}
				]
			}
		]
	} as any;

	let doc = reconcileInspection(createUnstructuredDocument(src), insp, []);
	const leaf = getStepAtPath(getDeclBlocks(doc)[0].steps, [0, 0, 0])!;
	assert.equal(leaf.nestingDepth, 2);

	// 1. Fold/expand depth-2 child
	doc = toggleStepExpanded(doc, leaf.id);
	const engExpanded = projectView(doc, 'english');
	assert.ok(engExpanded.lines.some((l) => l.includes('By left projection.')));
	doc = toggleStepExpanded(doc, leaf.id);

	// 2. Edit depth-2 child in English view
	const engProj = projectView(doc, 'english');
	const leafLine = engProj.owners.findIndex((o) => o.stepId === leaf.id);
	assert.ok(leafLine >= 0);
	const modLines = [...engProj.lines];
	modLines[leafLine] = '      Therefore x ∈ A.';
	const editOp = mapViewChangeToOp(doc, 'english', engProj, {
		fromLine: leafLine,
		toLineExclusive: leafLine + 1,
		replacementLines: ['      Therefore x ∈ A.'],
		fullText: modLines.join('\n'),
		oldLineCount: engProj.lines.length
	});
	assert.ok(editOp && editOp.op === 'replace_steps');
	const editedDoc = applyBlockOp(doc, editOp!);
	assert.deepEqual(getStepAtPath(getDeclBlocks(editedDoc)[0].steps, [0, 0, 0])!.rawLines, [
		'      Therefore x ∈ A.'
	]);
	assert.deepEqual(getStepAtPath(getDeclBlocks(editedDoc)[0].steps, [0, 0])!.rawLines, [
		'    We show that x ∈ A.'
	]);

	// 3. Delete depth-2 child in English view
	const delLines = [...engProj.lines];
	delLines.splice(leafLine, 1);
	const delOp = mapViewChangeToOp(doc, 'english', engProj, {
		fromLine: leafLine,
		toLineExclusive: leafLine + 1,
		replacementLines: [],
		fullText: delLines.join('\n'),
		oldLineCount: engProj.lines.length
	});
	assert.ok(delOp && delOp.op === 'delete_steps');
	const deletedDoc = applyBlockOp(doc, delOp!);
	assert.equal(
		getStepAtPath(getDeclBlocks(deletedDoc)[0].steps, [0, 0])!.children.filter(
			(c) => c.origin === 'authored'
		).length,
		0
	);

	// 4. Edit and delete a depth-2 Lean-authored child in Lean view
	const leanSrc = [
		'theorem t : True := by',
		'  constructor',
		'  · constructor',
		'    · exact trivial'
	].join('\n');
	const leanInsp = {
		declarations: [
			{
				id: 'd_lean',
				declName: 't',
				role: 'theorem',
				headerOrigin: 'lean',
				isTermProof: false,
				span: { startLine: 0, startChar: 0, endLine: 3, endChar: 19 },
				headerSpan: { startLine: 0, startChar: 0, endLine: 0, endChar: 22 },
				bodySpan: { startLine: 1, startChar: 2, endLine: 3, endChar: 19 },
				steps: [
					{
						id: 'l0',
						origin: 'authored',
						kind: 'split',
						sourceMode: 'lean',
						englishSource: 'We prove both parts.',
						leanSource: 'constructor',
						leanSpans: [{ startLine: 1, startChar: 2, endLine: 1, endChar: 13 }],
						children: [
							{
								id: 'l1',
								origin: 'authored',
								kind: 'branch',
								sourceMode: 'lean',
								englishSource: 'First part.',
								leanSource: '· constructor',
								leanSpans: [{ startLine: 2, startChar: 2, endLine: 3, endChar: 19 }],
								children: [
									{
										id: 'l1a',
										origin: 'authored',
										kind: 'split',
										sourceMode: 'lean',
										englishSource: 'Split again.',
										leanSource: 'constructor',
										leanSpans: [{ startLine: 2, startChar: 4, endLine: 2, endChar: 15 }],
										children: []
									},
									{
										id: 'l2',
										origin: 'authored',
										kind: 'close',
										sourceMode: 'lean',
										englishSource: 'Trivial.',
										leanSource: '· exact trivial',
										leanSpans: [{ startLine: 3, startChar: 4, endLine: 3, endChar: 19 }],
										children: []
									}
								]
							}
						]
					}
				]
			}
		]
	} as any;
	const leanDoc = reconcileInspection(createUnstructuredDocument(leanSrc), leanInsp, []);
	const l2 = getStepAtPath(getDeclBlocks(leanDoc)[0].steps, [0, 0, 1])!;
	const lp = projectView(leanDoc, 'lean');
	const l2Line = lp.owners.findIndex((o) => o.stepId === l2.id);
	assert.ok(l2Line >= 0);
	const lMod = [...lp.lines];
	lMod[l2Line] = '    · trivial';
	const lEditOp = mapViewChangeToOp(leanDoc, 'lean', lp, {
		fromLine: l2Line,
		toLineExclusive: l2Line + 1,
		replacementLines: ['    · trivial'],
		fullText: lMod.join('\n'),
		oldLineCount: lp.lines.length
	});
	assert.ok(lEditOp && lEditOp.op === 'replace_steps');
	const leanEdited = applyBlockOp(leanDoc, lEditOp!);
	assert.deepEqual(getStepAtPath(getDeclBlocks(leanEdited)[0].steps, [0, 0, 1])!.rawLines, [
		'    · trivial'
	]);
});

test('editing one branch of a Lean-authored split from English view leaves sibling branch untouched', () => {
	const src = [
		'theorem or_em (P : Prop) : P ∨ ¬P := by',
		'  by_cases h : P',
		'  · exact Or.inl h',
		'  · exact Or.inr h'
	].join('\n');
	const insp = {
		declarations: [
			{
				id: 'd_em',
				declName: 'or_em',
				role: 'theorem',
				headerOrigin: 'lean',
				isTermProof: false,
				span: { startLine: 0, startChar: 0, endLine: 3, endChar: 18 },
				headerSpan: { startLine: 0, startChar: 0, endLine: 0, endChar: 39 },
				bodySpan: { startLine: 1, startChar: 2, endLine: 3, endChar: 18 },
				steps: [
					{
						id: 'bc',
						origin: 'authored',
						kind: 'opaque',
						sourceMode: 'lean',
						englishSource: 'This step is proved in Lean (by by_cases).',
						leanSource: 'by_cases h : P',
						leanSpans: [{ startLine: 1, startChar: 2, endLine: 1, endChar: 16 }],
						children: []
					},
					{
						id: 'br0',
						origin: 'authored',
						kind: 'branch',
						sourceMode: 'lean',
						englishSource: 'Case P holds.',
						leanSource: '· exact Or.inl h',
						leanSpans: [{ startLine: 2, startChar: 2, endLine: 2, endChar: 18 }],
						children: [
							{
								id: 'br0_c',
								origin: 'authored',
								kind: 'close',
								sourceMode: 'lean',
								englishSource: 'Since P, P ∨ ¬P.',
								leanSource: 'exact Or.inl h',
								leanSpans: [{ startLine: 2, startChar: 4, endLine: 2, endChar: 18 }],
								children: []
							}
						]
					},
					{
						id: 'br1',
						origin: 'authored',
						kind: 'branch',
						sourceMode: 'lean',
						englishSource: 'Case ¬P holds.',
						leanSource: '· exact Or.inr h',
						leanSpans: [{ startLine: 3, startChar: 2, endLine: 3, endChar: 18 }],
						children: [
							{
								id: 'br1_c',
								origin: 'authored',
								kind: 'close',
								sourceMode: 'lean',
								englishSource: 'Since ¬P, P ∨ ¬P.',
								leanSource: 'exact Or.inr h',
								leanSpans: [{ startLine: 3, startChar: 4, endLine: 3, endChar: 18 }],
								children: []
							}
						]
					}
				]
			}
		]
	} as any;

	const doc = reconcileInspection(createUnstructuredDocument(src), insp, []);
	const engProj = projectView(doc, 'english');
	const br0ChildLine = engProj.lines.findIndex((l) => l.includes('Since P, P ∨ ¬P.'));
	assert.ok(br0ChildLine >= 0);

	const mod = [...engProj.lines];
	mod[br0ChildLine] = '    Therefore, P ∨ ¬P.';
	const op = mapViewChangeToOp(doc, 'english', engProj, {
		fromLine: br0ChildLine,
		toLineExclusive: br0ChildLine + 1,
		replacementLines: ['    Therefore, P ∨ ¬P.'],
		fullText: mod.join('\n'),
		oldLineCount: engProj.lines.length
	});
	assert.ok(op);
	const next = applyBlockOp(doc, op!);
	const decl = getDeclBlocks(next)[0];
	assert.equal(getStepAtPath(decl.steps, [1, 0])!.language, 'english');
	assert.deepEqual(getStepAtPath(decl.steps, [1, 0])!.rawLines, ['    Therefore, P ∨ ¬P.']);
	// Sibling branch [2] and its child [2, 0] remain untouched Lean
	assert.equal(getStepAtPath(decl.steps, [2])!.language, 'lean');
	assert.equal(getStepAtPath(decl.steps, [2, 0])!.language, 'lean');
	assert.deepEqual(getStepAtPath(decl.steps, [2, 0])!.rawLines, ['  · exact Or.inr h']);
});

test('Declarations on neighbouring lines are shown once, and edited one at a time', () => {
	const lines = [
		'import Distill',
		'@[distill_adjective "even"] def Even (n : ℤ) : Prop := ∃ k, n = 2 * k',
		'@[distill_phrase "{1} and {2} are disjoint"] def Disjoint (A B : Set α) : Prop := A ∩ B = ∅',
		'@[simp]',
		'theorem even_iff (n : ℤ) : Even n ↔ ∃ k, n = 2 * k := Iff.rfl'
	];
	const decl = (declName: string, role: string, span: ReturnType<typeof lineSpan>) => ({
		id: `decl:${declName}`,
		declName,
		role,
		span,
		headerSpan: span,
		isTermProof: true,
		verification: checked,
		steps: []
	});
	const doc = reconcileInspection(
		createUnstructuredDocument(lines.join('\n')),
		{
			schemaVersion: 2,
			semanticTokens: [],
			lines: [],
			declarations: [
				decl('Even', 'definition', lineSpan(1)),
				decl('Disjoint', 'definition', lineSpan(2)),
				decl('even_iff', 'theorem', lineSpan(3, 4)),
				// `@[to_additive]` and the like: another declaration made by the same lines.
				decl('even_iff_made', 'theorem', lineSpan(3, 4))
			]
		} as any,
		[]
	);
	assert.ok(serializeBlocks(doc).endsWith(lines.join('\n')));
	const code = projectView(doc, 'lean');
	assert.deepEqual(code.lines, lines);
	assert.deepEqual(
		getDeclBlocks(doc).map((d) => d.declName),
		['Even', 'Disjoint', 'even_iff']
	);
	for (const line of [1, 2, 3]) {
		const edited = lines.with(line, `${lines[line]} -- edited`);
		const op = mapViewChangeToOp(doc, 'lean', code, {
			fromLine: line,
			toLineExclusive: line + 1,
			replacementLines: [edited[line]],
			fullText: edited.join('\n'),
			oldLineCount: lines.length
		});
		assert.ok(op, `an edit of line ${line} is understood`);
		assert.equal(serializeBlocks(applyBlockOp(doc, op)), edited.join('\n'));
	}
});

test('A definition is shown and edited in English like a theorem statement', () => {
	const lean = [
		'/-- Twice another integer. -/',
		'@[distill_adjective "even"]',
		'def Even (n : ℤ) : Prop := ∃ k, n = 2 * k',
		'distill adjective "inhabited" (A : Set α) := ∃ x, x ∈ A'
	];
	const even = [
		'distill def even number',
		'  Let n be an integer.',
		'  We say that n is even if there exists k such that n = 2 * k.'
	];
	const inhabited = [
		'distill def inhabited',
		'  Let A be a set.',
		'  We say that A is inhabited if there exists x such that x ∈ A.'
	];
	const decl = (declName: string, startLine: number, endLine: number, english: string[]) => ({
		id: `decl:${declName}`,
		declName,
		title: english[0].slice('distill def '.length),
		role: 'definition',
		span: lineSpan(startLine, endLine),
		headerSpan: lineSpan(startLine, endLine),
		headerOrigin: 'lean',
		isTermProof: true,
		englishHeader: english.join('\n'),
		statement: [{ kind: 'text', text: english.slice(1).join(' ').replaceAll('  ', ' ').trim() }],
		verification: checked,
		steps: []
	});
	const doc = reconcileInspection(
		createUnstructuredDocument(lean.join('\n')),
		{
			schemaVersion: 2,
			semanticTokens: [],
			lines: [],
			declarations: [decl('Even', 0, 2, even), decl('inhabited', 3, 3, inhabited)]
		} as any,
		[]
	);
	assert.deepEqual(projectView(doc, 'lean').lines, lean);
	const view = projectView(doc, 'english');
	assert.deepEqual(view.lines, [...even, ...inhabited], 'no attributes and no commands');
	assert.deepEqual(
		view.lines.map((_, i) => buildPreviewMeta(doc, view).lineRoles?.get(i)),
		['even number', 'inhabited'].flatMap((title) => [
			{ kind: 'callout_header', title, role: 'definition', defBody: undefined },
			{ kind: 'callout_body', isDef: true, isCode: false },
			{ kind: 'callout_body', isDef: true, isCode: false }
		])
	);

	const line = '  Let m be an integer.';
	const op = mapViewChangeToOp(doc, 'english', view, {
		fromLine: 1,
		toLineExclusive: 2,
		replacementLines: [line],
		fullText: view.lines.with(1, line).join('\n'),
		oldLineCount: view.lines.length
	});
	assert.ok(op);
	const edited = applyBlockOp(doc, op);
	assert.deepEqual(projectView(edited, 'english').lines, [...even.with(1, line), ...inhabited]);
	assert.ok(
		serializeBlocks(edited).endsWith([...even.with(1, line), lean[3]].join('\n')),
		'only the definition that was edited becomes English'
	);
});

test('Declarations that Lean cannot read yet are still shown as cards', () => {
	const lines = [
		'open Distill',
		'',
		'distill def <title>',
		'  Let <objects>.',
		'',
		'distill lemma <title>',
		'  <statement>',
		'proof',
		'  <proof>',
		'distill phrase "{a} divides {b}" (a b : Nat) := a ∣ b',
		'  not a part of anything'
	];
	const doc = createUnstructuredDocument(lines.join('\n'));
	const view = projectView(doc, 'english');
	const roles = buildPreviewMeta(doc, view).lineRoles!;
	const at = (text: string, from = 0) => roles.get(view.lines.indexOf(text, from));
	assert.deepEqual(at('distill def <title>'), {
		kind: 'callout_header',
		title: '<title>',
		role: 'definition',
		defBody: undefined
	});
	assert.deepEqual(at('  Let <objects>.'), { kind: 'callout_body', isDef: true, isCode: false });
	assert.equal(at('  <statement>')?.kind, 'callout_body');
	assert.equal(at('proof')?.kind, 'proof_divider');
	assert.equal(at('  <proof>')?.kind, 'step_english');
	assert.equal(at(lines[9])?.kind, 'preamble');
	assert.equal(at(lines[10])?.kind, 'preamble');
	assert.equal(at('open Distill')?.kind, 'preamble');
});

/** The document with a theorem that has these steps, which must not change the source. */
const checkedProof = (lines: string[], steps: any[]) => {
	const doc = proofDocument(lines, steps);
	assert.equal(serializeBlocks(doc), lines.join('\n'), 'the source stays as it is');
	assert.deepEqual(projectView(doc, 'lean').lines, lines, 'Code view shows all of it');
	return doc;
};
const proofOf = (doc: BlockDocument) => projectView(doc, 'english').lines.slice(3);

/** Type `line` over the line `old` of Document view. */
const typeOver = (doc: BlockDocument, old: string, line: string) => {
	const view = projectView(doc, 'english');
	const at = view.lines.indexOf(old);
	assert.ok(at >= 0, `${old} is shown`);
	const op = mapViewChangeToOp(doc, 'english', view, {
		fromLine: at,
		toLineExclusive: at + 1,
		replacementLines: [line],
		fullText: view.lines.with(at, line).join('\n'),
		oldLineCount: view.lines.length
	});
	return serializeBlocks(applyBlockOp(doc, op!)).split('\n').slice(-10);
};

test('Steps on one line of Lean are said in order, each inside its own part', () => {
	const doc = checkedProof(
		['theorem t : P ↔ Q := by', '  exact ⟨fun p => f p, fun q => g q⟩'],
		[
			leanStep('0', 'We show both directions.', [1, 1]),
			leanStep(
				'1',
				'First, we show P.',
				[1, 1],
				leanStep('1.0', 'Suppose that P.', [1, 1]),
				leanStep('1.1', 'Then Q.', [1, 1], detailOf(leanStep('1.1.0', 'Because f.', [1, 1])))
			),
			leanStep('2', 'Next, we show Q.', [1, 1], leanStep('2.0', 'Suppose that Q.', [1, 1]))
		]
	);
	const said = [
		'  We show both directions.',
		'  First, we show P.',
		'    Suppose that P.',
		'    Then Q.',
		'  Next, we show Q.',
		'    Suppose that Q.'
	];
	assert.deepEqual(proofOf(doc), said);
	const open = toggleStepExpanded(doc, getDeclBlocks(doc)[0].steps[0].id, 3);
	assert.deepEqual(proofOf(open), said.toSpliced(4, 0, '      Because f.'));
	// The line of Lean becomes these sentences, without the detail.
	for (const [i, line] of said.entries())
		assert.deepEqual(typeOver(open, line, `${line} Yes.`).slice(-6), said.with(i, `${line} Yes.`));
});

test('Details stand below their own sentence, and each sentence folds alone', () => {
	const doc = checkedProof(
		['theorem t : P := by', '  intro a b h; exact f h'],
		[
			leanStep('0', 'Let a.\nLet b.', [1, 1], detailOf(leanStep('0.0', 'By definition.', [1, 1]))),
			leanStep('1', 'Then P.', [1, 1], detailOf(leanStep('1.0', 'Because f.', [1, 1])))
		]
	);
	const { id } = getDeclBlocks(doc)[0].steps[0];
	assert.deepEqual(proofOf(doc), ['  Let a.', '  Let b.', '  Then P.']);
	const first = toggleStepExpanded(doc, id, 0);
	assert.deepEqual(proofOf(first), ['  Let a.', '    By definition.', '  Let b.', '  Then P.']);
	const both = toggleStepExpanded(first, id, 2);
	assert.deepEqual(proofOf(both), [
		'  Let a.',
		'    By definition.',
		'  Let b.',
		'  Then P.',
		'    Because f.'
	]);
	assert.deepEqual(proofOf(toggleStepExpanded(both, id, 0)).slice(1), [
		'  Let b.',
		'  Then P.',
		'    Because f.'
	]);
});

test('A step that only announces something shows its reasons until the reader folds it', () => {
	const lines = ['theorem t : P := by', '  exact f'];
	const reason = detailOf(leanStep('0.0', 'Because f.', [1, 1]));
	const goal = { ...leanStep('0', 'We show that P.', [1, 1], reason), kind: 'goal' as const };
	const doc = checkedProof(lines, [goal]);
	assert.deepEqual(proofOf(doc), ['  We show that P.', '    Because f.']);
	const folded = toggleStepExpanded(doc, getDeclBlocks(doc)[0].steps[0].id);
	assert.deepEqual(proofOf(folded), ['  We show that P.']);
	const again = proofDocument(lines, [goal], checked, folded);
	assert.deepEqual(proofOf(again), ['  We show that P.']);
	// A complete sentence keeps its reasons to itself.
	assert.deepEqual(proofOf(checkedProof(lines, [leanStep('0', 'Then P.', [1, 1], reason)])), [
		'  Then P.'
	]);
});

test('Lines that Lean says nothing about belong to the step that uses them', () => {
	const lines = [
		'theorem t (h : P ∧ Q) : Q ∧ P := by',
		'  obtain ⟨hp, hq⟩ := h',
		'',
		'  exact ⟨hq, hp⟩',
		'  -- That was all.',
		'  done'
	];
	const doc = checkedProof(lines, [leanStep('0', 'Therefore, Q and P.', [3, 3])]);
	assert.deepEqual(proofOf(doc), ['  Therefore, Q and P.', '  -- That was all.', '  ⋯ done']);
	const edited = typeOver(doc, '  Therefore, Q and P.', '  Hence, Q and P.');
	assert.deepEqual(edited.slice(-3), ['  Hence, Q and P.', ...lines.slice(4)]);
});

test('A hypothesis from the first line of an induction is said in its case', () => {
	const lines = [
		'theorem t (n : Nat) : P n := by',
		'  induction n with',
		'  | zero => simp',
		'  | succ k ih =>',
		'    exact f ih'
	];
	const doc = checkedProof(lines, [
		leanStep('0', 'We proceed by induction on n.', [1, 1]),
		leanStep('1', 'Base case:', [2, 2], leanStep('1.0', 'Then P 0.', [2, 2])),
		leanStep(
			'2',
			'Inductive step:',
			[3, 3],
			leanStep('2.0', 'Suppose that P k.', [1, 1]),
			leanStep('2.1', 'Then P (k + 1).', [4, 4])
		)
	]);
	assert.deepEqual(proofOf(doc), [
		'  We proceed by induction on n.',
		'  Base case:',
		'    Then P 0.',
		'  Inductive step:',
		'    Suppose that P k.',
		'    Then P (k + 1).'
	]);
});

test('A structure is shown in words, and as it is written while a line is edited', () => {
	const lines = ['structure Point where', '  x : Nat', '  y : Nat'];
	const said = ['It consists of', 'a natural number x and', 'a natural number y.'];
	const doc = reconcileInspection(
		createUnstructuredDocument(lines.join('\n')),
		{
			schemaVersion: 2,
			semanticTokens: [],
			lines: [],
			declarations: [
				{
					id: 'decl:Point',
					declName: 'Point',
					role: 'structure',
					span: lineSpan(0, 2),
					headerSpan: lineSpan(0, 2),
					headerOrigin: 'lean',
					isTermProof: true,
					englishHeader: ['distill structure Point', 'where', ...lines.slice(1)].join('\n'),
					members: said.map((text, i) => ({ line: i + 1, text: [{ kind: 'text', text }] })),
					verification: checked,
					steps: []
				}
			]
		} as any,
		[]
	);
	const view = projectView(doc, 'english');
	const roles = buildPreviewMeta(doc, view).lineRoles!;
	assert.deepEqual(
		view.lines.map((_, i) => (roles.get(i) as any).said?.[0].text),
		[undefined, ...said]
	);
	const op = mapViewChangeToOp(doc, 'english', view, {
		fromLine: 2,
		toLineExclusive: 3,
		replacementLines: ['  x : Int'],
		fullText: view.lines.with(2, '  x : Int').join('\n'),
		oldLineCount: view.lines.length
	});
	const edited = applyBlockOp(doc, op!);
	const now = projectView(edited, 'english');
	assert.deepEqual(now.lines, view.lines.with(2, '  x : Int'));
	assert.equal((buildPreviewMeta(edited, now).lineRoles!.get(2) as any).said, undefined);
});

/** A document with one theorem in Lean, and an edit of the line `at` of its English. */
function editOfHeader(
	header: string,
	said: string[],
	doubt: string | null,
	at: number,
	line: string
) {
	const doc = reconcileInspection(
		createUnstructuredDocument(`${header}\n  rfl`),
		{
			schemaVersion: 2,
			semanticTokens: [],
			lines: [],
			declarations: [
				{
					id: 'decl:aa',
					declName: 'aa',
					role: 'theorem',
					span: lineSpan(0, 1),
					headerSpan: lineSpan(0, 0),
					bodySpan: lineSpan(1, 1),
					headerOrigin: 'lean',
					englishHeader: doubt ? { text: said.join('\n'), doubt } : said.join('\n'),
					verification: checked,
					steps: []
				}
			]
		} as any,
		[]
	);
	const view = projectView(doc, 'english');
	const op = mapViewChangeToOp(doc, 'english', view, {
		fromLine: at,
		toLineExclusive: at + 1,
		replacementLines: [line],
		fullText: view.lines.with(at, line).join('\n'),
		oldLineCount: view.lines.length
	});
	return { doc, view, op };
}

test('English that could not be checked never takes the place of the Lean', () => {
	const said = ['distill theorem aa', '  Let n be a natural number.', '  Then n = n.'];
	const header = 'theorem aa (n : Nat) : n = n := by';
	for (const doubt of ['use', 'meaning']) {
		const { doc, view, op } = editOfHeader(header, said, doubt, 2, '  n = n.');
		assert.equal(op, null, doubt);
		const meta = buildPreviewMeta(doc, view);
		assert.deepEqual(meta.lockedLines, [[0, 2]]);
		const title = meta.lineRoles?.get(0);
		assert.equal(
			title?.kind === 'callout_header' && title.isUnread,
			doubt === 'meaning' || undefined
		);
	}
	const { doc, view, op } = editOfHeader(header, said, null, 2, '  n = n.');
	assert.equal(op?.op, 'replace_decl_header');
	assert.deepEqual(buildPreviewMeta(doc, view).lockedLines, []);
});

test('A space in a text is an edit, and one between words is not', () => {
	const said = ['distill theorem aa', '  "a b" = "a b".'];
	const header = 'theorem aa : "a b" = "a b" := by';
	const inText = editOfHeader(header, said, null, 1, '  "a  b" = "a b".').op;
	assert.ok(inText?.op === 'replace_decl_header' && inText.rawHeaderLines[1].includes('"a  b"'));
	const words = ['distill theorem aa', '  Then n = n.'];
	assert.equal(editOfHeader(header, words, null, 1, '  Then  n = n.').op, null);
});

test('A law typed under a class that is written in Lean belongs to the class', () => {
	const lean = ['class Two (G : Type u) extends Mul G where', '  law : ∀ a : G, a * a = a'];
	const said = [
		'distill def two',
		'  A two is a set G with a binary operation * such that for all a ∈ G:',
		'  - a * a = a.'
	];
	const block = (englishDoubt?: 'use') => ({
		id: 'two',
		kind: 'declaration' as const,
		declName: 'Two',
		role: 'structure',
		headerLanguage: 'lean' as const,
		rawHeaderLines: lean,
		englishHeaderLines: said,
		englishDoubt,
		leanHeaderLines: null,
		leanDetails: ['@[distill_signature Two {law}]'],
		isTermProof: false,
		steps: []
	});
	const prelude = (id: string, rawLines: string[]) => ({ id, kind: 'prelude' as const, rawLines });
	const type = (doc: any, at: number, before: number, lines: string[]) => {
		const view = projectView(doc, 'english');
		const next = view.lines.toSpliced(at, before, ...lines);
		const op = mapViewChangeToOp(doc, 'english', view, {
			fromLine: at,
			toLineExclusive: at + before,
			replacementLines: lines,
			fullText: next.join('\n'),
			oldLineCount: view.lines.length
		});
		return op ? applyBlockOp(doc, op) : null;
	};
	const top = ['import Distill', 'open Distill Distill.English', ''];
	const law = '  - a * a * a = a.';
	const whole = [...top, '@[distill_signature Two {law}]', ...said, law];
	for (const below of [[], ['', 'def one := 1']]) {
		const doc = {
			structuredFromLean: true,
			blocks: [prelude('top', top), block(), ...(below.length ? [prelude('below', below)] : [])]
		};
		// At once, or after a line that is still empty
		const after = type(doc, 6, 0, [law]);
		assert.deepEqual(serializeBlocks(after!).split('\n'), [...whole, ...below]);
		const withLine = type(doc, 6, 0, ['  ']);
		assert.deepEqual(serializeBlocks(withLine!).split('\n'), [...top, ...lean, '  ', ...below]);
		const typed = type(withLine, 6, 1, [law]);
		assert.deepEqual(serializeBlocks(typed!).split('\n'), [...whole, ...below]);
		// Something that is not indented is not a part of it.
		const other = type(doc, 6, 0, ['def two := 2']);
		assert.deepEqual(serializeBlocks(other!).split('\n'), [
			...top,
			...lean,
			'def two := 2',
			...below
		]);
	}
	const doubtful = { structuredFromLean: true, blocks: [prelude('top', top), block('use')] };
	assert.equal(type(doubtful, 6, 0, [law]), null);
});

test('A case and the first step on its line stay two steps when Lean answers again', () => {
	const src = 'theorem t : p ∧ q := by\n  constructor\n  · · exact hp\n  · exact hq';
	const span = (startLine: number, startChar: number, endChar: number) => [
		{ startLine, startChar, endLine: startLine, endChar }
	];
	const step = (id: string, leanSpans: object[], children: object[] = []) => ({
		id,
		origin: 'authored',
		kind: children.length ? 'case' : 'close',
		sourceMode: 'lean',
		englishSource: `Step ${id}.`,
		leanSource: 'exact h',
		leanSpans,
		children
	});
	const answer = {
		schemaVersion: 2,
		declarations: [
			{
				id: 't',
				declName: 't',
				role: 'theorem',
				span: { startLine: 0, startChar: 0, endLine: 3, endChar: 12 },
				bodySpan: { startLine: 1, startChar: 2, endLine: 3, endChar: 12 },
				statement: [],
				steps: [
					step('split', span(1, 2, 13)),
					step('one', span(2, 2, 14), [
						step('inner', span(2, 4, 14), [step('first', span(2, 6, 14))])
					]),
					step('two', span(3, 2, 12), [step('second', span(3, 4, 12))])
				]
			}
		]
	} as any;
	const idsIn = (doc: ReturnType<typeof createUnstructuredDocument>) => {
		const ids: string[] = [];
		walkAuthoredSteps(getDeclBlocks(doc)[0].steps, (st) => ids.push(st.id));
		return ids;
	};
	const first = reconcileInspection(createUnstructuredDocument(src), answer, []);
	const ids = idsIn(first);
	assert.equal(ids.length, 6);
	assert.equal(new Set(ids).size, 6);
	const again = reconcileInspection(first, answer, []);
	assert.deepEqual(idsIn(again), ids);
	assert.deepEqual(idsIn(reconcileInspection(again, answer, [])), ids);
});

test('A case that takes over a line above it does not take over the step inside of it', () => {
	const src = 'theorem t : P := by\n  simp at h\n    more\n  · exact hp';
	const answer = (endLine: number) =>
		({
			schemaVersion: 2,
			declarations: [
				{
					id: 't',
					declName: 't',
					role: 'theorem',
					span: { startLine: 0, startChar: 0, endLine: 3, endChar: 12 },
					bodySpan: { startLine: 1, startChar: 2, endLine: 3, endChar: 12 },
					statement: [],
					steps: [
						{
							id: 'simp',
							origin: 'authored',
							kind: 'step',
							sourceMode: 'lean',
							leanSpans: [{ startLine: 1, startChar: 2, endLine, endChar: 8 }],
							children: []
						},
						{
							id: 'case',
							origin: 'authored',
							kind: 'case',
							sourceMode: 'lean',
							leanSpans: [{ startLine: 3, startChar: 2, endLine: 3, endChar: 12 }],
							children: [
								{
									id: 'inner',
									origin: 'authored',
									kind: 'close',
									sourceMode: 'lean',
									leanSpans: [{ startLine: 3, startChar: 4, endLine: 3, endChar: 12 }],
									children: []
								}
							]
						}
					]
				}
			]
		}) as any;
	const idsIn = (doc: ReturnType<typeof createUnstructuredDocument>) => {
		const ids: string[] = [];
		walkAuthoredSteps(getDeclBlocks(doc)[0].steps, (st) => ids.push(st.id));
		return ids;
	};
	const first = reconcileInspection(createUnstructuredDocument(src), answer(2), []);
	const before = idsIn(first);
	const after = idsIn(reconcileInspection(first, answer(1), []));
	assert.equal(new Set(after).size, after.length);
	assert.deepEqual(after.slice(-2), before.slice(-2));
});

test('details that a reader asks for come one level at a time', () => {
	const src = 'theorem t : a := by\n  exact h\n';
	const goal = (id: string, children: object[]) => ({
		id,
		origin: 'generated',
		kind: 'goal',
		englishSource: `We show that ${id}.`,
		leanSource: '',
		leanSpans: [],
		children
	});
	const inspect = (kind: string) =>
		({
			declarations: [
				{
					declName: 't',
					title: 't',
					span: { startLine: 0, startChar: 0, endLine: 1, endChar: 9 },
					steps: [
						{
							id: 's',
							origin: 'authored',
							kind,
							sourceMode: 'lean',
							englishSource: 'So a.',
							leanSource: 'exact h',
							leanSpans: [{ startLine: 1, startChar: 2, endLine: 1, endChar: 9 }],
							children: [goal('p', [goal('q', [])])]
						}
					]
				}
			]
		}) as any;
	const first = (kind: string) =>
		getDeclBlocks(reconcileInspection(createUnstructuredDocument(src), inspect(kind), []))[0]
			.steps[0];
	const step = first('close');
	assert.equal(step.expanded, false);
	assert.equal(step.children[0].expanded, false);
	// A step that only announces what is shown is open from the start, with all that it leaves open.
	const announced = first('goal');
	assert.equal(announced.expanded, true);
	assert.equal(announced.children[0].expanded, true);
});

test('Steps of one level begin in one column in Code view, however their author has indented them', () => {
	const inEnglish = (step: ReturnType<typeof leanStep>, lean: string, at: number) => ({
		...step,
		leanSpans: [{ ...step.leanSpans[0], startChar: at }],
		sourceMode: 'english' as const,
		leanSource: lean
	});
	const lines = [
		'theorem t : P ∧ Q := by',
		'    We have that P.',
		'      We have that Q.',
		'  Therefore, P and Q.'
	];
	const doc = proofDocument(lines, [
		inEnglish(leanStep('0', 'We have that P.', [1, 1]), 'have hp : P := p', 4),
		inEnglish(leanStep('1', 'We have that Q.', [2, 2]), 'have hq : Q := q', 6),
		inEnglish(leanStep('2', 'Therefore, P and Q.', [3, 3]), 'exact ⟨hp, hq⟩', 2)
	]);
	assert.deepEqual(projectView(doc, 'lean').lines.slice(1), [
		'    have hp : P := p',
		'    have hq : Q := q',
		'    exact ⟨hp, hq⟩'
	]);
	assert.ok(serializeBlocks(doc).endsWith(lines.join('\n')));
	// What is typed there goes to where the author has the sentence.
	const view = projectView(doc, 'lean');
	const edited = view.lines.map((l) => (l.includes('hq : Q') ? `${l} -- sure` : l));
	const n = edited.findIndex((l) => l.includes('-- sure'));
	const op = mapViewChangeToOp(doc, 'lean', view, {
		fromLine: n,
		toLineExclusive: n + 1,
		replacementLines: [edited[n]],
		fullText: edited.join('\n')
	})!;
	const after = serializeBlocks(applyBlockOp(doc, op)).split('\n').slice(-3);
	assert.deepEqual(after, [lines[1], '      have hq : Q := q -- sure', lines[3]]);
});

test('The lines that Lean adds around the steps of a claim are in the column of these steps', () => {
	const lines = ['theorem t : P := by', '  We claim that P.', '        Then Q.', '  Therefore, P.'];
	const inEnglish = (step: ReturnType<typeof leanStep>, lean: string, at: number) => ({
		...step,
		leanSpans: [{ ...step.leanSpans[0], startChar: at }],
		sourceMode: 'english' as const,
		leanSource: lean
	});
	const claim = leanStep(
		'0',
		'We claim that P.',
		[1, 1],
		inEnglish(leanStep('0.0', 'Then Q.', [2, 2]), 'have hq : Q := q', 8)
	);
	const doc = proofDocument(lines, [
		{
			...inEnglish(claim, 'have hp : P := by', 2),
			leanFrame: { opener: ['have hp : P := by'], bullet: false, closer: ['  exact hq'] }
		},
		inEnglish(leanStep('1', 'Therefore, P.', [3, 3]), 'exact hp', 2)
	]);
	assert.deepEqual(projectView(doc, 'lean').lines.slice(1), [
		'  have hp : P := by',
		'    have hq : Q := q',
		'    exact hq',
		'  exact hp'
	]);
});
