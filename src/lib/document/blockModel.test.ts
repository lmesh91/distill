import test from 'node:test';
import assert from 'node:assert/strict';
import { parseTopLevelBlocks } from './serialize.ts';
import { commentAt, textOfComment, writeComment } from './comments.ts';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
	applyBlockOp,
	createBlockHistory,
	getDeclBlocks,
	mapViewChangeToOp,
	projectView,
	pushBlockHistory,
	redoBlockHistory,
	serializeBlocks,
	toggleStepExpanded,
	undoBlockHistory,
	type BlockDocument,
	type StepNode
} from './hybridDocument.ts';

function mulberry32(seed: number): () => number {
	let a = seed >>> 0;
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

test('Property test: prose serialize -> parse is exact identity across 250 varied inputs', () => {
	const rng = mulberry32(0xdecafbad);
	const tokens = [
		'-/',
		'/-',
		'/-!',
		'/-/',
		'-/-',
		'~',
		'~~',
		'/~-',
		'-~/',
		'$A \\cap B$',
		'$$x^2 + y^2 = z^2$$',
		'`code`',
		'```lean',
		'theorem foo (x : Nat) : x = x := by',
		'import Distill',
		'open Distill.English',
		'def bar := 1',
		'proof',
		'where',
		'end',
		'distill theorem demo',
		'-- comment',
		'',
		'   ',
		'  indented line',
		'\ttabbed line',
		'# Heading 1',
		'## Heading 2',
		'**bold** and *italic*',
		'trailing spaces   ',
		'plain text'
	];

	const fixedCases: string[][] = [
		['# Simple heading'],
		['Contains -/ and /- and /-! and ~ and ~~ and /~- and -~/'],
		['theorem at start', 'import Distill', 'def x := 1', '', '  indented $a + b$ with `ticks`'],
		['', 'leading blank and trailing blank', ''],
		['  leading space on single line'],
		['trailing space on single line  '],
		['-/-/-/-'],
		['/-/-/-!'],
		['~~~/-~~~-/~~~']
	];

	for (const lines of fixedCases) {
		const serialized = writeComment(lines);
		const parsed = textOfComment(serialized);
		assert.deepEqual(
			parsed,
			lines,
			`fixed case round-trip failed for ${JSON.stringify(lines)} -> ${JSON.stringify(serialized)}`
		);
	}

	for (let iter = 0; iter < 250; iter++) {
		const lineCount = 1 + Math.floor(rng() * 8);
		const lines: string[] = [];
		for (let li = 0; li < lineCount; li++) {
			const r = rng();
			if (r < 0.18) {
				lines.push('');
				continue;
			}
			const indent = r < 0.35 ? '  ' : r < 0.45 ? '\t' : '';
			const partsCount = 1 + Math.floor(rng() * 4);
			const parts: string[] = [];
			for (let pi = 0; pi < partsCount; pi++) {
				parts.push(tokens[Math.floor(rng() * tokens.length)]);
			}
			lines.push(indent + parts.join(' '));
		}
		const serialized = writeComment(lines);
		// Verify serialized Lean doc-comment is balanced and never leaks an unescaped closing `-/` inside
		assert.equal(
			commentAt([...serialized, 'theorem x'], 0)?.end,
			serialized.length,
			`must end where it ends: ${JSON.stringify(serialized)}`
		);
		const parsed = textOfComment(serialized);
		assert.deepEqual(
			parsed,
			lines.some((l) => l.trim()) ? lines : null,
			`iter ${iter} round-trip failed for ${JSON.stringify(lines)} -> ${JSON.stringify(serialized)}`
		);
	}
});

function makeMultiBlockDoc(): BlockDocument {
	return {
		structuredFromLean: true,
		blocks: [
			{
				id: 'pre_0',
				kind: 'prelude',
				rawLines: ['import Distill', 'open Distill Distill.English', '']
			},
			{
				id: 'prose_0',
				kind: 'prose',
				lines: ['# Section 1', 'We study $A \\cap B$.'],
				rawLeanLines: ['/-!', '# Section 1', 'We study $A \\cap B$.', '-/']
			},
			{ id: 'pre_1', kind: 'prelude', rawLines: [''] },
			{
				id: 'decl_0',
				kind: 'declaration',
				declName: 'thm_one',
				title: 'first theorem',
				role: 'theorem',
				headerLanguage: 'english',
				rawHeaderLines: [
					'distill theorem first theorem',
					'  Let P : Prop.',
					'  Suppose that P.',
					'  Then P.',
					'proof'
				],
				englishHeaderLines: [
					'distill theorem first theorem',
					'  Let P : Prop.',
					'  Suppose that P.',
					'  Then P.',
					'proof'
				],
				leanHeaderLines: ['theorem thm_one (P : Prop) (h : P) : P := by'],
				isTermProof: false,
				steps: [
					{
						id: 's_rem',
						origin: 'authored',
						kind: 'remark',
						language: 'english',
						status: 'verified',
						rawLines: ['  Remark: keep this hypothesis.'],
						indent: '  ',
						nestingDepth: 0,
						englishLines: ['  Remark: keep this hypothesis.'],
						leanLines: ['  -- Remark: keep this hypothesis.'],
						children: [],
						expanded: false
					},
					{
						id: 's_eng',
						origin: 'authored',
						kind: 'close',
						language: 'english',
						status: 'verified',
						rawLines: ['  Therefore, P.'],
						indent: '  ',
						nestingDepth: 0,
						englishLines: ['  Therefore, P.'],
						leanLines: ['  exact h'],
						children: [
							{
								id: 'det_0',
								origin: 'generated',
								kind: 'detail',
								language: 'english',
								status: 'verified',
								rawLines: [],
								indent: '    ',
								nestingDepth: 1,
								englishLines: ['By assumption h, we have P.'],
								leanLines: ['exact h'],
								children: [],
								expanded: false
							}
						],
						expanded: false
					}
				]
			},
			{ id: 'pre_2', kind: 'prelude', rawLines: [''] },
			{
				id: 'decl_1',
				kind: 'declaration',
				declName: 'thm_two',
				title: 'second theorem',
				role: 'theorem',
				headerLanguage: 'lean',
				rawHeaderLines: ['theorem thm_two (Q : Prop) (hq : Q) : Q := by'],
				englishHeaderLines: [
					'distill theorem second theorem',
					'  Let Q : Prop.',
					'  Suppose that Q.',
					'  Then Q.',
					'proof'
				],
				leanHeaderLines: ['theorem thm_two (Q : Prop) (hq : Q) : Q := by'],
				isTermProof: false,
				steps: [
					{
						id: 's_lean',
						origin: 'authored',
						kind: 'close',
						language: 'lean',
						status: 'verified',
						rawLines: ['  exact hq'],
						indent: '  ',
						nestingDepth: 0,
						englishLines: ['  Therefore, Q.'],
						leanLines: ['  exact hq'],
						children: [],
						expanded: false
					}
				]
			}
		]
	};
}

test('Block operations touch only target block, preserve untouched blocks byte-identically, and undo/redo restores exact state', () => {
	const initial = makeMultiBlockDoc();
	const initialSrc = serializeBlocks(initial);
	let hist = createBlockHistory(initial);

	// 1. Edit prose block via Document view
	const engProj0 = projectView(hist.present, 'english');
	const proseLineIdx = engProj0.lines.indexOf('# Section 1');
	const nextLines1 = [...engProj0.lines];
	nextLines1[proseLineIdx] = '# Section 1 (Updated)';
	const op1 = mapViewChangeToOp(hist.present, 'english', engProj0, {
		fromLine: proseLineIdx,
		toLineExclusive: proseLineIdx + 1,
		replacementLines: ['# Section 1 (Updated)'],
		fullText: nextLines1.join('\n')
	});
	assert.equal(op1?.op, 'replace_prose');
	hist = pushBlockHistory(hist, applyBlockOp(hist.present, op1!));
	const src1 = serializeBlocks(hist.present);
	assert.ok(src1.includes('# Section 1 (Updated)'));
	// Untouched decl_0 and decl_1 must be byte-identical
	assert.ok(
		src1.includes(
			'distill theorem first theorem\n  Let P : Prop.\n  Suppose that P.\n  Then P.\nproof\n  Remark: keep this hypothesis.\n  Therefore, P.'
		)
	);
	assert.ok(src1.includes('theorem thm_two (Q : Prop) (hq : Q) : Q := by\n  exact hq'));

	// 2. Edit remark in Document view
	const engProj1 = projectView(hist.present, 'english');
	const remIdx = engProj1.lines.findIndex((l) => l.includes('Remark:'));
	const nextLines2 = [...engProj1.lines];
	nextLines2[remIdx] = '  Remark: updated note.';
	const op2 = mapViewChangeToOp(hist.present, 'english', engProj1, {
		fromLine: remIdx,
		toLineExclusive: remIdx + 1,
		replacementLines: ['  Remark: updated note.'],
		fullText: nextLines2.join('\n')
	});
	assert.equal(op2?.op, 'replace_remark');
	hist = pushBlockHistory(hist, applyBlockOp(hist.present, op2!));
	assert.ok(serializeBlocks(hist.present).includes('  Remark: updated note.'));
	assert.ok(
		serializeBlocks(hist.present).includes(
			'theorem thm_two (Q : Prop) (hq : Q) : Q := by\n  exact hq'
		)
	);

	// 3. Edit Lean step in Code view
	const leanProj2 = projectView(hist.present, 'lean');
	const leanStepIdx = leanProj2.lines.indexOf('  exact hq');
	const nextLean3 = [...leanProj2.lines];
	nextLean3[leanStepIdx] = '  assumption';
	const op3 = mapViewChangeToOp(hist.present, 'lean', leanProj2, {
		fromLine: leanStepIdx,
		toLineExclusive: leanStepIdx + 1,
		replacementLines: ['  assumption'],
		fullText: nextLean3.join('\n')
	});
	assert.equal(op3?.op, 'replace_steps');
	hist = pushBlockHistory(hist, applyBlockOp(hist.present, op3!));
	const src3 = serializeBlocks(hist.present);
	assert.ok(src3.includes('  assumption'));
	assert.ok(src3.includes('  Remark: updated note.'));

	// 4. Promote generated detail to authored step (verify no `-- [detail]` prefix in projected view)
	const expandedDoc = toggleStepExpanded(hist.present, 's_eng');
	const engExp = projectView(expandedDoc, 'english');
	assert.ok(
		!engExp.text.includes('-- [detail]'),
		'detail line must not contain -- [detail] prefix'
	);
	const detIdx = engExp.lines.findIndex((l) => l.includes('By assumption h, we have P.'));
	assert.ok(detIdx >= 0, 'expanded detail line should appear in Document view');
	const nextExp = [...engExp.lines];
	nextExp[detIdx] = '    By hypothesis h, we directly conclude P.';
	const op4 = mapViewChangeToOp(expandedDoc, 'english', engExp, {
		fromLine: detIdx,
		toLineExclusive: detIdx + 1,
		replacementLines: ['    By hypothesis h, we directly conclude P.'],
		fullText: nextExp.join('\n')
	});
	assert.equal(op4?.op, 'promote_detail');
	const promotedDoc = applyBlockOp(expandedDoc, op4!);
	assert.equal(getDeclBlocks(promotedDoc)[0].steps[1].origin, 'authored');
	assert.ok(serializeBlocks(promotedDoc).includes('  By hypothesis h, we directly conclude P.'));

	// 5. Cross-view undo & redo restore byte-identical documents
	const u1 = undoBlockHistory(hist)!;
	assert.ok(serializeBlocks(u1.present).includes('  exact hq'));
	const u2 = undoBlockHistory(u1)!;
	assert.ok(serializeBlocks(u2.present).includes('  Remark: keep this hypothesis.'));
	const u3 = undoBlockHistory(u2)!;
	assert.equal(
		serializeBlocks(u3.present),
		initialSrc,
		'3 undos must restore initial source byte-for-byte'
	);
	const r1 = redoBlockHistory(u3)!;
	assert.equal(serializeBlocks(r1.present), src1);
	const r2 = redoBlockHistory(r1)!;
	const r3 = redoBlockHistory(r2)!;
	assert.equal(
		serializeBlocks(r3.present),
		src3,
		'3 redos must restore final source byte-for-byte'
	);
});

test('Architecture guard: no regex classification of Lean source outside serialize.ts, comments.ts and codeEnd.ts', () => {
	const here = path.dirname(fileURLToPath(import.meta.url));
	const docDir = here;
	const livePreviewPath = path.resolve(here, '../editor/livePreview.ts');

	// 1. No regex literals at all in src/lib/document/*.ts except serialize.ts, comments.ts (the only one that knows how a comment is written), codeEnd.ts (the only one that knows whether code has ended) and *.test.ts
	const regexLiteralRe = /(^|[^\w$)\]'"`])\/(?![/*])(?:\\.|[^/\\\n])+\/[gimsuy]*/;
	for (const entry of fs.readdirSync(docDir)) {
		if (!entry.endsWith('.ts') || entry.endsWith('.test.ts')) continue;
		if (['serialize.ts', 'comments.ts', 'codeEnd.ts'].includes(entry)) continue;
		const full = path.join(docDir, entry);
		const lines = fs.readFileSync(full, 'utf8').split('\n');
		for (let i = 0; i < lines.length; i++) {
			const line = lines[i];
			const trimmed = line.trim();
			if (trimmed.startsWith('//') || trimmed.startsWith('*') || trimmed.startsWith('/*')) continue;
			// The path of an import has slashes, too.
			if (trimmed.startsWith('import ') || trimmed.startsWith('} from ')) continue;
			assert.ok(
				!regexLiteralRe.test(line),
				`Forbidden regex literal in ${entry}:${i + 1}: ${trimmed}`
			);
			assert.ok(
				!/\bnew\s+RegExp\b/.test(line),
				`Forbidden RegExp constructor in ${entry}:${i + 1}: ${trimmed}`
			);
		}
	}

	// 2. Check forbidden legacy constructs across document/ and livePreview.ts
	const forbiddenTokens = [
		'LEAN_CMD_RE',
		'DECL_HDR_RE',
		'isTopLevelProseLine',
		'applyViewEdit',
		'-- [detail]',
		'-- [explanation unavailable]'
	];
	const allChecked = [
		...fs
			.readdirSync(docDir)
			.filter((e) => e.endsWith('.ts') && !e.endsWith('.test.ts'))
			.map((e) => path.join(docDir, e)),
		livePreviewPath
	];
	for (const file of allChecked) {
		const content = fs.readFileSync(file, 'utf8');
		for (const tok of forbiddenTokens) {
			assert.ok(
				!content.includes(tok),
				`Forbidden legacy construct "${tok}" found in ${path.basename(file)}`
			);
		}
	}

	// 3. Ensure livePreview.ts contains no Lean-keyword classification regexes (only Markdown/identifier regexes allowed)
	const lpLines = fs.readFileSync(livePreviewPath, 'utf8').split('\n');
	const leanClassifyRe =
		/(?:distill|theorem|lemma|inductive|structure|notation|Remark|Note|import|open|proof)/;
	for (let i = 0; i < lpLines.length; i++) {
		const trimmed = lpLines[i].trim();
		if (trimmed.startsWith('//') || trimmed.startsWith('*') || trimmed.startsWith('/*')) continue;
		const m = regexLiteralRe.exec(lpLines[i]);
		if (m) {
			assert.ok(
				!leanClassifyRe.test(m[0]),
				`Forbidden Lean-classification regex in livePreview.ts:${i + 1}: ${m[0]}`
			);
		}
	}
});

test('replace_block_range preserves untouched step language and source byte-for-byte', () => {
	const doc: BlockDocument = {
		structuredFromLean: true,
		blocks: [
			{
				id: 'decl_mix',
				kind: 'declaration',
				declName: 'mix_ex',
				role: 'theorem',
				isTermProof: false,
				headerLanguage: 'lean',
				rawHeaderLines: [
					'theorem mix_ex {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by'
				],
				englishHeaderLines: [
					'distill theorem mix ex',
					'  Let A, B, and C be sets.',
					'  Suppose that C ⊆ A and C ⊆ B.',
					'  Then C ⊆ A ∩ B.',
					'proof'
				],
				leanHeaderLines: [
					'theorem mix_ex {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by'
				],
				steps: [
					{
						id: 's0',
						origin: 'authored',
						kind: 'intro',
						language: 'lean',
						status: 'verified',
						rawLines: ['  intro x hx'],
						indent: '  ',
						nestingDepth: 0,
						englishLines: ['  Let x ∈ C.'],
						leanLines: ['  intro x hx'],
						children: [],
						expanded: false,
						hasExpansion: false
					},
					{
						id: 's1',
						origin: 'authored',
						kind: 'have',
						language: 'lean',
						status: 'verified',
						rawLines: ['  have hA : x ∈ A := hCA x hx'],
						indent: '  ',
						nestingDepth: 0,
						englishLines: [
							'  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.'
						],
						leanLines: ['  have hA : x ∈ A := hCA x hx'],
						children: [],
						expanded: false,
						hasExpansion: false
					},
					{
						id: 's2',
						origin: 'authored',
						kind: 'have',
						language: 'english',
						status: 'verified',
						rawLines: [
							'  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.'
						],
						indent: '  ',
						nestingDepth: 0,
						englishLines: [
							'  Because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.'
						],
						leanLines: ['  have hB : x ∈ B := hCB x hx'],
						children: [],
						expanded: false,
						hasExpansion: false
					},
					{
						id: 's3',
						origin: 'authored',
						kind: 'close',
						language: 'lean',
						status: 'verified',
						rawLines: ['  exact ⟨hA, hB⟩'],
						indent: '  ',
						nestingDepth: 0,
						englishLines: ['  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.'],
						leanLines: ['  exact ⟨hA, hB⟩'],
						children: [],
						expanded: false,
						hasExpansion: false
					}
				]
			}
		]
	};
	const proj = projectView(doc, 'english');
	const targetLine = proj.lines.findIndex((l) => l.includes('Because C ⊆ B'));
	assert.ok(targetLine > 0);
	const newLines = [...proj.lines];
	newLines.splice(targetLine, 0, '  Remark: checking step preservation.');
	const op = mapViewChangeToOp(doc, 'english', proj, {
		fromLine: targetLine,
		toLineExclusive: targetLine + 1,
		replacementLines: ['  Remark: checking step preservation.', proj.lines[targetLine]],
		fullText: newLines.join('\n')
	});
	assert.ok(op, 'expected block op');
	const next = applyBlockOp(doc, op);
	const out = serializeBlocks(next);
	assert.ok(out.includes('  intro x hx'), 'untouched Lean step 0 must stay byte-identical');
	assert.ok(
		out.includes('  have hA : x ∈ A := hCA x hx'),
		'untouched Lean step 1 must stay byte-identical'
	);
	assert.ok(
		out.includes('  exact ⟨hA, hB⟩'),
		'untouched trailing Lean step must stay byte-identical'
	);
});

test('typing over the closing sorry of an unfinished proof adds a step and changes nothing else', () => {
	const decl = {
		id: 'd',
		kind: 'declaration' as const,
		declName: 't',
		headerLanguage: 'english' as const,
		rawHeaderLines: ['distill theorem t', '  Let P be a proposition.', '  Then P ∨ ¬P.', 'proof'],
		englishHeaderLines: null,
		leanHeaderLines: ['theorem t (P : Prop) : P ∨ ¬P := by'],
		isTermProof: false,
		endsUnfinished: true,
		steps: []
	};
	const doc = { blocks: [decl], structuredFromLean: true };
	const lean = projectView(doc, 'lean');
	assert.deepEqual(lean.lines, ['theorem t (P : Prop) : P ∨ ¬P := by', '  sorry']);
	assert.equal(serializeBlocks(doc).includes('sorry'), false);

	const retype = (line: string) =>
		mapViewChangeToOp(doc, 'lean', lean, {
			fromLine: 1,
			toLineExclusive: 2,
			replacementLines: [line],
			fullText: `${lean.lines[0]}\n${line}`,
			oldLineCount: 2
		});
	assert.equal(retype(' '), null);
	const next = applyBlockOp(doc, retype('  exact em P')!);
	assert.deepEqual(projectView(next, 'lean').lines, [lean.lines[0], '  exact em P']);
	assert.ok(serializeBlocks(next).endsWith('proof\n  exact em P'));
});

test('an unfinished section with Lean steps is shown and edited one step at a time', () => {
	const step = (fields: Partial<StepNode>): StepNode => ({
		id: 's',
		origin: 'authored',
		kind: 'step',
		language: 'lean',
		status: 'verified',
		rawLines: [],
		indent: '    ',
		nestingDepth: 1,
		englishLines: null,
		leanLines: null,
		children: [],
		expanded: false,
		...fields
	});
	const doc: BlockDocument = {
		structuredFromLean: true,
		blocks: [
			{
				id: 'd',
				kind: 'declaration',
				declName: 't',
				headerLanguage: 'lean',
				rawHeaderLines: ['theorem t : A ⊆ B := by'],
				englishHeaderLines: null,
				leanHeaderLines: null,
				isTermProof: false,
				steps: [
					step({
						id: 'show',
						language: 'english',
						rawLines: ['  We show that A ⊆ B.'],
						indent: '  ',
						leanSection: {
							opener: ['  have h : A ⊆ B := by'],
							bullet: false,
							closer: ['    sorry']
						},
						children: [
							step({ id: 'a', rawLines: ['    intro x hx'] }),
							step({
								id: 'b',
								language: 'english',
								rawLines: ['    We have that x ∈ A.'],
								leanLines: ['    have hA : x ∈ A := hx']
							})
						]
					}),
					step({ id: 'end', rawLines: ['  exact h'], indent: '  ', nestingDepth: 0 })
				]
			}
		]
	};
	const source = (d: BlockDocument) => serializeBlocks(d).replace(/^import[^]*?\n\n/, '');
	const shown = [
		'theorem t : A ⊆ B := by',
		'  have h : A ⊆ B := by',
		'    intro x hx',
		'    have hA : x ∈ A := hx',
		'    sorry',
		'  exact h'
	];
	const edit = (from: BlockDocument, line: number, lines: string[]): BlockDocument | null => {
		const view = projectView(from, 'lean');
		const fullText = view.lines.toSpliced(line, 1, ...lines).join('\n');
		const op = mapViewChangeToOp(from, 'lean', view, {
			fromLine: line,
			toLineExclusive: line + 1,
			replacementLines: lines,
			fullText,
			oldLineCount: view.lines.length
		});
		if (!op) return null;
		const next = applyBlockOp(from, op);
		assert.equal(projectView(next, 'lean').text, fullText, 'the view must show what was typed');
		return next;
	};
	assert.deepEqual(projectView(doc, 'lean').lines, shown);
	const stored = [
		'theorem t : A ⊆ B := by',
		'  We show that A ⊆ B.',
		'    intro x hx',
		'    We have that x ∈ A.',
		'  exact h'
	];
	assert.equal(source(doc), stored.join('\n'));

	// Over the `sorry`: a step is added inside the section, and typing goes on there.
	assert.equal(edit(doc, 4, ['    ']), null);
	const typed = edit(edit(doc, 4, ['    e'])!, 4, ['    exact h2 hA'])!;
	assert.equal(source(typed), stored.toSpliced(4, 0, '    exact h2 hA').join('\n'));
	assert.deepEqual(projectView(doc, 'lean').lines, shown, 'the original document must not change');

	// A step before it: only that step changes, over several edits, and nothing leaves the theorem.
	const renamed = edit(edit(doc, 2, ['    intro y hx'])!, 2, ['    intro y hy'])!;
	assert.equal(source(renamed), stored.toSpliced(2, 1, '    intro y hy').join('\n'));
	const split = edit(doc, 3, ['    have hA : x ∈ A := hx', '    skip'])!;
	assert.equal(source(split), stored.toSpliced(4, 0, '    skip').join('\n'));
});

test('text that ends on the line of its last words is still text', () => {
	const lines = ['/-! # Sets', '', 'Some facts. -/', 'theorem t : True := trivial'];
	const [prose] = parseTopLevelBlocks(lines);
	assert.deepEqual(prose.kind === 'prose' && prose.lines, ['# Sets', '', 'Some facts.']);
	assert.deepEqual(prose.kind === 'prose' && prose.rawLeanLines, lines.slice(0, 3));
});
