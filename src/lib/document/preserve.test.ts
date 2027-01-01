/**
 * What an edit does not touch stays as the author wrote it, byte for byte.
 *
 * Random documents, with proofs in both languages, comments, commands that Distill does not know and
 * unfinished proofs, get random edits in both views. Each edit may only change the lines of the source
 * that the edited lines of the view stand for.
 */
import test from 'node:test';
import assert from 'node:assert/strict';
import type { InteractiveDecl, InteractiveStep, DocumentInspection } from '../lean/client.ts';
import {
	applyBlockOp,
	createUnstructuredDocument,
	mapViewChangeToOp,
	projectView,
	reconcileInspection,
	serializeBlocks,
	type BlockDocument,
	type ProjectedView,
	type StepLanguage,
	type ViewChange
} from './hybridDocument.ts';
import { checked, lineSpan } from './proofFixture.ts';
import { computeBlockLineSpans } from './serialize.ts';

/** Small, seeded, and the same on every machine. */
function randomFrom(seed: number) {
	let s = seed >>> 0;
	const next = () => {
		s = (s + 0x6d2b79f5) >>> 0;
		let t = Math.imul(s ^ (s >>> 15), 1 | s);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (n: number) => Math.floor(next() * n),
		pick: <T>(xs: readonly T[]): T => xs[Math.floor(next() * xs.length)],
		chance: (p: number) => next() < p
	};
}
type Random = ReturnType<typeof randomFrom>;

const englishSentences = [
	['Let x ∈ C.', 'intro x hx'],
	['Then x ∈ A by the definition of subset.', 'have hA : x ∈ A := hCA hx'],
	['Clearly, x ∈ B.', 'have hB : x ∈ B := by simpa using hx'],
	['Since x ∈ A and x ∈ B, x ∈ A ∩ B.', 'exact ⟨hA, hB⟩']
] as const;

/** A source, and what Lean would answer about it. */
function randomSource(r: Random): { source: string; inspection: DocumentInspection } {
	const lines: string[] = ['import Distill', 'open Distill Distill.English', ''];
	const declarations: InteractiveDecl[] = [];
	const others: (() => string[])[] = [
		() => ['/-! First draft -/'],
		() => ['/-!', '# Notes', 'Some *words* about   this.', '-/'],
		() => ['/-! Two lines', '   that start at once -/'],
		() => ['-- a remark  with   spaces ', ''],
		() => ['/- not', '   documentation -/'],
		() => ['#check Nat.succ', 'macro_unknown foo => bar'],
		() => ['notation "ℤ" => Int', ''],
		() => ['', '']
	];
	const count = 2 + r.int(4);
	for (let k = 0; k < count; k++) {
		if (r.chance(0.7)) lines.push(...r.pick(others)());
		const name = `t${k}`;
		const headerOrigin = r.pick(['english', 'lean'] as const);
		const start = lines.length;
		const englishHeader = [
			`distill theorem t ${k}`,
			'  Let A, B, and C be sets.',
			'  Then C ⊆ A ∩ B.'
		];
		const leanHeader = [`theorem ${name} {A B C : Set α} : C ⊆ A ∩ B := by`];
		lines.push(...(headerOrigin === 'english' ? [...englishHeader, 'proof'] : leanHeader));
		const headerEnd = lines.length - 1;
		const steps: InteractiveStep[] = [];
		const addSteps = (indent: string, depth: number, path: string): InteractiveStep[] => {
			const made: InteractiveStep[] = [];
			const howMany = 1 + r.int(3);
			for (let i = 0; i < howMany; i++) {
				const [english, lean] = r.pick(englishSentences);
				const isEnglish = r.chance(0.5);
				const first = lines.length;
				lines.push(indent + (isEnglish ? english : lean));
				const nested = isEnglish && depth < 1 && r.chance(0.2);
				const children = nested ? addSteps(indent + '  ', depth + 1, `${path}.${i}`) : [];
				made.push({
					id: `step:${name}:${path}.${i}`,
					kind: 'step',
					text: [{ kind: 'text', text: english }],
					leanSpans: [lineSpan(first, lines.length - 1)],
					sourceMode: isEnglish ? 'english' : 'lean',
					origin: 'authored',
					englishSource: english,
					leanSource: nested ? `have h : P := by\n  ${lean}` : lean,
					originRelation: 'direct',
					nodeIds: [],
					hasExpansion: false,
					...(nested &&
						r.chance(0.7) && {
							leanFrame: { opener: [`have h : P := by`], bullet: r.chance(0.5), closer: [] }
						}),
					children
				});
			}
			return made;
		};
		steps.push(...addSteps('  ', 0, '0'));
		declarations.push({
			id: `decl:${name}`,
			declName: name,
			role: 'theorem',
			span: lineSpan(start, lines.length - 1),
			headerSpan: lineSpan(start, headerEnd),
			bodySpan: lineSpan(headerEnd + 1, lines.length - 1),
			headerOrigin,
			englishHeader: englishHeader.join('\n'),
			leanHeader: leanHeader.join('\n'),
			endsUnfinished: r.chance(0.3),
			verification: checked,
			steps
		});
		if (r.chance(0.6)) lines.push('');
	}
	if (r.chance(0.5)) lines.push(...r.pick(others)());
	return {
		source: lines.join('\n'),
		inspection: { schemaVersion: 2, declarations, semanticTokens: [], lines: [] }
	};
}

/** The part of the source that a line of the view stands for, as `[start, end)`. */
function sourceOf(doc: BlockDocument, proj: ProjectedView, line: number): [number, number] {
	const o = proj.owners[line];
	const sameUnit = (i: number) => {
		const p = proj.owners[i];
		return (
			p !== undefined &&
			p.blockId === o.blockId &&
			p.kind === o.kind &&
			JSON.stringify(p.stepPath) === JSON.stringify(o.stepPath)
		);
	};
	const hybrid = serializeBlocks(doc).split('\n');
	if (o.coversSubtree) {
		// Lean says a section as a whole, with the steps in it.
		const span = computeBlockLineSpans(doc)[o.blockIdx].stepSpanById!.get(o.stepId!)!;
		return [span.start, span.end];
	}
	if (o.kind === 'header') {
		const span = computeBlockLineSpans(doc)[o.blockIdx];
		return [span.headerStart!, span.headerEnd!];
	}
	let [first, last] = [line, line];
	const isSame = (i: number) => proj.lines[i] === hybrid[proj.owners[i].hybridLine];
	// A line that is shown as it is written stands for itself.
	if (isSame(line)) return [o.hybridLine, o.hybridLine + 1];
	while (sameUnit(first - 1)) first--;
	while (sameUnit(last + 1)) last++;
	const next = proj.owners.find((p, i) => i > last && p.hybridLine > proj.owners[last].hybridLine);
	return [proj.owners[first].hybridLine, next?.hybridLine ?? hybrid.length];
}

const newTexts = ['  Then x ∈ A.', '  trivial', '-- a new remark', 'New words.', ''];

function randomEdit(r: Random, proj: ProjectedView): { change: ViewChange; what: string } {
	// What the document adds for a missing `import Distill` or `open` has a test of its own.
	const authored = proj.lines.flatMap((l, i) => (l.includes('Distill') ? [] : [i]));
	const from = r.pick(authored);
	const line = proj.lines[from];
	const kind = r.pick(['type', 'type', 'type', 'insert', 'delete', 'unclose'] as const);
	let to = from + 1;
	let replacement: string[];
	if (kind === 'type') {
		const at = r.int(line.length + 1);
		replacement = [line.slice(0, at) + r.pick(['z', ' ', 'revised ', '.']) + line.slice(at)];
	} else if (kind === 'insert') {
		to = from;
		replacement = [r.pick(newTexts)];
	} else if (kind === 'delete') {
		to = Math.min(proj.lines.length, from + 1 + r.int(2));
		replacement = [];
	} else replacement = [line.replace('-/', '-').replace('/-', '/')];
	const all = [...proj.lines.slice(0, from), ...replacement, ...proj.lines.slice(to)];
	return {
		change: {
			fromLine: from,
			toLineExclusive: to,
			replacementLines: replacement,
			fullText: all.join('\n'),
			oldLineCount: proj.lines.length
		},
		what: `${kind} at ${from}: ${JSON.stringify(line)} → ${JSON.stringify(replacement)}`
	};
}

function checkEdit(doc: BlockDocument, view: StepLanguage, r: Random, seed: string): BlockDocument {
	const before = serializeBlocks(doc).split('\n');
	const proj = projectView(doc, view);
	const { change, what } = randomEdit(r, proj);
	const op = mapViewChangeToOp(doc, view, proj, change);
	if (!op) return doc;
	const next = applyBlockOp(doc, op);
	const after = serializeBlocks(next).split('\n');
	// The source of the lines that were touched. For new lines, it is what is between their neighbours.
	const { fromLine, toLineExclusive } = change;
	/** Without any of its text, a comment is gone, with its signs. */
	const isGone = (o: ProjectedView['owners'][number]) =>
		o.kind === 'prose' &&
		proj.owners.every(
			(p, i) => p.blockId !== o.blockId || (i >= fromLine && i < toLineExclusive)
		) &&
		change.replacementLines.every((l) => l.trim() === '');
	const touched = Array.from({ length: toLineExclusive - fromLine }, (_, i) => {
		const owner = proj.owners[fromLine + i];
		if (!isGone(owner)) return sourceOf(doc, proj, fromLine + i);
		const ofBlock = proj.owners.flatMap((p, k) => (p.blockId === owner.blockId ? [k] : []));
		const [first, last] = [ofBlock[0], ofBlock[ofBlock.length - 1]];
		return [
			first > 0 ? sourceOf(doc, proj, first - 1)[1] : 0,
			last + 1 < proj.owners.length ? sourceOf(doc, proj, last + 1)[0] : before.length
		] as [number, number];
	});
	const above = fromLine > 0 ? sourceOf(doc, proj, fromLine - 1) : [0, 0];
	const here = sourceOf(doc, proj, fromLine);
	const start =
		touched.length > 0 ? Math.min(...touched.map((t) => t[0])) : Math.min(above[0], here[0]);
	const end =
		touched.length > 0 ? Math.max(...touched.map((t) => t[1])) : Math.max(above[1], here[1]);
	const context = `${seed} ${view} ${what}\n--- before\n${before.join('\n')}\n--- after\n${after.join('\n')}`;
	assert.deepEqual(after.slice(0, start), before.slice(0, start), `above the edit: ${context}`);
	const rest = before.slice(end);
	assert.deepEqual(
		rest.length ? after.slice(-rest.length) : [],
		rest,
		`below the edit: ${context}`
	);
	// Where the view shows the source as it is written, the edit does to the source what it did to the view.
	const isWritten = (i: number) =>
		i < 0 ||
		i >= proj.lines.length ||
		(proj.lines[i] === before[proj.owners[i].hybridLine] &&
			(view === 'lean' || proj.owners[i].kind !== 'prose'));
	const around = Array.from({ length: toLineExclusive - fromLine + 2 }, (_, i) => fromLine - 1 + i);
	// New words that start a line are given the form that they need: prose in Document view becomes a comment,
	// and a line under a proof is moved in.
	const startsLine = (l?: string) => l !== undefined && l.trim() !== '' && !l.startsWith(' ');
	const isNew = change.replacementLines.some(
		(l, i) => startsLine(l) && !startsLine(proj.lines.slice(fromLine, toLineExclusive)[i])
	);
	if (around.every(isWritten) && !isNew) {
		const at = proj.owners[fromLine].hybridLine;
		const count = toLineExclusive - fromLine;
		const expected = [
			...before.slice(0, at),
			...change.replacementLines,
			...before.slice(at + count)
		];
		assert.deepEqual(after, expected, `the edit itself: ${context}`);
	}
	return next;
}

test('a sentence in a file that opens other parts of Distill gets the line that lets Lean read it', () => {
	for (const opened of ['open Distill.Set', 'open Distill Distill.Set', 'open Nat Distill.Graph']) {
		const source = ['import Distill', opened, '', 'distill theorem t', '  Then 1 = 1.'].join('\n');
		const added = source.replace(opened, `open Distill Distill.English\n${opened}`);
		assert.equal(serializeBlocks(createUnstructuredDocument(source)), added);
	}
});

test('while the lines at the top are edited, nothing is added next to them', () => {
	const { source, inspection } = randomSource(randomFrom(12));
	const lines = source.split('\n');
	const doc = reconcileInspection(createUnstructuredDocument(source), inspection, []);
	for (const [at, text] of [
		[0, 'import Distil'],
		[0, 'i mport Distill'],
		[1, 'open Distill Distill.Englis'],
		[1, 'open Distill Distill.Eglish'],
		[1, 'open Distill Distill.'],
		[1, 'open Distill Dis'],
		[1, 'ope Distill Distill.English']
	] as const) {
		for (const view of ['lean', 'english'] as const) {
			const edited = lines.with(at, text);
			const shown = projectView(doc, view).lines.with(at, text);
			const op = mapViewChangeToOp(doc, view, projectView(doc, view), {
				fromLine: at,
				toLineExclusive: at + 1,
				replacementLines: [text],
				fullText: shown.join('\n'),
				oldLineCount: shown.length
			});
			assert.equal(serializeBlocks(applyBlockOp(doc, op!)), edited.join('\n'), `${view}: ${text}`);
		}
	}
});

test('every line of a view knows where it is in the source, also below lines that the document adds', () => {
	for (let seed = 0; seed < 200; seed++) {
		const r = randomFrom(seed * 6700417 + 7);
		const { source, inspection } = randomSource(r);
		const noOpen = source.replace('open Distill Distill.English\n', '');
		for (const doc of [
			createUnstructuredDocument(noOpen),
			reconcileInspection(createUnstructuredDocument(source), inspection, [])
		]) {
			const hybrid = serializeBlocks(doc).split('\n');
			const proj = projectView(doc, 'lean');
			proj.owners.forEach((o, i) => {
				if (o.kind === 'prelude' || o.kind === 'prose')
					assert.equal(hybrid[o.hybridLine], proj.lines[i], `seed ${seed}, line ${i}`);
			});
		}
	}
});

for (const view of ['lean', 'english'] as const) {
	test(`an edit in the ${view} view keeps what it does not touch`, () => {
		for (let seed = 0; seed < 600; seed++) {
			const r = randomFrom(seed * 7919 + 1);
			const { source, inspection } = randomSource(r);
			const doc = reconcileInspection(createUnstructuredDocument(source), inspection, []);
			assert.equal(serializeBlocks(doc), source, `seed ${seed}: reading a document changes it`);
			checkEdit(doc, view, r, `seed ${seed}`);
		}
	});

	test(`an edit in the ${view} view before Lean has answered keeps what it does not touch`, () => {
		for (let seed = 0; seed < 600; seed++) {
			const r = randomFrom(seed * 104729 + 3);
			const { source } = randomSource(r);
			const doc = createUnstructuredDocument(source);
			assert.equal(serializeBlocks(doc), source, `seed ${seed}`);
			checkEdit(doc, view, r, `seed ${seed}`);
		}
	});
}

test('several edits in turns between the views keep what none of them touches', () => {
	for (let seed = 0; seed < 300; seed++) {
		const r = randomFrom(seed * 15485863 + 5);
		const { source, inspection } = randomSource(r);
		let doc = reconcileInspection(createUnstructuredDocument(source), inspection, []);
		for (let k = 0; k < 6; k++)
			doc = checkEdit(doc, r.pick(['lean', 'english']), r, `seed ${seed}.${k}`);
	}
});

test('what a document in English starts with comes before its commands and after all imports', () => {
	const source = (head: string) =>
		serializeBlocks({
			structuredFromLean: false,
			blocks: [
				{
					id: 'p',
					kind: 'prelude',
					rawLines: `${head}distill theorem q\n  1 = 1.`.split('\n')
				}
			]
		}).split('distill theorem')[0];
	const open = 'open Distill Distill.English\n';
	assert.equal(source(''), `import Distill\n${open}\n`);
	assert.equal(source('import Lean\n\n'), `import Distill\nimport Lean\n${open}\n`);
	assert.equal(source('import Distill\nimport Lean\n\n'), `import Distill\nimport Lean\n${open}\n`);
});

test('what a comment or a string says adds no lines to a document', () => {
	for (const source of [
		'import Distill\n\n/-- Write\n  distill theorem foo\n-/\ndef x := 1',
		'import Distill\n\ndef x := "\ndistill theorem foo"',
		'import Distill\n\n/-\ndistill theorem foo\n-/'
	])
		for (const structuredFromLean of [true, false])
			assert.equal(
				serializeBlocks({
					structuredFromLean,
					blocks: [{ id: 'p', kind: 'prelude', rawLines: source.split('\n') }]
				}),
				source
			);
});

test('what a document in English starts with comes after its imports, also if a theorem is new', () => {
	const source = (head: string, structuredFromLean: boolean) =>
		serializeBlocks({
			structuredFromLean,
			blocks: [
				{
					id: 'p',
					kind: 'prelude',
					rawLines: `${head}distill theorem q\n  1 = 1.`.split('\n')
				}
			]
		}).split('distill theorem')[0];
	for (const isRead of [true, false]) {
		assert.equal(
			source('module\n\npublic import Lean\n\n', isRead),
			'module\nimport Distill\n\npublic import Lean\nopen Distill Distill.English\n\n'
		);
		assert.equal(
			source('import DiscreteMath\n\n', isRead),
			'import Distill\nimport DiscreteMath\nopen Distill Distill.English\n\n'
		);
	}
	assert.equal(
		source('import Distill\nopen Distill\n\n', true),
		'import Distill\nopen Distill Distill.English\n\n'
	);
});
