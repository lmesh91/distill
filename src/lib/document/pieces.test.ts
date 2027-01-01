/**
 * What an edit does not touch stays, however the author lays out the proof: a header, its proof, a comment
 * and the next theorem can all be on one line. Documents are put together from pieces with known places, as
 * Lean gives them.
 */
import test from 'node:test';
import assert from 'node:assert/strict';
import type { DocumentInspection, InteractiveDecl, InteractiveStep } from '../lean/client.ts';
import {
	applyBlockOp,
	createUnstructuredDocument,
	mapViewChangeToOp,
	projectView,
	reconcileInspection,
	serializeBlocks,
	type BlockDocument,
	type StepLanguage
} from './hybridDocument.ts';
import { checked } from './proofFixture.ts';

function randomFrom(seed: number) {
	let s = (seed * 2654435761) >>> 0;
	const int = (n: number) => {
		s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
		return Math.floor((s / 2 ** 32) * n);
	};
	return {
		int,
		pick: <T>(xs: readonly T[]): T => xs[int(xs.length)],
		chance: (p: number) => int(1000) < p * 1000
	};
}
type Random = ReturnType<typeof randomFrom>;

/** Text that knows where it is. */
function writer() {
	let text = '';
	const place = () => {
		const lines = text.split('\n');
		return { line: lines.length - 1, character: lines[lines.length - 1].length };
	};
	return {
		text: () => text,
		place,
		add(more: string) {
			const from = place();
			text += more;
			const to = place();
			return {
				startLine: from.line,
				startChar: from.character,
				endLine: to.line,
				endChar: to.character
			};
		}
	};
}
const place = (s: { startLine: number; startChar: number }) => ({
	line: s.startLine,
	character: s.startChar
});

interface Sample {
	source: string;
	inspection: DocumentInspection;
	/** Every part of the source that somebody wrote, each different from the others. */
	parts: string[];
	names: string[];
}

function randomSample(r: Random): Sample {
	const w = writer();
	const parts: string[] = [];
	const names: string[] = [];
	const declarations: InteractiveDecl[] = [];
	let made = 0;
	const unique = (text: string) => {
		const part = text.replace('#', `_${++made}_`);
		parts.push(part);
		return part;
	};
	const stepOf = (
		span: InteractiveStep['leanSpans'][0],
		lean: string,
		more = {}
	): InteractiveStep => ({
		id: `s${made}`,
		kind: 'step',
		text: [{ kind: 'text', text: `Then fact ${made}.` }],
		leanSpans: [span],
		sourceMode: 'lean',
		origin: 'authored',
		englishSource: `Then fact ${made}.`,
		leanSource: lean,
		originRelation: 'direct',
		nodeIds: [],
		hasExpansion: false,
		children: [],
		...more
	});
	w.add('import Distill\nopen Distill Distill.English\n');
	const count = 1 + r.int(3);
	for (let k = 0; k < count; k++) {
		if (k === 0 || !r.chance(0.35)) w.add(r.pick(['\n', '\n\n']));
		else w.add(' ');
		if (r.chance(0.2)) w.add(unique('open Nat# in') + r.pick([' ', '\n']));
		const name = `t_${k}`;
		names.push(name);
		const from = w.place();
		if (r.chance(0.2)) w.add(unique('@[simp#]') + r.pick([' ', '\n']));
		w.add(`theorem ${name}`);
		w.add(unique(' (h# : P)'));
		w.add(r.pick([' ', '\n    ']) + ': P :=');
		const isTerm = r.chance(0.4);
		if (!isTerm) w.add(r.pick([' ', '  ']) + 'by');
		const headerEnd = w.place();
		const isInline = r.chance(0.7);
		w.add(isInline ? r.pick([' ', '  ']) : '\n  ');
		if (r.chance(0.15)) w.add(unique('/- note # -/') + ' ');
		const steps: InteractiveStep[] = [];
		const stepStarts: { line: number; character: number }[] = [];
		const comments: { line: number; character: number }[] = [];
		const comment = (text: string) => {
			w.add(' ');
			comments.push(w.place());
			w.add(unique(text));
		};
		let endsWithComment = false;
		const bodyFrom = w.place();
		if (isTerm) {
			const lines = 1 + r.int(2);
			w.add(unique('⟨h#,'));
			for (let i = 1; i < lines; i++) w.add('\n    ' + unique('x#,'));
			w.add(' y⟩');
		} else {
			const column = bodyFrom.character;
			const sequence = (depth: number, indent: number): InteractiveStep[] => {
				const out: InteractiveStep[] = [];
				const howMany = 1 + r.int(3);
				for (let i = 0; i < howMany; i++) {
					if (i > 0) {
						const isInline = !endsWithComment && r.chance(0.5);
						if (isInline && r.chance(0.2)) comment('/- in # -/');
						w.add(isInline ? '; ' : '\n' + ' '.repeat(indent));
					}
					endsWithComment = false;
					if (depth < 1 && r.chance(0.25)) {
						const lean = unique('have k# : Q := by');
						const span = w.add(lean);
						stepStarts.push(place(span));
						w.add(r.chance(0.6) ? ' ' : '\n' + ' '.repeat(indent + 2));
						const step = stepOf(span, lean);
						const at = w.place();
						step.children = sequence(depth + 1, at.character);
						out.push({ ...step, leanSpans: [span] });
						// `;` would go on in the inner proof.
						if (i < howMany - 1) {
							w.add('\n' + ' '.repeat(indent));
							const last = unique('exact z#');
							const lastSpan = w.add(last);
							stepStarts.push(place(lastSpan));
							out.push(stepOf(lastSpan, last));
							return out;
						}
					} else {
						const lean = unique('exact h#');
						const span = w.add(lean);
						stepStarts.push(place(span));
						out.push(stepOf(span, lean));
						if (r.chance(0.2)) {
							comment('-- so #');
							endsWithComment = true;
						}
					}
				}
				return out;
			};
			steps.push(...sequence(0, column));
		}
		const to = w.place();
		const span = {
			startLine: from.line,
			startChar: from.character,
			endLine: to.line,
			endChar: to.character
		};
		const bodySpan = { ...span, startLine: bodyFrom.line, startChar: bodyFrom.character };
		if (isTerm) steps.push(stepOf(span, 'term'));
		declarations.push({
			id: `decl:${name}`,
			declName: name,
			role: 'theorem',
			span,
			headerSpan: { ...span, endLine: headerEnd.line, endChar: headerEnd.character },
			bodySpan,
			stepStarts,
			comments,
			isTermProof: isTerm,
			headerOrigin: 'lean',
			englishHeader: `distill theorem ${name.replace('_', ' ')}\n  Suppose that P.\n  Then P.`,
			leanHeader: '',
			verification: checked,
			steps
		} as unknown as InteractiveDecl);
		if (endsWithComment) w.add('\n');
		else if (r.chance(0.35)) w.add(' ' + unique('-- remark #') + '\n');
		else if (r.chance(0.2)) w.add(' ' + unique('/- after # -/'));
	}
	w.add(r.pick(['', '\n', ' \n\n']));
	return { source: w.text(), inspection: { declarations } as DocumentInspection, parts, names };
}

const open = ({ source, inspection }: Sample): BlockDocument =>
	reconcileInspection(createUnstructuredDocument(source), inspection, []);

function edit(doc: BlockDocument, view: StepLanguage, next: string): BlockDocument {
	const proj = projectView(doc, view);
	const lines = next.split('\n');
	let from = 0;
	while (from < Math.min(lines.length, proj.lines.length) && lines[from] === proj.lines[from])
		from++;
	let same = 0;
	while (
		same < Math.min(lines.length, proj.lines.length) - from &&
		lines.at(-1 - same) === proj.lines.at(-1 - same)
	)
		same++;
	const op = mapViewChangeToOp(doc, view, proj, {
		fromLine: from,
		toLineExclusive: proj.lines.length - same,
		replacementLines: lines.slice(from, lines.length - same),
		fullText: next,
		oldLineCount: proj.lines.length
	});
	return op ? applyBlockOp(doc, op) : doc;
}

const runs = Number(process.env.RUNS ?? 1500);
const each = (check: (sample: Sample, r: Random, context: string) => void) => {
	for (let seed = 1; seed <= runs; seed++) {
		const r = randomFrom(seed);
		const sample = randomSample(r);
		check(sample, r, `seed ${seed}\n${sample.source}`);
	}
};

test('the pieces of a document are its source, and Code view shows Lean as it is written', () => {
	each((sample, _, context) => {
		const doc = open(sample);
		assert.equal(serializeBlocks(doc), sample.source, context);
		assert.equal(projectView(doc, 'lean').text, sample.source, context);
		// Lean's answer about the same text changes nothing.
		const again = reconcileInspection(doc, sample.inspection, []);
		assert.equal(serializeBlocks(again), sample.source, context);
	});
});

test('Document view shows every proof', () => {
	each((sample, _, context) => {
		const shown = projectView(open(sample), 'english').text;
		const countSteps = (steps: InteractiveStep[]): number =>
			steps.reduce((n, s) => n + 1 + countSteps(s.children ?? []), 0);
		const steps = sample.inspection.declarations!.reduce((n, d) => n + countSteps(d.steps!), 0);
		assert.equal(shown.split('Then fact').length - 1, steps, `${context}\nshown as\n${shown}`);
	});
});

test('another title changes the name, and nothing else', () => {
	each((sample, r, context) => {
		const doc = open(sample);
		const k = r.int(sample.names.length);
		const shown = projectView(doc, 'english').text;
		const next = edit(doc, 'english', shown.replace(`theorem t ${k}`, `theorem t ${k} revised`));
		const name = sample.names[k];
		const after = serializeBlocks(next).split('\n');
		const before = sample.source.replace(`theorem ${name}`, `theorem ${name}_revised`).split('\n');
		assert.equal(after.length, before.length, context);
		// Lines that are aligned with something on the line of the name move with it.
		for (const [i, line] of after.entries())
			if (line !== before[i]) {
				assert.equal(line.trimStart(), before[i].trimStart(), context);
				assert.equal(line.length - before[i].length, '_revised'.length, context);
				assert.ok(
					before[i].length - before[i].trimStart().length > `theorem ${name}`.length,
					context
				);
			}
	});
});

test('an edit in Document view keeps every part that is not on the edited line', () => {
	each((sample, r, context) => {
		const doc = open(sample);
		const proj = projectView(doc, 'english');
		const editable = proj.lines.flatMap((l, i) =>
			l.includes('Then') || l.includes('Suppose') ? [i] : []
		);
		const at = r.pick(editable);
		const owner = proj.owners[at];
		const next = edit(doc, 'english', proj.lines.with(at, '  Now something new.').join('\n'));
		const after = serializeBlocks(next);
		assert.ok(after.includes('Now something new.'), context);

		// What the edited line stood for can go. Everything else is there, once and in its order.
		const block = doc.blocks[owner.blockIdx];
		assert.ok(block.kind === 'declaration');
		const replaced =
			owner.kind === 'header'
				? block.rawHeaderLines.join('\n')
				: (() => {
						let steps = block.steps;
						let text = '';
						for (const i of owner.stepPath!) {
							text = steps[i].rawLines.join('\n');
							steps = steps[i].children;
						}
						return text;
					})();
		let from = 0;
		for (const part of sample.parts) {
			if (replaced.includes(part)) continue;
			const found = after.indexOf(part, from);
			assert.ok(
				found >= 0,
				`${part} is lost, line ${at} of\n${proj.text}\n${context}\nis\n${after}`
			);
			assert.equal(after.indexOf(part, found + 1), -1, `${part} is there twice\n${after}`);
			from = found + part.length;
		}
		// And it is taken back as it was.
		assert.equal(serializeBlocks(doc), sample.source, context);
	});
});

test('an edit in Code view is the same edit of the source', () => {
	each((sample, r, context) => {
		const doc = open(sample);
		const from = r.int(sample.source.length + 1);
		const to = Math.min(sample.source.length, from + r.pick([0, 0, 1, 5, 40]));
		const insert = r.pick(['', 'x', ' ', '\n', 'exact q', '\n  simp\n']);
		const wanted = sample.source.slice(0, from) + insert + sample.source.slice(to);
		if (wanted.trim() === '') return;
		// What the document adds by itself has a test of its own.
		if (from < sample.source.indexOf('theorem')) return;
		const after = serializeBlocks(edit(doc, 'lean', wanted));
		assert.equal(after, wanted, `${from} to ${to} ${JSON.stringify(insert)}: ${context}`);
	});
});
