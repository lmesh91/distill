/**
 * There and back: English → Lean → English → Lean, as the page shows them, for whole files of proofs.
 *
 *   node --experimental-strip-types scripts/round-trip.ts [--show] FILE.lean …
 *
 * For every verified theorem that is written in English: does the Lean of Code view compile, does it come back with the same sentences, and does a second round
 * change anything? `--show` prints what came back in other words.
 */
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { createUnstructuredDocument, projectView, reconcileInspection } from '../src/lib/document/hybridDocument.ts';

const LEAN = process.env.DISTILL_LEAN ?? join(import.meta.dirname, '../lean');
const place = mkdtempSync(join(tmpdir(), 'round-trip-'));

function inspect(text: string, name: string) {
	const file = join(place, name);
	writeFileSync(file, text);
	const run = spawnSync('lake', ['env', '.lake/build/bin/distill', '--json', file], { cwd: LEAN, encoding: 'utf8', maxBuffer: 1 << 30 });
	const json = run.stdout.split('\n').find((line) => line.startsWith('{'));
	const errors = (run.stdout + run.stderr).split('\n').filter((line) => !line.startsWith('{') && line.includes('error'));
	return { inspection: json ? JSON.parse(json) : null, errors };
}

/** What the page shows for `text` in one of its views */
function shown(text: string, view: 'english' | 'lean', name: string) {
	const { inspection, errors } = inspect(text, name);
	if (!inspection) return { text: null, errors, steps: [] as { declName: string; verified: boolean; steps: string[] }[] };
	const doc = reconcileInspection(createUnstructuredDocument(text), inspection, []);
	return {
		text: projectView(doc, view).lines.join('\n'),
		errors,
		steps: inspection.declarations.map((d: { declName: string; verification: { status: string }; steps: { englishSource: string }[] }) => ({
			declName: d.declName,
			verified: d.verification.status === 'verified',
			steps: d.steps.map((s) => s.englishSource)
		}))
	};
}

/** The sentences of a proof, without how they are laid out */
const sentences = (text: string): string[] =>
	text
		.split(/(?<=[.:?])\s+|\n+/)
		.map((s) => s.replace(/\s+/g, ' ').trim())
		.filter(Boolean);

const proofsOf = (english: string): Map<string, string[]> => {
	const proofs = new Map<string, string[]>();
	let name = '';
	let inProof = false;
	for (const line of english.split('\n')) {
		const title = /^distill (?:theorem|lemma) (.*)$/.exec(line);
		if (title) [name, inProof] = [title[1].trim(), false];
		else if (/^\S/.test(line)) {
			if (line.trim() === 'proof') inProof = true;
			else [name, inProof] = ['', false];
		} else if (name && inProof && line.trim()) proofs.set(name, [...(proofs.get(name) ?? []), ...sentences(line)]);
	}
	return proofs;
};

const show = process.argv.includes('--show');
const total = { proofs: 0, same: 0, sentences: 0, kept: 0, back: 0, compiles: 0, files: 0, stable: 0 };
for (const file of process.argv.slice(2).filter((a) => !a.startsWith('--'))) {
	total.files++;
	const first = readFileSync(file, 'utf8');
	const lean = shown(first, 'lean', 'first.lean');
	if (!lean.text) {
		console.log(`${file}: cannot be read\n${lean.errors.slice(0, 3).join('\n')}`);
		continue;
	}
	const english = shown(lean.text, 'english', 'lean.lean');
	if (english.errors.length === 0) total.compiles++;
	else console.log(`${file}: the Lean has errors\n  ${english.errors.slice(0, 5).join('\n  ')}`);
	writeFileSync(join(place, 'english.lean'), english.text ?? '');
	const again = english.text ? shown(english.text, 'lean', 'english.lean') : null;
	if (again?.text === lean.text) total.stable++;
	const before = proofsOf(first);
	const after = proofsOf(english.text ?? '');
	for (const [name, written] of before) {
		const back = after.get(name) ?? [];
		const left = [...back];
		const lost = written.filter((s) => {
			const i = left.indexOf(s);
			if (i >= 0) left.splice(i, 1);
			return i < 0;
		});
		total.proofs++;
		total.sentences += written.length;
		total.kept += written.length - lost.length;
		total.back += back.length;
		if (lost.length === 0 && left.length === 0) total.same++;
		else if (show) console.log(`\n${name}\n${lost.map((s) => `  - ${s}`).join('\n')}\n${left.map((s) => `  + ${s}`).join('\n')}`);
	}
}
console.log(
	`${total.files} files, ${total.compiles} with Lean that compiles, ${total.stable} where a second round gives the same Lean\n` +
		`${total.same} of ${total.proofs} proofs come back word for word\n` +
		`${total.kept} of ${total.sentences} sentences come back, in proofs that are ${total.back} sentences long then\n${place}`
);
