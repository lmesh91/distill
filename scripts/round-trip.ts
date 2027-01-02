/**
 * There and back: English → Lean → English → Lean, as the page shows them, for whole files of proofs.
 *
 *   node --experimental-strip-types scripts/round-trip.ts [--show] FILE.lean …
 *
 * Nobody needs the same words back, and nothing should get worse. So for each proved theorem that is written in English, this counts where
 * the exported Lean has an error, where Distill does not accept what comes back, where a step comes back without words, where the proof is clearly longer than before, where a sentence is there twice, and where a
 * second round still changes the Lean. `--show` prints these proofs, before and after.
 */
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join } from 'node:path';
import {
	createUnstructuredDocument,
	leanFileOf,
	projectView,
	reconcileInspection
} from '../src/lib/document/hybridDocument.ts';
import { programOnPath } from '../src/lib/program.ts';

const LEAN = process.env.DISTILL_LEAN ?? join(import.meta.dirname, '../lean');
const place = mkdtempSync(join(tmpdir(), 'round-trip-'));

const OPENS = 'import Distill.Course\nopen Distill Distill.Set Distill.English';

interface Shown {
	text: string;
	errors: { line: number; isError: boolean; message: string }[];
	verified: Set<string>;
}

/** What the page shows for `text` in one of its views. Lean is as it is exported. */
function shown(text: string, view: 'english' | 'lean', name: string): Shown | undefined {
	const file = join(place, name);
	writeFileSync(file, text);
	const run = spawnSync(programOnPath('lake'), ['env', '.lake/build/bin/distill', '--json', file], {
		cwd: LEAN,
		encoding: 'utf8',
		maxBuffer: 1 << 30
	});
	const lines = (run.stdout + run.stderr).split('\n');
	const json = lines.find((line) => line.startsWith('{'));
	const errors = lines.flatMap((line) => {
		const found = /^[^{].*?:(\d+):\d+: (error|warning)[^:]*: (.*)/.exec(line);
		return found
			? [{ line: Number(found[1]) - 1, isError: found[2] === 'error', message: found[3] }]
			: [];
	});
	if (!json) return undefined;
	const inspection = JSON.parse(json);
	const doc = reconcileInspection(createUnstructuredDocument(text), inspection, []);
	const projected = projectView(doc, view);
	return {
		// A step of Lean can need more than one sentence. The page shows the others as its details, and here they belong to the text.
		text:
			view === 'lean'
				? leanFileOf(doc, projected).text
				: [
						OPENS,
						...inspection.declarations.map((d: { fullEnglish?: string }) => d.fullEnglish ?? '')
					].join('\n\n'),
		errors,
		verified: new Set(
			inspection.declarations
				.filter((d: { verification: { status: string } }) => d.verification.status === 'verified')
				.map((d: { declName: string }) => d.declName)
		)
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
		} else if (name && inProof && line.trim())
			proofs.set(name, [...(proofs.get(name) ?? []), ...sentences(line)]);
	}
	return proofs;
};

/** By name, the lines of each declaration in Lean, from the line of `theorem` */
function declarationsOf(lean: string): Map<string, { from: number; text: string }> {
	const found = new Map<string, { from: number; text: string }>();
	let last: { from: number; text: string } | undefined;
	lean.split('\n').forEach((line, from) => {
		const name = /^(?:theorem|lemma) (\S+)/.exec(line)?.[1];
		if (name) found.set(name, (last = { from, text: line }));
		else if (/^\S/.test(line)) last = undefined;
		else if (last && line.trim()) last.text += `\n${line}`;
	});
	return found;
}
const nameOf = (title: string) => title.toLowerCase().replace(/[^\p{L}\p{N}]+/gu, '_');

const WITHOUT_WORDS = /no English explanation|\[unresolved\]|⋯/;
const show = process.argv.includes('--show');
const KINDS = [
	'error in Lean',
	'not proved again',
	'without words',
	'longer',
	'said twice',
	'changes again'
] as const;
const count = Object.fromEntries(KINDS.map((k) => [k, 0])) as Record<
	(typeof KINDS)[number],
	number
>;
const total = { proofs: 0, good: 0, written: 0, back: 0 };
for (const file of process.argv.slice(2).filter((a) => !a.startsWith('--'))) {
	const first = readFileSync(file, 'utf8');
	const name = basename(file);
	const lean = shown(first, 'lean', `1-${name}`);
	const english = lean && shown(lean.text, 'english', `2-${name}`);
	if (!english) {
		console.log(`${file}: cannot be read`);
		continue;
	}
	const again = shown(english.text, 'lean', `3-${name}`);
	const inLean = declarationsOf(lean.text);
	const inLeanAgain = declarationsOf(again?.text ?? '');
	const after = new Map([...proofsOf(english.text)].map(([title, s]) => [nameOf(title), s]));
	for (const [title, before] of proofsOf(first)) {
		const key = nameOf(title);
		const declaration = inLean.get(key);
		if (!declaration || !lean.verified.has(key)) continue;
		const back = after.get(key) ?? [];
		const to = declaration.from + declaration.text.split('\n').length;
		const errors = english.errors.filter(
			(e) => e.isError && e.line >= declaration.from && e.line < to
		);
		const start = english.text.split('\n').indexOf(`distill theorem ${title}`);
		const next = english.text
			.split('\n')
			.findIndex((line, i) => i > start && /^distill /.test(line));
		const refused = (again?.errors ?? []).filter(
			(e) => start >= 0 && e.line >= start && (next < 0 || e.line < next)
		);
		const twice = back.filter((s, i) => back.indexOf(s) < i && s.length > 25);
		const bad: (typeof KINDS)[number][] = [];
		if (errors.length > 0) bad.push('error in Lean');
		if (!again?.verified.has(key)) bad.push('not proved again');
		if (back.length === 0 || back.some((s) => WITHOUT_WORDS.test(s))) bad.push('without words');
		if (back.length > Math.max(before.length + 3, before.length * 1.5)) bad.push('longer');
		if (twice.length > 0) bad.push('said twice');
		if (inLeanAgain.get(key)?.text !== declaration.text) bad.push('changes again');
		total.proofs++;
		total.written += before.length;
		total.back += back.length;
		if (bad.length === 0) total.good++;
		for (const kind of bad) count[kind]++;
		if (show && bad.length > 0)
			console.log(
				[
					`\n== ${name}: ${title} (${bad.join(', ')})`,
					...errors.map((e) => `  ! ${e.message}`),
					...(again?.verified.has(key) ? [] : refused.map((e) => `  ? ${e.message}`)),
					...before.map((s) => `  - ${s}`),
					...declaration.text
						.split('\n')
						.slice(1)
						.map((s) => `  | ${s}`),
					...back.map((s) => `  + ${s}`)
				].join('\n')
			);
	}
	if (show) console.log(`-- ${name}`);
}
console.log(
	`${total.good} of ${total.proofs} proofs are as good after a round. ${total.written} sentences became ${total.back}.\n` +
		`${KINDS.map((k) => `${k}: ${count[k]}`).join(', ')}\n${place}`
);
