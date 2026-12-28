import assert from 'node:assert/strict';
import { readdirSync, readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { test } from 'node:test';
import cases from '../../tests/programs.json' with { type: 'json' };
import { canRunPrograms, surroundings } from './programs.ts';

const root = resolve(import.meta.dirname, '../..');

// `lean/Tests/Programs.lean` asks the same of what `distill verify` uses. A string that begins inside of another one, or a comment that hides
// something, is among them.
test('everything that runs code of a document is noticed', () => {
	for (const text of cases.runs) assert.equal(canRunPrograms(text), true, text);
});

test('however long or deep a text is, there is an answer, and soon', () => {
	const began = performance.now();
	for (const piece of [
		'-',
		'/-',
		'@[simp ',
		'@[simp, ',
		'@[simp (',
		'"',
		'«',
		"'",
		'a ',
		'distill '
	]) {
		const long = piece.repeat(50_000);
		assert.equal(canRunPrograms(`${long}\n@[init f] def g := 1`), true, piece);
		assert.equal(canRunPrograms(`${long}\n#eval 1`), true, piece);
	}
	assert.equal(canRunPrograms(`notation "${')'.repeat(100_000)}`), true);
	assert.ok(performance.now() - began < 5000);
});

test('English and plain theorems are not', () => {
	for (const text of cases.plain)
		if (!cases.unsure.includes(text)) assert.equal(canRunPrograms(text), false, text);
	// Whoever makes these plain can take them from the list.
	for (const text of cases.unsure.filter((t) => !t.includes('«')))
		assert.equal(canRunPrograms(text), true, text);
	assert.equal(canRunPrograms('@[distill_name «group»] def g := 1'), false);
});

test('what people would paste does not ask for anything', () => {
	const files = ['scripts/survey/gallery', 'tests/review/verified', 'tests/review/prose'].flatMap(
		(folder) => readdirSync(join(root, folder)).map((name) => join(root, folder, name))
	);
	files.push(join(root, 'tests/student/proofs.txt'));
	assert.ok(files.length > 10);
	const noticed = files.filter((file) => canRunPrograms(readFileSync(file, 'utf8')));
	assert.deepEqual(noticed, []);
});

test('a paste is judged with what it stands in, and not with the rest of the document', () => {
	const own = '#eval 1\n\ntheorem a : True := by\n  trivial\n\n#eval 2\n';
	const pasted = own.replace('  trivial', '  intro x\n  trivial');
	assert.equal(surroundings(own, pasted), 'theorem a : True := by\n  intro x\n  trivial\n');
	// Into a command, and into one that goes on after a line that is empty.
	const program = 'theorem a : True := trivial\n\n#eval f\n\n  <| g\n';
	assert.ok(surroundings(program, program.replace('g', 'g h')).includes('#eval'));
	assert.ok(surroundings('#eval\nf', '#eval\nf g').includes('#eval'));
	assert.equal(surroundings('', 'one'), 'one');
	assert.equal(surroundings('a', 'a'), 'a');
});
