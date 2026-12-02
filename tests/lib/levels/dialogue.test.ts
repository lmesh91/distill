import assert from 'node:assert/strict';
import test from 'node:test';
import { dialogueTimeline } from '../../../src/lib/richText/dialogue.ts';
import { parseRichText } from '../../../src/lib/richText/parse.ts';

test('dialogue keeps emoji and combining marks together', () => {
	const { units } = dialogueTimeline([{ kind: 'text', text: 'A👩‍💻e\u0301' }]);
	assert.deepEqual(
		units.map((unit) => unit.kind === 'character' && unit.text),
		['A', '👩‍💻', 'e\u0301']
	);
});

test('punctuation pauses before the next character', () => {
	const { units } = dialogueTimeline([{ kind: 'text', text: 'a,b.c' }]);
	assert.deepEqual(
		units.map((unit) => unit.delay),
		[0, 24, 104, 128, 278]
	);
});

test('formatted math and code reveal whole in reading order', () => {
	const segments = parseRichText('Prove $A ⊆ A$ using `intro x hx`.');
	const { units } = dialogueTimeline(segments);
	assert.deepEqual(
		units.filter((unit) => unit.kind === 'formatted').map((unit) => unit.segment),
		segments.filter((segment) => segment.kind !== 'text')
	);
	assert.ok(units.every((unit, index) => index === 0 || unit.delay >= units[index - 1].delay));
});

test('long dialogue finishes within 4.2 seconds without losing text', () => {
	const source = 'A long description. '.repeat(200);
	const { units, duration } = dialogueTimeline([{ kind: 'text', text: source }]);
	assert.equal(duration, 4200);
	assert.ok(units.at(-1)!.delay <= duration);
	assert.equal(units.map((unit) => (unit.kind === 'character' ? unit.text : '')).join(''), source);
});

test('empty dialogue needs no reveal', () => {
	assert.deepEqual(dialogueTimeline([]), { units: [], duration: 0 });
});

test('dialogue lines finish all goal lines before any description lines', async () => {
	const { dialogueLines } = await import('../../../src/lib/richText/dialogue.ts');
	const lines = dialogueLines(
		parseRichText('First goal line.\nSecond goal line.'),
		parseRichText('First description.\nSecond description.')
	);
	assert.deepEqual(
		lines.map((line) => line.label),
		['Goal', 'Goal', 'Description', 'Description']
	);
	assert.ok(lines.every((line) => line.units[0].delay === 0));
});

test('line splitting preserves complete math and block code fragments', async () => {
	const { dialogueLines } = await import('../../../src/lib/richText/dialogue.ts');
	const source = parseRichText(
		'Prove $A \\subseteq A$.\n```lean4\nintro x hx\nexact hx\n```\nDone.'
	);
	const lines = dialogueLines(source, []);
	assert.equal(lines.length, 3);
	assert.deepEqual(
		lines.flatMap((line) =>
			line.units.filter((unit) => unit.kind === 'formatted').map((unit) => unit.segment)
		),
		source.filter((segment) => segment.kind !== 'text')
	);
});

test('long prose breaks at word boundaries and empty paragraphs add no empty lines', async () => {
	const { dialogueLines } = await import('../../../src/lib/richText/dialogue.ts');
	const lines = dialogueLines(parseRichText('\n\n' + 'A short word. '.repeat(30)), []);
	assert.ok(lines.length > 1);
	assert.ok(lines.every((line) => line.units.length > 0 && line.duration <= 4200));
	assert.equal(dialogueLines([], []).length, 0);
});

test('only example-proof lines are numbered, starting at one after the instruction', async () => {
	const { dialogueLines } = await import('../../../src/lib/richText/dialogue.ts');
	const lines = dialogueLines(
		parseRichText('Write Lean whose translation matches this proof:'),
		parseRichText('Use `exact hx`.'),
		parseRichText('Take an element of $A$.\nTherefore $A \\subseteq A$.')
	);
	assert.deepEqual(
		lines.map((line) => line.number),
		[undefined, 1, 2, undefined]
	);
	assert.deepEqual(
		lines.map((line) => line.label),
		['Goal', 'Example proof', 'Example proof', 'Description']
	);
	for (const line of lines)
		assert.deepEqual(dialogueTimeline(line.segments), {
			units: line.units,
			duration: line.duration
		});
	assert.ok(lines[1].segments.some((segment) => segment.kind === 'math'));
	assert.ok(lines[3].segments.some((segment) => segment.kind === 'code'));
});

test('levels without an example proof never number the goal or description', async () => {
	const { dialogueLines } = await import('../../../src/lib/richText/dialogue.ts');
	const lines = dialogueLines(
		parseRichText('First goal.\nSecond goal.'),
		parseRichText('A description.\nMore description.')
	);
	assert.equal(lines.length, 4);
	assert.ok(lines.every((line) => line.number === undefined));
});

test('a wrapped example-proof line keeps its original single number', async () => {
	const { dialogueLines } = await import('../../../src/lib/richText/dialogue.ts');
	const proof = 'A long proof sentence with several words. '.repeat(5);
	const lines = dialogueLines([], [], parseRichText(proof + '\nNext proof step.'));
	assert.equal(lines.length, 2);
	assert.deepEqual(
		lines.map((line) => line.number),
		[1, 2]
	);
	assert.deepEqual(lines[0].segments, parseRichText(proof));
});
