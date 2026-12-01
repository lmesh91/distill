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
