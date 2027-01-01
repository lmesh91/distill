import assert from 'node:assert/strict';
import { test } from 'node:test';
import { Text } from '@codemirror/state';
import { resolveDiagnostics, withoutFixes } from '../../../src/lib/lean/diagnostics.ts';

test('resolves explicit start/end ranges to document offsets', () => {
	const doc = Text.of(['theorem foo : 1 = 2 := by', '  rfl']);
	const resolved = resolveDiagnostics(doc, [
		{
			severity: 1,
			message: 'type mismatch',
			range: { start: { line: 1, character: 2 }, end: { line: 1, character: 5 } }
		}
	]);
	assert.equal(resolved.length, 1);
	assert.equal(doc.sliceString(resolved[0].from, resolved[0].to), 'rfl');
	assert.equal(resolved[0].severity, 'error');
});

test('expands zero-width diagnostic range to cover token at position', () => {
	const doc = Text.of(['  sorry']);
	const resolved = resolveDiagnostics(doc, [
		{
			severity: 2,
			message: "declaration uses 'sorry'",
			range: { start: { line: 0, character: 2 } }
		}
	]);
	assert.equal(resolved.length, 1);
	assert.equal(doc.sliceString(resolved[0].from, resolved[0].to), 'sorry');
});

test('clamps out-of-bounds diagnostic lines safely without throwing', () => {
	const doc = Text.of(['example : True := trivial']);
	const resolved = resolveDiagnostics(doc, [
		{
			severity: 1,
			message: 'eof error',
			range: { start: { line: 99, character: 50 } }
		}
	]);
	assert.equal(resolved.length, 1);
	assert.ok(resolved[0].from >= 0 && resolved[0].to <= doc.length);
});

test('a suggestion that is on a button is not in the message too', () => {
	const message = "parse error near 'Sinse'. Did you mean this?\n  Since P, Q.\n  Since Q, P.";
	assert.equal(
		withoutFixes(message, [{ title: 'Since P, Q.' }, { title: 'Since Q, P.' }]),
		"parse error near 'Sinse'. Did you mean this?"
	);
	assert.equal(withoutFixes(message, []), message);
});
