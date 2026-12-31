import test from 'node:test';
import assert from 'node:assert/strict';
import { EditorState } from '@codemirror/state';
import { insertionAt, wholePlaceholders } from './insertMenu.ts';
import { placeholdersIn, TEMPLATES } from './templates.ts';
import { previewMetaField, setPreviewMetaEffect, type LineRole } from './livePreview.ts';

const stateAt = (doc: string, line: number, role?: LineRole) => {
	const state = EditorState.create({ doc, extensions: [previewMetaField] });
	return state.update({
		selection: { anchor: state.doc.line(line).to },
		effects: setPreviewMetaEffect.of({
			lineSteps: new Map(),
			lineRoles: new Map(role ? [[line - 1, role]] : [])
		})
	}).state;
};
const words = (state: EditorState) => insertionAt(state)?.templates.map((t) => t.words[0]);

test('Templates are offered on empty lines outside of proofs, and for their own word', () => {
	const all = TEMPLATES.map((t) => t.words[0]);
	assert.deepEqual(all, [
		'theorem',
		'lemma',
		'definition',
		'noun',
		'operation',
		'function',
		'phrase',
		'example'
	]);
	assert.deepEqual(words(stateAt('', 1)), all);
	assert.deepEqual(words(stateAt('open Distill\n', 2, { kind: 'preamble' })), all);
	assert.equal(words(stateAt('proof\n', 2, { kind: 'step_english' })), undefined);
	assert.equal(words(stateAt('some text', 1)), undefined);
	assert.deepEqual(words(stateAt('Lemma', 1)), ['lemma']);
	assert.deepEqual(words(stateAt('def', 1)), ['definition']);
});

test('Every template has a placeholder to start with', () => {
	for (const { text } of TEMPLATES) assert.ok(placeholdersIn(text).length > 0, text);
});

test('Placeholders are found one after the other, and formulas are not placeholders', () => {
	const { text } = TEMPLATES.find((t) => t.words.includes('definition'))!;
	const found = placeholdersIn(text).map((p) => text.slice(p.from, p.to));
	assert.deepEqual(found, ['<title>', '<objects>', '<new property>', '<meaning>']);
	assert.deepEqual(placeholdersIn('  Suppose that a <b and c> d.'), []);
});

test('the cursor in a placeholder selects all of it, and next to it only a click does', () => {
	const doc = 'Let <objects>. Then';
	const start = EditorState.create({ doc, extensions: [previewMetaField, wholePlaceholders] });
	const selected = (anchor: number, userEvent?: string, head = anchor) => {
		const { from, to } = start.update({ selection: { anchor, head }, userEvent }).state.selection
			.main;
		return doc.slice(from, to);
	};
	for (const at of [4, 5, 8, 12, 13]) assert.equal(selected(at, 'select.pointer'), '<objects>');
	assert.equal(selected(3, 'select.pointer'), '');
	assert.equal(selected(14, 'select.pointer'), '');
	assert.equal(selected(5, 'select'), '<objects>');
	// The arrow keys get past it.
	assert.equal(selected(4, 'select'), '');
	assert.equal(selected(13, 'select'), '');
	assert.equal(selected(6, 'select.pointer', 9), '<objects>');
	assert.equal(selected(6, 'select.pointer', 16), 'bjects>. T');
	assert.equal(selected(6, 'select', 9), 'bje');
	assert.equal(selected(6), '');
});
