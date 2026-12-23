import test from 'node:test';
import assert from 'node:assert/strict';
import { EditorState } from '@codemirror/state';
import { insertionAt, nextPlaceholder, TEMPLATES } from './insertMenu.ts';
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
	for (const { text } of TEMPLATES) assert.ok(nextPlaceholder(text), text);
});

test('Placeholders are found one after the other, and formulas are not placeholders', () => {
	const { text } = TEMPLATES.find((t) => t.words.includes('definition'))!;
	const found: string[] = [];
	for (let at = nextPlaceholder(text); at; at = nextPlaceholder(text, at.to))
		found.push(text.slice(at.from, at.to));
	assert.deepEqual(found, ['<title>', '<objects>', '<new property>', '<meaning>']);
	assert.equal(nextPlaceholder('  Suppose that a <b and c> d.'), null);
});
