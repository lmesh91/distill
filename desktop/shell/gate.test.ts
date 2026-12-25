import assert from 'node:assert/strict';
import { test } from 'node:test';
import { createGate } from './gate.ts';

const uri = 'file:///Scratch.lean';

function setup(allowed: string[]) {
	const lean: { method: string; params: Record<string, never> }[] = [];
	const page: { id: number; error: object }[] = [];
	/** The versions that Lean has something to do with. */
	const atWork = new Map<string, unknown>();
	const gate = createGate({
		mayRun: (id) => id !== undefined && allowed.includes(id),
		toLean: (json) => lean.push(JSON.parse(json)),
		toPage: (json) => page.push(JSON.parse(json)),
		ontext: (name, version) => atWork.set(name, version),
		onclosed: (name) => atWork.delete(name),
		onchange: () => {}
	});
	const send = (method: string, params: object, id?: number) =>
		gate.receive(JSON.stringify({ jsonrpc: '2.0', id, method, params }));
	return {
		gate,
		page,
		lean,
		atWork,
		methods: () => lean.map(({ method }) => method.split('/').at(-1)),
		send,
		open: (text: string, version = 1) =>
			send('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version, text } }),
		change: (text: string, version: number) =>
			send('textDocument/didChange', {
				textDocument: { uri, version },
				contentChanges: [{ text }]
			})
	};
}

test('text whose document may not run, or is not known, does not reach Lean', () => {
	const { gate, open, change, send, lean, page } = setup(['mine']);
	send('initialize', {}, 0);
	open('from nowhere');
	gate.show('theirs');
	change('theirs', 2);
	send('textDocument/codeAction', { textDocument: { uri } }, 5);
	assert.ok(gate.isHeld());
	assert.doesNotMatch(JSON.stringify(lean), /nowhere|theirs/);
	// The page does not wait for an answer.
	assert.equal(page[0].id, 5);
	assert.ok(page[0].error);
});

test('when a document may run, Lean gets its newest text once, and then the session', () => {
	const allowed: string[] = [];
	const { gate, open, change, send, lean, methods } = setup(allowed);
	gate.show('theirs');
	open('one');
	send('$/lean/rpc/connect', { uri }, 1);
	change('two', 2);
	gate.review();
	assert.deepEqual(methods(), []);
	allowed.push('theirs');
	gate.review();
	assert.deepEqual(methods(), ['didOpen', 'connect']);
	assert.deepEqual(lean[0].params, {
		textDocument: { uri, languageId: 'lean4', version: 2, text: 'two' }
	});
	assert.equal(gate.isHeld(), false);
	change('three', 3);
	assert.deepEqual(methods(), ['didOpen', 'connect', 'didChange']);
});

test('a text stays with the document that it was sent for', () => {
	const { gate, open, change, lean } = setup(['mine']);
	gate.show('mine');
	open('my text');
	gate.show('theirs');
	change('their text', 2);
	// Going back to an own document lets nothing of the other one through.
	gate.show('mine');
	gate.review();
	assert.doesNotMatch(JSON.stringify(lean), /their text/);
	change('my text again', 3);
	assert.equal(gate.isHeld(), false);
	assert.match(JSON.stringify(lean), /my text again/);
	assert.doesNotMatch(JSON.stringify(lean), /their text/);
});

test('what is no message, or only a part of a text, is refused', () => {
	const { gate, open, send, lean } = setup(['mine']);
	gate.show('mine');
	open('text');
	for (const json of ['not json', 'null', '3']) assert.throws(() => gate.receive(json), json);
	const range = { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } };
	const textDocument = { uri, version: 2 };
	for (const contentChanges of [[{ range, text: 'x' }], [{ text: 'a' }, { text: 'b' }], []])
		assert.throws(() => send('textDocument/didChange', { textDocument, contentChanges }));
	assert.throws(() => send('textDocument/didOpen', { textDocument: { text: 'without a name' } }));
	assert.equal(lean.length, 1);
});

test('it says which version Lean has to do with, and when it has nothing to do with it any more', () => {
	const { gate, open, change, send, atWork } = setup(['mine']);
	gate.show('mine');
	open('one');
	change('two', 2);
	assert.equal(atWork.get(uri), 2);
	// This one is held, so Lean still has the one before it.
	gate.show('theirs');
	change('three', 3);
	assert.equal(atWork.get(uri), 2);
	send('textDocument/didClose', { textDocument: { uri } });
	assert.equal(atWork.size, 0);
});
