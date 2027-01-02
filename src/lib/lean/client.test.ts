import assert from 'node:assert/strict';
import { test } from 'node:test';
import {
	connectLean,
	suggestionsFrom,
	type Diagnostic,
	type DocumentInspection
} from './client.ts';
import { headerOf } from './header.ts';

function setup(more: Partial<Parameters<typeof connectLean>[2]> = {}) {
	const sent: { id?: number; method: string; params: Record<string, unknown> }[] = [];
	const statuses: string[] = [];
	const diagnostics: Diagnostic[][] = [];
	let closed = false;
	const socket = {
		readyState: WebSocket.CONNECTING,
		onopen: null,
		onmessage: null,
		onclose: null,
		onerror: null,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => (closed = true)
	} as unknown as WebSocket;
	const client = connectLean(socket, 'example : True := by\n  trivial', {
		onstatus: (status) => statuses.push(status),
		ondiagnostics: (items) => diagnostics.push(items),
		...more
	});
	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));
	return {
		client,
		socket,
		sent,
		statuses,
		diagnostics,
		receive,
		get closed() {
			return closed;
		},
		open() {
			Object.defineProperty(socket, 'readyState', { value: WebSocket.OPEN, configurable: true });
			socket.onopen?.call(socket, new Event('open'));
			receive({ id: 0, result: {} });
		}
	};
}

test('opens with the latest code even when edited before Lean initializes', () => {
	const session = setup();
	session.client.update('example : 1 = 1 := rfl');
	session.open();
	assert.deepEqual(
		session.sent.map((message) => message.method),
		['initialize', 'initialized', 'textDocument/didOpen']
	);
	assert.deepEqual(session.sent[2].params.textDocument, {
		uri: 'file:///Scratch.lean',
		languageId: 'lean4',
		version: 1,
		text: 'example : 1 = 1 := rfl'
	});
	session.client.dispose();
});

test('sends edits once and ignores diagnostics and progress for stale or other documents', () => {
	const session = setup();
	session.open();
	session.client.update('example : 1 = 2 := rfl');
	session.client.update('example : 1 = 2 := rfl');
	assert.equal(session.sent.length, 4);
	assert.deepEqual(session.sent[3], {
		jsonrpc: '2.0',
		method: 'textDocument/didChange',
		params: {
			textDocument: { uri: 'file:///Scratch.lean', version: 2 },
			contentChanges: [{ text: 'example : 1 = 2 := rfl' }]
		}
	});
	const error = { severity: 1, message: 'Not equal', range: { start: { line: 0, character: 0 } } };
	for (const [uri, version] of [
		['file:///Scratch.lean', 1],
		['file:///Other.lean', 2],
		['file:///Scratch.lean', 2]
	]) {
		session.receive({
			method: 'textDocument/publishDiagnostics',
			params: { uri, version, diagnostics: [error] }
		});
		session.receive({
			method: '$/lean/fileProgress',
			params: { textDocument: { uri, version }, processing: [] }
		});
	}
	assert.deepEqual(session.diagnostics, [[], [error]]);
	assert.deepEqual(session.statuses, ['Connecting…', 'Checking…', 'Checking…', 'Done']);
	session.client.dispose();
});

test('a wrong import ends the check, and a program that ends Lean is said', async () => {
	const range = (line: number) => ({ start: { line, character: 0 }, end: { line, character: 9 } });
	const statusAfter = async (text: string, line: number, isDiagnosticFirst: boolean) => {
		const session = setup();
		session.open();
		session.client.update(text);
		const document = { uri: 'file:///Scratch.lean', version: 2 };
		const messages = [
			{
				method: '$/lean/fileProgress',
				params: { textDocument: document, processing: [{ range: range(0), kind: 2 }] }
			},
			{
				method: 'textDocument/publishDiagnostics',
				params: {
					...document,
					diagnostics: [{ severity: 1, message: 'something', range: range(line) }]
				}
			}
		];
		for (const message of isDiagnosticFirst ? messages.toReversed() : messages)
			session.receive(message);
		assert.ok(['Done', 'Checking…'].includes(session.statuses.at(-1)!));
		await new Promise((resolve) => setTimeout(resolve, 600));
		session.client.dispose();
		return session.statuses.at(-1);
	};
	const text = '-- mine\nimport Distill.Nothing\n\ntheorem one : 1 = 2 := rfl\n#eval stop';
	const ended = 'Disconnected: a program in it has ended Lean';
	for (const isDiagnosticFirst of [true, false]) {
		assert.equal(await statusAfter(text, 0, isDiagnosticFirst), 'Done');
		assert.equal(await statusAfter(text, 1, isDiagnosticFirst), 'Done');
		assert.equal(await statusAfter(text, 3, isDiagnosticFirst), ended);
	}
});

test('the imports end where something else begins', () => {
	for (const [text, line] of [
		['theorem a', 0],
		['/- Homework -/\nimport Distill\nimport Mathlib\n\ntheorem a', 4],
		['/-\nCopyright /- 2026 -/\n-/\nmodule\npublic import Lean -- x\n#eval 1', 5],
		['import Distill\n/-- Doc -/\ntheorem a', 2],
		['import Distill\n', Infinity],
		['/- not finished\nimport Distill\ntheorem a', Infinity]
	] as const)
		assert.equal(headerOf(text).code, line, text);
});

test('closes the document and removes socket handlers on disposal', () => {
	const session = setup();
	session.open();
	session.client.dispose();
	session.client.dispose();
	session.client.update('ignored');
	assert.equal(session.sent.length, 4);
	assert.equal(session.sent[3].method, 'textDocument/didClose');
	assert.equal(session.closed, true);
	assert.equal(session.socket.onopen, null);
	assert.equal(session.socket.onmessage, null);
	assert.equal(session.socket.onclose, null);
	assert.equal(session.socket.onerror, null);
});

test('requests a translation once Lean finishes checking the current version', () => {
	const sent: { id?: number; method: string; params: Record<string, unknown> }[] = [];
	const translations: unknown[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;
	const client = connectLean(socket, 'example : True := trivial', {
		onstatus: () => {},
		ondiagnostics: () => {},
		ontranslation: (lines) => translations.push(lines)
	});
	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));
	const done = (version: number) =>
		receive({
			method: '$/lean/fileProgress',
			params: { textDocument: { uri: 'file:///Scratch.lean', version }, processing: [] }
		});

	receive({ id: 0, result: {} });
	const connect = sent.at(-1)!;
	assert.equal(connect.method, '$/lean/rpc/connect');
	done(1);
	assert.equal(sent.at(-1), connect, 'waits for the RPC session');

	receive({ id: connect.id, result: { sessionId: '18446744073709551615' } });
	const call = sent.at(-1)!;
	assert.equal(call.method, '$/lean/rpc/call');
	assert.equal(call.params.method, 'Distill.translate');
	assert.equal(call.params.sessionId, '18446744073709551615');

	client.update('example : True := by trivial');
	receive({ id: call.id, result: [{ line: 0, english: [{ kind: 'text', text: 'stale' }] }] });
	done(2);
	const next = sent.at(-1)!;
	receive({ id: next.id, result: [{ line: 0, english: [{ kind: 'text', text: 'fresh' }] }] });
	receive({ id: 999, error: { code: -32601, message: 'unrelated' } });
	assert.deepEqual(translations, [[{ line: 0, english: [{ kind: 'text', text: 'fresh' }] }]]);
	client.dispose();
});

test('allows editing after a disconnect without sending to a closed socket', () => {
	const session = setup();
	session.open();
	Object.defineProperty(session.socket, 'readyState', { value: WebSocket.CLOSED });
	session.socket.onclose?.call(session.socket, { reason: 'Lean exited' } as CloseEvent);
	session.client.update('example : True := by trivial');
	assert.equal(session.sent.length, 3);
	assert.equal(session.statuses.at(-1), 'Disconnected: Lean exited');
	session.client.dispose();
});

test('Distill.inspect names the last translation as its base, and releases the one before', () => {
	const sent: { id?: number; method: string; params: Record<string, unknown> }[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;
	const client = connectLean(socket, 'import Distill', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: () => {}
	});
	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));
	const check = (version: number) =>
		receive({
			method: '$/lean/fileProgress',
			params: { textDocument: { uri: 'file:///Scratch.lean', version }, processing: [] }
		});
	const callsOf = (method: string) =>
		sent.filter((m) => m.method === '$/lean/rpc/call' && m.params.method === method);
	const calls = () => callsOf('Distill.inspect');
	const confirms = () => callsOf('Distill.confirm');
	const released = () => sent.filter((m) => m.method === '$/lean/rpc/release');
	const answer = (call: number, p: number) =>
		receive({
			id: calls()[call].id,
			result: { schemaVersion: 2, declarations: [], semanticTokens: [], lines: [], document: { p } }
		});
	const confirm = (call: number, p: number) =>
		receive({
			id: confirms()[call].id,
			result: { accounting: {}, isVerified: true, document: { p } }
		});
	const connect = (sessionId: string) => {
		const request = sent.filter((m) => m.method === '$/lean/rpc/connect').at(-1)!;
		receive({ id: request.id, result: { sessionId } });
	};

	socket.onopen?.call(socket, new Event('open'));
	receive({ id: 0, result: {} });
	connect('sess-1');
	check(1);
	assert.deepEqual(calls()[0].params.params, { keep: true, draft: true });
	answer(0, 0);
	assert.deepEqual(confirms()[0].params.params, { draft: { p: 0 } });
	assert.equal(released().length, 0);
	// What is confirmed takes the place of the draft.
	confirm(0, 1);
	assert.deepEqual(released()[0].params.refs, [{ p: 0 }]);

	// Two requests that are under way at once both name the first translation.
	client.update('import Distill\n');
	check(2);
	client.update('import Distill\n\n');
	check(3);
	assert.deepEqual(calls()[1].params.params, { keep: true, base: { p: 1 }, draft: true });
	assert.deepEqual(calls()[2].params.params, { keep: true, base: { p: 1 }, draft: true });
	// The first answer is about a version that Lean may have stopped checking, so it is no base.
	answer(1, 2);
	assert.deepEqual(released()[1].params.refs, [{ p: 2 }]);
	assert.equal(confirms().length, 1, 'nobody asks about a version that is gone');
	answer(2, 3);
	assert.deepEqual(released()[2].params.refs, [{ p: 1 }]);

	// A new session knows nothing of the references of the old one.
	client.update('import Distill\n\n\n');
	check(4);
	// The text has changed before the draft was confirmed. The next version can build on the draft all the same.
	confirm(1, 4);
	assert.deepEqual(released()[3].params.refs, [{ p: 4 }]);
	assert.deepEqual(calls()[3].params.params, { keep: true, base: { p: 3 }, draft: true });
	receive({ id: calls()[3].id, error: { code: -32900, message: 'Outdated RPC session' } });
	connect('sess-2');
	assert.deepEqual(calls()[4].params.params, { keep: true, draft: true });
	client.dispose();
});

test('a draft is shown at once, and only its confirmation can verify the document', () => {
	const sent: { id?: number; method: string; params: Record<string, unknown> }[] = [];
	const told: DocumentInspection[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;
	const client = connectLean(socket, 'import Distill', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: (inspection) => told.push(inspection!)
	});
	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));
	const answer = (method: string, message: object) =>
		receive({ id: sent.findLast((m) => m.params?.method === method)!.id, ...message });
	const check = (version: number) =>
		receive({
			method: '$/lean/fileProgress',
			params: { textDocument: { uri: 'file:///Scratch.lean', version }, processing: [] }
		});
	const draft = { schemaVersion: 2, declarations: [], semanticTokens: [], lines: [] };
	const verdict = { accounting: { isVerified: true, unchecked: [] }, isVerified: true };
	socket.onopen?.call(socket, new Event('open'));
	receive({ id: 0, result: {} });
	receive({
		id: sent.find((m) => m.method === '$/lean/rpc/connect')!.id,
		result: { sessionId: 'sess-1' }
	});
	check(1);
	// Even if the draft said so itself
	answer('Distill.inspect', { result: { ...draft, isVerified: true, document: { p: 1 } } });
	assert.equal(told.length, 1);
	assert.equal(told[0].isDraft, true);
	assert.equal(told[0].isVerified, false);
	answer('Distill.confirm', { result: { ...verdict, document: { p: 2 } } });
	assert.equal(told.length, 2);
	assert.equal(told[1].isDraft, undefined);
	assert.equal(told[1].isVerified, true);
	assert.equal(told[1].declarations, told[0].declarations);

	// The verdict does not wait for the Lean, which comes after it and can be another text than in the draft.
	client.update('import Distill\n');
	check(2);
	const written = () => sent.filter((m) => m.params?.method === 'Distill.writeLean');
	assert.equal(written().length, 0, 'nothing was open');
	answer('Distill.inspect', { result: { ...draft, document: { p: 3 } } });
	answer('Distill.confirm', { result: { ...verdict, isLeanOpen: true, document: { p: 4 } } });
	assert.equal(told.at(-1)!.isDraft, undefined);
	assert.equal(told.at(-1)!.isVerified, true);
	assert.equal(told.at(-1)!.isLeanOpen, true);
	assert.deepEqual(written()[0].params.params, { draft: { p: 4 } });
	const inspection = { ...draft, ...verdict, lines: [{ line: 1 }] };
	answer('Distill.writeLean', { result: { ...inspection, document: { p: 30 } } });
	assert.equal(told.at(-1)!.lines.length, 1);
	assert.equal(told.at(-1)!.isVerified, true);
	assert.equal(told.at(-1)!.isLeanOpen, undefined);

	// If the Lean does not come, nobody knows whether each step can be said in it, and nothing is verified any more.
	client.update('import Distill\n\n\n\n\n');
	check(3);
	assert.deepEqual(
		(
			sent.findLast((m) => m.params?.method === 'Distill.inspect')!.params.params as {
				base: unknown;
			}
		).base,
		{ p: 30 }
	);
	answer('Distill.inspect', { result: { ...draft, document: { p: 31 } } });
	answer('Distill.confirm', { result: { ...verdict, isLeanOpen: true, document: { p: 32 } } });
	answer('Distill.writeLean', { error: { code: -32603, message: 'no' } });
	assert.equal(told.at(-1)!.isLeanOpen, true, 'it is asked once more');
	answer('Distill.writeLean', { error: { code: -32603, message: 'no' } });
	assert.equal(told.at(-1)!.isLeanOpen, undefined);
	assert.equal(told.at(-1)!.isVerified, false);

	// The Lean can take the verdict back: a step that cannot be said in Lean is not verified.
	client.update('import Distill\n\n\n\n\n\n-- unsaid');
	check(4);
	answer('Distill.inspect', { result: { ...draft, document: { p: 40 } } });
	answer('Distill.confirm', { result: { ...verdict, isLeanOpen: true, document: { p: 41 } } });
	assert.equal(told.at(-1)!.isVerified, true);
	answer('Distill.writeLean', {
		result: { ...draft, ...verdict, isVerified: false, document: { p: 42 } }
	});
	assert.equal(told.at(-1)!.isVerified, false);

	// The next edit stops the Lean for the text before it.
	client.update('import Distill\n\n\n\n\n\n');
	check(5);
	answer('Distill.inspect', { result: { ...draft, document: { p: 33 } } });
	answer('Distill.confirm', { result: { ...verdict, isLeanOpen: true, document: { p: 34 } } });
	client.update('import Distill\n\n\n\n\n\n\n');
	check(6);
	const late = written().at(-1)!.id;
	assert.equal(sent.findLast((m) => m.method === '$/cancelRequest')!.params.id, late);
	const toldBefore = told.length;
	receive({ id: late, error: { code: -32800, message: 'stopped' } });
	assert.equal(told.length, toldBefore);

	// A confirmation of a text that is gone says nothing.
	client.update('import Distill\n\n');
	check(7);
	answer('Distill.inspect', { result: { ...draft, document: { p: 5 } } });
	client.update('import Distill\n\n\n');
	const before = told.length;
	answer('Distill.confirm', { result: { ...verdict, document: { p: 6 } } });
	assert.equal(told.length, before);

	// Without an answer, nothing more comes, and nothing is verified.
	check(8);
	answer('Distill.inspect', { result: { ...draft, document: { p: 7 } } });
	answer('Distill.confirm', { error: { code: -32603, message: 'no' } });
	assert.equal(told.at(-1)!.isDraft, true, 'it is asked once more');
	answer('Distill.confirm', { error: { code: -32603, message: 'no' } });
	assert.equal(told.at(-1)!.isDraft, undefined);
	assert.equal(told.at(-1)!.isVerified, false);
	assert.match(told.at(-1)!.accounting!.unchecked[0].reason, /did not answer/);

	// The same text is checked twice, such as when its document is opened again. The first confirmation is stopped, and says nothing.
	client.update('import Distill -- again');
	check(9);
	answer('Distill.inspect', { result: { ...draft, document: { p: 20 } } });
	const first = sent.findLast((m) => m.params?.method === 'Distill.confirm')!.id;
	receive({
		method: '$/lean/fileProgress',
		params: { textDocument: { uri: 'file:///Scratch.lean', version: 9 }, processing: [{ kind: 1 }] }
	});
	const inspections = () => sent.filter((m) => m.params?.method === 'Distill.inspect').length;
	const askedBefore = inspections();
	client.update('import Distill -- again');
	assert.equal(inspections(), askedBefore + 1);
	answer('Distill.inspect', { result: { ...draft, document: { p: 21 } } });
	const count = sent.length;
	receive({ id: first, error: { code: -32800, message: 'stopped' } });
	assert.ok(!sent.slice(count).some((m) => m.params?.method === 'Distill.confirm'));
	answer('Distill.confirm', { result: { ...verdict, document: { p: 22 } } });
	assert.equal(told.at(-1)!.isVerified, true);

	// While somebody types, one confirmation is open at most, and nothing old is kept.
	for (let version = 10; version < 14; version++) {
		client.update('import Distill\n'.padEnd(20 + version, '\n'));
		check(version);
		answer('Distill.inspect', { result: { ...draft, document: { p: version } } });
	}
	const asked = sent.filter((m) => m.params?.method === 'Distill.confirm').map((m) => m.id);
	const stopped = sent.filter((m) => m.method === '$/cancelRequest').map((m) => m.params.id);
	assert.deepEqual(stopped.slice(-3), asked.slice(-4, -1));
	for (const id of asked.slice(-4, -1))
		receive({ id, error: { code: -32800, message: 'stopped' } });
	const released = sent
		.filter((m) => m.method === '$/lean/rpc/release')
		.flatMap((m) => m.params.refs);
	assert.deepEqual(released.slice(-3), [{ p: 10 }, { p: 11 }, { p: 12 }]);
	client.dispose();
});

test('Distill.inspect normalizes structured declarations, atoms, and rejects stale versions on rapid edits', async () => {
	const sent: { id?: number; method: string; params: Record<string, unknown> }[] = [];
	const inspections: unknown[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;

	const client = connectLean(socket, 'import Distill\nexample : True := by trivial', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: (doc, version) => inspections.push({ doc, version })
	});

	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));

	socket.onopen?.call(socket, new Event('open'));
	receive({ id: 0, result: {} });
	const rpcConnect = sent.find((m) => m.method === '$/lean/rpc/connect')!;
	receive({ id: rpcConnect.id, result: { sessionId: 'sess-1' } });

	// Version 1 finishes checking -> triggers Distill.inspect
	receive({
		method: '$/lean/fileProgress',
		params: { textDocument: { uri: 'file:///Scratch.lean', version: 1 }, processing: [] }
	});
	const inspectReqV1 = sent.find(
		(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.inspect'
	)!;
	assert.ok(inspectReqV1);

	// Rapid edit arrives BEFORE version 1's Distill.inspect response returns
	client.update('import Distill\nexample : 1 = 1 := by rfl');
	// Stale version 1 response arrives late -> MUST be ignored
	receive({
		id: inspectReqV1.id,
		result: { schemaVersion: 1, declarations: [], semanticTokens: [], lines: [] }
	});
	assert.equal(inspections.length, 0);

	// Version 2 finishes checking
	receive({
		method: '$/lean/fileProgress',
		params: { textDocument: { uri: 'file:///Scratch.lean', version: 2 }, processing: [] }
	});
	const inspectCalls = sent.filter(
		(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.inspect'
	);
	const inspectReqV2 = inspectCalls[inspectCalls.length - 1];
	receive({
		id: inspectReqV2.id,
		result: {
			schemaVersion: 1,
			declarations: [
				{
					id: 'decl:1',
					declName: '_example',
					role: 'Example',
					span: { startLine: 1, startChar: 0, endLine: 1, endChar: 25 },
					'statement?': [{ kind: 'math', text: '1 = 1' }],
					verification: {
						status: 'verified',
						statementVerified: true,
						proofVerified: true,
						hasSorry: false,
						hasGaps: false,
						skippedPasses: []
					},
					steps: [
						{
							id: 'step:1',
							kind: 'step',
							text: [
								{
									kind: 'atom',
									atom: { kind: 'tactic', title: 'rfl', 'leanName?': 'Lean.Parser.Tactic.rfl' },
									children: [{ kind: 'text', text: 'by reflexivity' }]
								}
							],
							leanSpans: [{ startLine: 1, startChar: 22, endLine: 1, endChar: 25 }],
							originRelation: 'direct',
							nodeIds: [0],
							'tactic?': 'rfl',
							children: [],
							hasExpansion: false
						}
					]
				}
			],
			semanticTokens: [
				{ line: 1, startChar: 22, length: 3, tokenType: 'tactic', 'leanName?': null }
			],
			lines: [{ line: 1, english: [{ kind: 'text', text: 'by reflexivity' }] }]
		}
	});

	assert.equal(inspections.length, 1);
	const got = inspections[0] as {
		doc: { declarations: { steps: { text: unknown[] }[] }[] };
		version: number;
	};
	assert.equal(got.version, 2);
	assert.equal(got.doc.declarations.length, 1);

	// On-demand resolveAtom caches within the same version and invalidates on edit
	const p1 = client.resolveAtom('theorem', 'Distill.subset_rfl', 'subset_rfl');
	const resolveReq = sent.find(
		(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.resolveAtom'
	)!;
	receive({
		id: resolveReq.id,
		result: {
			kind: 'theorem',
			title: 'subset_rfl',
			'leanName?': 'Distill.subset_rfl',
			'summary?': 'Every set is a subset of itself.'
		}
	});
	const r1 = await p1;
	assert.equal(r1?.summary, 'Every set is a subset of itself.');
	const countBeforeCache = sent.length;
	const r2 = await client.resolveAtom('theorem', 'Distill.subset_rfl', 'subset_rfl');
	assert.equal(r2?.summary, 'Every set is a subset of itself.');
	assert.equal(sent.length, countBeforeCache);

	client.dispose();
});

test('only quick fixes that change one place of the document are suggestions', () => {
	const range = { start: { line: 1, character: 2 }, end: { line: 1, character: 9 } };
	const fix = (uri: string, count = 1, kind = 'quickfix') => ({
		title: 'Since P, Q.',
		kind,
		edit: {
			documentChanges: [
				{ textDocument: { uri }, edits: Array(count).fill({ range, newText: 'Since P, Q.' }) }
			]
		}
	});
	assert.deepEqual(suggestionsFrom([fix('a')], 'a'), [
		{ title: 'Since P, Q.', range, newText: 'Since P, Q.' }
	]);
	assert.deepEqual(
		suggestionsFrom([null, fix('b'), fix('a', 2), fix('a', 1, 'refactor'), { title: 'x' }], 'a'),
		[]
	);
	assert.deepEqual(suggestionsFrom(null, 'a'), []);
});

test('another connection goes on with higher versions, and says what to try when it is lost', () => {
	const statuses: string[] = [];
	const versions: number[] = [];
	const sent: { method: string; params: { textDocument: { version: number } } }[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		onopen: null,
		onmessage: null,
		onclose: null,
		onerror: null,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;
	const client = connectLean(
		socket,
		'example : True := trivial',
		{
			noConnection: 'Try again.',
			onstatus: (status) => statuses.push(status),
			ondiagnostics: () => {}
		},
		8
	);
	socket.onopen?.call(socket, new Event('open'));
	socket.onmessage?.call(
		socket,
		new MessageEvent('message', { data: JSON.stringify({ id: 0, result: {} }) })
	);
	versions.push(client.version(), client.update('example : 1 = 1 := rfl'));
	assert.deepEqual(versions, [8, 9]);
	assert.equal(
		sent.find(({ method }) => method === 'textDocument/didOpen')?.params.textDocument.version,
		8
	);
	// Node has no CloseEvent.
	socket.onclose?.call(socket, { reason: '' } as CloseEvent);
	assert.equal(statuses.at(-1), 'Disconnected. Try again.');
	client.dispose();
});

test('whoever asks for the details of a step is told when Lean has not answered, which is not the same as none', async () => {
	const { client, socket, sent, receive, open } = setup({ oninspection: () => {} });
	const answer = (method: string, body: object) =>
		receive({ id: sent.findLast((m) => m.method === method)!.id, ...body });
	open();
	const textDocument = { uri: 'file:///Scratch.lean', version: 1 };
	receive({ method: '$/lean/fileProgress', params: { textDocument, processing: [] } });
	answer('$/lean/rpc/connect', { result: { sessionId: '1' } });
	const expired = client.expandStep('t', 's0');
	answer('$/lean/rpc/call', { error: { code: -32900, message: 'expired' } });
	assert.equal(await expired, null);
	answer('$/lean/rpc/connect', { result: { sessionId: '2' } });
	const again = client.expandStep('t', 's0');
	answer('$/lean/rpc/call', { result: [] });
	assert.deepEqual(await again, []);
	const lost = client.expandStep('t', 's1');
	socket.onclose?.call(socket, { reason: '' } as CloseEvent);
	assert.equal(await lost, null);
	client.dispose();
});

test('a session for Code view that has expired is opened again by the next question', async () => {
	const sent: { id?: number; method: string; params?: { uri?: string; method?: string } }[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;
	const client = connectLean(socket, 'import Distill', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: () => {}
	});
	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));
	const settle = () => new Promise((resolve) => setTimeout(resolve, 5));
	const answer = async (method: string, body: object) => {
		await settle();
		const { id } = sent.findLast((m) => m.method === method)!;
		receive({ id, ...body });
		await settle();
	};
	socket.onopen?.call(socket, new Event('open'));
	receive({ id: 0, result: {} });
	const text = 'example : True := trivial';
	client.verifyLeanView(text);
	const textDocument = { uri: 'file:///LeanView.lean', version: 1 };
	receive({ method: '$/lean/fileProgress', params: { textDocument, processing: [] } });
	await answer('$/lean/rpc/connect', { result: { sessionId: '1' } });
	await answer('$/lean/rpc/call', { result: { declarations: [] } });
	const connects = () => sent.filter((m) => m.method === '$/lean/rpc/connect').length;
	const before = connects();
	const asked = client.goalInLeanView(text, 0, 5);
	await answer('$/lean/rpc/call', { error: { code: -32900, message: 'expired' } });
	assert.equal(connects(), before + 1);
	await answer('$/lean/rpc/connect', { result: { sessionId: '2' } });
	await answer('$/lean/rpc/call', { result: { found: true } });
	assert.equal((await asked)?.found, true);
	// Lean has another text, so nothing is asked.
	const calls = sent.length;
	assert.equal(await client.goalInLeanView('example : 1 = 1 := rfl', 0, 5), null);
	assert.equal(sent.length, calls);
	client.dispose();
});

test('when the check of Code view has failed, asking for it again says so', () => {
	const sent: { id?: number; method: string }[] = [];
	const states: string[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;
	const client = connectLean(socket, 'import Distill', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: () => {},
		onleanviewstatus: (status) => states.push(status)
	});
	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));
	socket.onopen?.call(socket, new Event('open'));
	receive({ id: 0, result: {} });
	const fail = () => {
		const { id } = sent.findLast(({ method }) => method === '$/lean/rpc/connect')!;
		receive({ id, error: { code: -1, message: 'no' } });
	};
	fail();
	client.verifyLeanView('example : True := trivial');
	const textDocument = { uri: 'file:///LeanView.lean', version: 1 };
	receive({ method: '$/lean/fileProgress', params: { textDocument, processing: [] } });
	fail();
	assert.equal(states.at(-1), 'idle');
	// The author changes the text and takes that back.
	client.verifyLeanView('example : True := trivial');
	fail();
	assert.equal(states.at(-1), 'idle');
	assert.equal(sent.filter(({ method }) => method === '$/lean/rpc/connect').length, 3);
	receive({ method: '$/lean/fileProgress', params: { textDocument, processing: [{ kind: 1 }] } });
	assert.equal(states.at(-1), 'checking');
	// A program in it has ended Lean.
	receive({ method: '$/lean/fileProgress', params: { textDocument, processing: [{ kind: 2 }] } });
	assert.equal(states.at(-1), 'idle');
	client.dispose();
});
