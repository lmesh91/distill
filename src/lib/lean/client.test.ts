import assert from 'node:assert/strict';
import { test } from 'node:test';
import { connectLean, type Diagnostic } from './client.ts';

function setup() {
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
		ondiagnostics: (items) => diagnostics.push(items)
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

test('applyEnglishStep sends non-?-suffixed Option keys and normalizes responses', async () => {
	const sent: { id?: number; method: string; params: Record<string, unknown> }[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		onopen: null,
		onmessage: null,
		onclose: null,
		onerror: null,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;
	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));
	const client = connectLean(socket, 'theorem t : True := by\n  sorry', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: () => {}
	});
	socket.onopen?.call(socket, new Event('open'));
	receive({ id: 0, result: {} });
	const rpcConnect = sent.find((m) => m.method === '$/lean/rpc/connect');
	assert.ok(rpcConnect?.id);
	receive({ id: rpcConnect.id, result: { sessionId: '42' } });

	const applyPromise = client.applyEnglishStep({
		english: 'By definition.',
		line: 1,
		endLine: 3,
		character: 2,
		mode: 'replace',
		selectedCandidateId: 'def-subset'
	});
	const rpcCall = sent.find(
		(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.applyEnglishStep'
	);
	assert.ok(rpcCall?.id);
	const rpcParams = rpcCall.params.params as Record<string, unknown>;
	assert.equal(rpcParams.endLine, 3);
	assert.equal(rpcParams.selectedCandidateId, 'def-subset');
	assert.equal('endLine?' in rpcParams, false);
	assert.equal('selectedCandidateId?' in rpcParams, false);

	receive({
		id: rpcCall.id,
		result: {
			intent: {
				nodeId: { id: 0 },
				surface: 'By definition.',
				candidates: [],
				elaboration: { kind: 'elaborated', leanCode: 'intro x hx' },
				status: {
					origin: 'userAuthored',
					interpretation: 'confirmed',
					verification: 'unverified',
					correspondence: 'verified'
				}
			},
			leanSnippet: 'intro x hx',
			updatedLean: 'theorem t : True := by\n  intro x hx',
			conflicts: []
		}
	});
	const res = await applyPromise;
	assert.equal(res?.updatedLean, 'theorem t : True := by\n  intro x hx');
	assert.equal(res?.intent.elaboration.kind, 'elaborated');
	client.dispose();
});
