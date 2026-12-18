import assert from 'node:assert/strict';
import { test } from 'node:test';
import { connectLean, normalizeStep, type AuthoredOverlay, type Diagnostic } from './client.ts';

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
	// When no authoredOverlays are set, params is {} (exact /app/levels wire format)
	assert.deepEqual(inspectReqV1.params.params, {});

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

test('normalizeStep defaults schema-v2 fields cleanly on v1 payloads and normalizes explicit v2 fields', () => {
	const v1 = normalizeStep({
		id: 'step:v1',
		kind: 'step',
		text: [{ kind: 'text', text: 'By reflexivity.' }],
		leanSpans: [{ startLine: 3, startChar: 2, endLine: 3, endChar: 5 }],
		originRelation: 'direct',
		nodeIds: [1],
		children: [],
		hasExpansion: false
	});
	assert.equal(v1.origin, 'generated');
	assert.equal(v1.authoredNodeId, null);
	assert.equal(v1.correspondenceStatus, null);
	assert.deepEqual(v1.spanAtoms, []);

	const v2 = normalizeStep({
		id: 'step:v2',
		kind: 'step',
		text: [{ kind: 'text', text: 'Unfold subset.' }],
		leanSpans: [{ startLine: 4, startChar: 2, endLine: 4, endChar: 10 }],
		originRelation: 'direct',
		nodeIds: [2],
		children: [
			{
				id: 'step:child',
				kind: 'step',
				text: [{ kind: 'text', text: 'Take $x \\in A$.' }],
				leanSpans: [{ startLine: 4, startChar: 2, endLine: 4, endChar: 10 }],
				originRelation: 'direct',
				nodeIds: [3],
				children: [],
				hasExpansion: false
			}
		],
		hasExpansion: true,
		origin: 'authored',
		authoredNodeId: 'step_42',
		correspondenceStatus: 'unverified_reword',
		spanAtoms: [
			{
				triggers: ['subset', '⊆'],
				atom: {
					kind: 'definition',
					title: 'Subset',
					'leanName?': 'Distill.Subset',
					'summary?': 'Elementwise inclusion.'
				}
			}
		]
	});
	assert.equal(v2.origin, 'authored');
	assert.equal(v2.authoredNodeId, 'step_42');
	assert.equal(v2.correspondenceStatus, 'unverified_reword');
	assert.equal(v2.spanAtoms?.length, 1);
	assert.deepEqual(v2.spanAtoms?.[0].triggers, ['subset', '⊆']);
	assert.equal(v2.spanAtoms?.[0].atom.leanName, 'Distill.Subset');
	assert.equal(v2.spanAtoms?.[0].atom.summary, 'Elementwise inclusion.');
	assert.equal(v2.children[0].origin, 'generated');
	assert.equal(v2.children[0].authoredNodeId, null);
});

test('setAuthoredOverlays triggers fresh Distill.inspect and forwards authoredOverlays on inspect and expandStep when non-empty', async () => {
	const sent: { id?: number; method: string; params: Record<string, unknown> }[] = [];
	const socket = {
		readyState: WebSocket.OPEN,
		send: (data: string) => sent.push(JSON.parse(data)),
		close: () => {}
	} as unknown as WebSocket;

	const client = connectLean(socket, 'import Distill\ntheorem t : True := by\n  trivial', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: () => {}
	});

	const receive = (message: unknown) =>
		socket.onmessage?.call(socket, new MessageEvent('message', { data: JSON.stringify(message) }));

	try {
		socket.onopen?.call(socket, new Event('open'));
		receive({ id: 0, result: {} });
		const rpcConnect = sent.find((m) => m.method === '$/lean/rpc/connect')!;
		receive({ id: rpcConnect.id, result: { sessionId: 'sess-v2' } });

		// Initial check finishes with empty overlays -> params should be {}
		receive({
			method: '$/lean/fileProgress',
			params: { textDocument: { uri: 'file:///Scratch.lean', version: 1 }, processing: [] }
		});
		const inspect1 = sent.filter(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.inspect'
		);
		assert.equal(inspect1.length, 1);
		assert.deepEqual(inspect1[0].params.params, {});

		// expandStep with empty overlays omits authoredOverlays
		const expEmptyPromise = client.expandStep('t', 'step:1');
		const expCall1 = sent.find(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.expandStep'
		)!;
		assert.deepEqual(expCall1.params.params, { decl: 't', stepId: 'step:1' });
		receive({ id: expCall1.id, result: [] });
		await expEmptyPromise;

		// Updating authoredOverlays triggers a fresh Distill.inspect with authoredOverlays payload
		const overlays: AuthoredOverlay[] = [
			{
				nodeId: 'step_1',
				leanStartLine: 2,
				leanEndLine: 2,
				authoredText: 'This holds immediately.',
				correspondence: 'verified'
			}
		];
		client.setAuthoredOverlays(overlays);
		const inspectAfterOverlay = sent.filter(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.inspect'
		);
		assert.equal(inspectAfterOverlay.length, 2);
		assert.deepEqual(inspectAfterOverlay[1].params.params, { authoredOverlays: overlays });

		// Identical overlay update is deduplicated (no extra inspect RPC)
		client.setAuthoredOverlays([{ ...overlays[0] }]);
		const inspectDedup = sent.filter(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.inspect'
		);
		assert.equal(inspectDedup.length, 2);

		// expandStep now forwards authoredOverlays as well
		const expWithOverlayPromise = client.expandStep('t', 'step:1');
		const expCalls = sent.filter(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.expandStep'
		);
		assert.equal(expCalls.length, 2);
		assert.deepEqual(expCalls[1].params.params, {
			decl: 't',
			stepId: 'step:1',
			authoredOverlays: overlays
		});
		receive({ id: expCalls[1].id, result: [] });
		await expWithOverlayPromise;
	} finally {
		client.dispose();
	}
});

test('applyEnglishStep sends Lean Option keys (including nodeId?, documentRevision?) and normalizes provenance & ambiguity', async () => {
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
	try {
		socket.onopen?.call(socket, new Event('open'));
		receive({ id: 0, result: {} });
		const rpcConnect = sent.find((m) => m.method === '$/lean/rpc/connect');
		assert.ok(rpcConnect?.id);
		receive({ id: rpcConnect.id, result: { sessionId: '42' } });
		assert.equal(client.isConnected(), true);

		const applyPromise = client.applyEnglishStep({
			english: 'By definition.',
			line: 1,
			endLine: 3,
			character: 2,
			mode: 'replace',
			selectedCandidateId: 'def-subset',
			nodeId: 'step_7',
			documentRevision: 12
		});
		const rpcCall = sent.find(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.applyEnglishStep'
		);
		assert.ok(rpcCall?.id);
		const rpcParams = rpcCall.params.params as Record<string, unknown>;
		assert.equal(rpcParams.endLine, 3);
		assert.equal(rpcParams.selectedCandidateId, 'def-subset');
		assert.equal(rpcParams.nodeId, 0);
		assert.equal(rpcParams.stepNodeId, 'step_7');
		assert.equal(rpcParams.documentRevision, 12);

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
				'leanSnippet?': 'intro x hx',
				'updatedLean?': 'theorem t : True := by\n  intro x hx',
				conflicts: [],
				'provenance?': {
					nodeId: 'step_7',
					documentRevision: 12,
					authoredSpanStart: 0,
					authoredSpanEnd: 14,
					parsedKind: 'step',
					leanStartLine: 1,
					leanEndLine: 1,
					verified: true,
					status: 'verified'
				},
				'ambiguity?': 'Multiple referents for "it".'
			}
		});
		const res = await applyPromise;
		assert.equal(res?.updatedLean, 'theorem t : True := by\n  intro x hx');
		assert.equal(res?.intent.elaboration.kind, 'elaborated');
		assert.equal(res?.nodeId, 'step_7');
		assert.equal(res?.documentRevision, 12);
		assert.equal(res?.provenance?.verified, true);
		assert.equal(res?.ambiguity, 'Multiple referents for "it".');
	} finally {
		client.dispose();
	}
});

test('composeEnglishDecl forwards all optional contract fields, maps passage to note, and normalizes response', async () => {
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
	const client = connectLean(socket, 'import Distill\n', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: () => {}
	});
	try {
		socket.onopen?.call(socket, new Event('open'));
		receive({ id: 0, result: {} });
		const rpcConnect = sent.find((m) => m.method === '$/lean/rpc/connect')!;
		receive({ id: rpcConnect.id, result: { sessionId: '99' } });

		const p1 = client.composeEnglishDecl({
			kind: 'definition',
			name: 'Disjoint',
			statement: 'Two sets A and B are disjoint if A ∩ B ⊆ ∅.',
			params: '(A B : Set α)',
			body: 'A ∩ B ⊆ ∅',
			isProp: true,
			documentRevision: 4,
			nodeId: 'decl_2'
		});
		const call1 = sent.find(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.composeEnglishDecl'
		)!;
		const params1 = call1.params.params as Record<string, unknown>;
		assert.equal(params1.kind, 'definition');
		assert.equal(params1.params, '(A B : Set α)');
		assert.equal(params1.body, 'A ∩ B ⊆ ∅');
		assert.equal(params1.isProp, true);
		assert.equal(params1.documentRevision, 4);
		assert.equal(params1.nodeId, 'decl_2');

		receive({
			id: call1.id,
			result: {
				leanCode: 'def Disjoint {α : Type} (A B : Set α) : Prop :=\n  A ∩ B ⊆ ∅',
				'leanName?': 'Disjoint',
				'parsedFormula?': 'A ∩ B ⊆ ∅',
				'nodeId?': 'decl_2',
				'documentRevision?': 4
			}
		});
		const res1 = await p1;
		assert.equal(res1?.leanName, 'Disjoint');
		assert.equal(res1?.parsedFormula, 'A ∩ B ⊆ ∅');
		assert.equal(res1?.nodeId, 'decl_2');
		assert.equal(res1?.documentRevision, 4);

		const p2 = client.composeEnglishDecl({
			kind: 'passage',
			name: '',
			statement: 'Introductory exposition.'
		});
		const calls = sent.filter(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.composeEnglishDecl'
		);
		const call2 = calls[calls.length - 1];
		assert.equal((call2.params.params as Record<string, unknown>).kind, 'note');
		receive({ id: call2.id, result: { leanCode: '/-!\nIntroductory exposition.\n-/' } });
		const res2 = await p2;
		assert.match(res2?.leanCode ?? '', /Introductory exposition/);
	} finally {
		client.dispose();
	}
});

test('applyEnglishStep normalizes rawError? / rawError, omits legacy detailSteps, and preserves verbatim English tactics', async () => {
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
	const client = connectLean(socket, 'theorem t (A B : Set Nat) : A ⊆ B := by\n  sorry', {
		onstatus: () => {},
		ondiagnostics: () => {},
		oninspection: () => {}
	});
	try {
		socket.onopen?.call(socket, new Event('open'));
		receive({ id: 0, result: {} });
		const rpcConnect = sent.find((m) => m.method === '$/lean/rpc/connect')!;
		receive({ id: rpcConnect.id, result: { sessionId: '77' } });

		// 1. Lean Option key `rawError?` on a rejected step
		const p1 = client.applyEnglishStep({ english: 'Therefore x ∈ B', line: 1, character: 2 });
		const call1 = sent.filter(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.applyEnglishStep'
		).at(-1)!;
		receive({
			id: call1.id,
			result: {
				intent: {
					nodeId: { id: 1 },
					surface: 'Therefore x ∈ B',
					candidates: [],
					elaboration: { kind: 'rejected', diagnostics: ['Could not verify x ∈ B from the current hypotheses.'] },
					status: {
						origin: 'userAuthored',
						interpretation: 'confirmed',
						verification: 'error',
						correspondence: 'unknown'
					}
				},
				conflicts: [
					{
						kind: 'verification',
						message: 'Could not verify x ∈ B from the current hypotheses.',
						resolutions: []
					}
				],
				needsPermission: true,
				'permissionPrompt?': 'Could not verify x ∈ B from the current hypotheses.',
				'rawError?': 'type mismatch\n  hx\nhas type\n  x ∈ A\nbut is expected to have type\n  x ∈ B'
			}
		});
		const res1 = await p1;
		assert.equal(
			res1?.rawError,
			'type mismatch\n  hx\nhas type\n  x ∈ A\nbut is expected to have type\n  x ∈ B'
		);
		assert.equal('detailSteps' in (res1 as Record<string, unknown>), false);

		// 2. Plain `rawError` key
		const p2 = client.applyEnglishStep({ english: 'Assume Q', line: 1, character: 2 });
		const call2 = sent.filter(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.applyEnglishStep'
		).at(-1)!;
		receive({
			id: call2.id,
			result: {
				intent: {
					nodeId: { id: 2 },
					surface: 'Assume Q',
					candidates: [],
					elaboration: { kind: 'rejected', diagnostics: ['Nothing to assume here.'] },
					status: {
						origin: 'userAuthored',
						interpretation: 'confirmed',
						verification: 'error',
						correspondence: 'unknown'
					}
				},
				conflicts: [],
				needsPermission: false,
				rawError: 'tactic failed: goal is not an implication'
			}
		});
		const res2 = await p2;
		assert.equal(res2?.rawError, 'tactic failed: goal is not an implication');

		// 3. Absent or blank rawError normalizes to null, and verbatim English tactic is preserved
		const p3 = client.applyEnglishStep({ english: 'Let x ∈ A', line: 1, character: 2 });
		const call3 = sent.filter(
			(m) => m.method === '$/lean/rpc/call' && m.params.method === 'Distill.applyEnglishStep'
		).at(-1)!;
		receive({
			id: call3.id,
			result: {
				intent: {
					nodeId: { id: 3 },
					surface: 'Let x ∈ A',
					candidates: [],
					elaboration: { kind: 'elaborated', leanCode: 'Let x ∈ A' },
					status: {
						origin: 'userAuthored',
						interpretation: 'confirmed',
						verification: 'verified',
						correspondence: 'verified'
					}
				},
				'leanSnippet?': 'Let x ∈ A',
				'updatedLean?': 'theorem t (A B : Set Nat) : A ⊆ B := by\n  Let x ∈ A',
				conflicts: [],
				'rawError?': '   '
			}
		});
		const res3 = await p3;
		assert.equal(res3?.rawError, null);
		assert.equal(res3?.leanSnippet, 'Let x ∈ A');
		assert.equal(res3?.updatedLean, 'theorem t (A B : Set Nat) : A ⊆ B := by\n  Let x ∈ A');
	} finally {
		client.dispose();
	}
});
