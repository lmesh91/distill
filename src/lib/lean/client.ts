import { setActiveNotations, setActiveMathSpans, type NotationEntry, type MathSpan } from '$lib/editor/notationRegistry';
export type { NotationEntry, MathSpan };

export type Diagnostic = {
	severity: number;
	message: string;
	range: {
		start: { line: number; character: number };
		end?: { line: number; character: number };
	};
};

export type AtomKind = 'definition' | 'theorem' | 'tactic' | 'hypothesis' | 'variable';

export type AtomInfo = {
	kind: AtomKind;
	title: string;
	leanName?: string | null;
	summary?: string | null;
	leanSignature?: string | null;
	module?: string | null;
	sourceLine?: number | null;
	doc?: string | null;
};

/** A piece of translated text: words, a LaTeX formula, Lean code, or an interactive atom. */
export type TextPart =
	| { kind: 'text' | 'math' | 'code'; text: string }
	| { kind: 'atom'; atom: AtomInfo; children: TextPart[] };

export type LineTranslation = { line: number; english: TextPart[] };

export type RpcSpan = {
	startLine: number;
	startChar: number;
	endLine: number;
	endChar: number;
};

export type VerificationStatus = 'verified' | 'partial' | 'unverified' | 'error';

export type VerificationSummary = {
	status: VerificationStatus;
	statementVerified: boolean;
	proofVerified: boolean;
	hasSorry: boolean;
	hasGaps: boolean;
	skippedPasses: string[];
};

export type StepSourceMode = 'lean' | 'english' | 'mixed';

export type LeanViewStatus = 'idle' | 'checking' | 'verified' | 'error';

export type ImplicitDetail = {
	kind: string;
	summary: string;
	leanTactic: string;
};

export type InteractiveStep = {
	id: string;
	anchorHash?: string;
	kind: string;
	text: TextPart[];
	leanSpans: RpcSpan[];
	originRelation: string;
	nodeIds: number[];
	nestingDepth?: number;
	tactic?: string | null;
	sourceMode?: StepSourceMode;
	englishSource?: string | null;
	leanSource?: string | null;
	implicitDetails: ImplicitDetail[];
	children: InteractiveStep[];
	hasExpansion: boolean;
};

export type ConvertStepResult = {
	ok: boolean;
	span?: RpcSpan | null;
	replacement?: string | null;
	reason?: string | null;
};

export type InteractiveDecl = {
	id: string;
	declName: string;
	title?: string | null;
	role: string;
	span: RpcSpan;
	headerSpan?: RpcSpan | null;
	bodySpan?: RpcSpan | null;
	headerOrigin?: StepSourceMode;
	isTermProof?: boolean;
	statement?: TextPart[] | null;
	englishHeader?: string | null;
	leanHeader?: string | null;
	attachedNotations?: NotationEntry[];
	verification: VerificationSummary;
	steps: InteractiveStep[];
};

export type SemanticToken = {
	line: number;
	startChar: number;
	length: number;
	tokenType: string;
	leanName?: string | null;
};

export type DocumentInspection = {
	schemaVersion: number;
	declarations: InteractiveDecl[];
	semanticTokens: SemanticToken[];
	lines: LineTranslation[];
	notations?: NotationEntry[];
	mathSpans?: MathSpan[];
};

export type HypContext = {
	name: string;
	leanType: string;
	english: TextPart[];
	isProp: boolean;
	value?: string | null;
};

export type EnglishContextItem = {
	id: string;
	text: TextPart[];
	isProp: boolean;
	leanNames: string[];
};

export type GoalContext = {
	tag: string;
	hypotheses: HypContext[];
	englishItems: EnglishContextItem[];
	targetLean: string;
	targetEnglish: TextPart[];
	englishSummary: TextPart[];
};

export type GoalAtResult = {
	found: boolean;
	line: number;
	character: number;
	tactic?: string | null;
	goalsBefore: GoalContext[];
	goalsAfter: GoalContext[];
};

type Callbacks = {
	onstatus: (status: string) => void;
	ondiagnostics: (diagnostics: Diagnostic[]) => void;
	/** Legacy flat line translation (`null` when Lean could not translate). */
	ontranslation?: (lines: LineTranslation[] | null) => void;
	/** Structured, versioned document inspection (`Distill.inspect`). */
	oninspection?: (inspection: DocumentInspection | null, version: number) => void;
	/** Independent verification status for the generated Lean view (`file:///LeanView.lean`). */
	onleanviewstatus?: (status: LeanViewStatus) => void;
	/** Independent diagnostics for the generated Lean view (`file:///LeanView.lean`). */
	onleanviewdiagnostics?: (diagnostics: Diagnostic[]) => void;
};

// Lean drops RPC sessions that receive no keep-alive for 30 seconds.
const keepAliveMs = 10_000;
const rpcNeedsReconnect = -32900;

/** Normalize Lean's `?`-suffixed JSON fields (`leanName?`, `statement?`, `tactic?`, etc.). */
function normalizeAtom(raw: Record<string, unknown>): AtomInfo {
	return {
		kind: raw.kind as AtomKind,
		title: String(raw.title ?? ''),
		leanName: (raw['leanName?'] ?? raw.leanName ?? null) as string | null,
		summary: (raw['summary?'] ?? raw.summary ?? null) as string | null,
		leanSignature: (raw['leanSignature?'] ?? raw.leanSignature ?? null) as string | null,
		module: (raw['module?'] ?? raw.module ?? null) as string | null,
		sourceLine: (raw['sourceLine?'] ?? raw.sourceLine ?? null) as number | null,
		doc: (raw['doc?'] ?? raw.doc ?? null) as string | null
	};
}

function normalizeTextParts(parts: unknown): TextPart[] {
	if (!Array.isArray(parts)) return [];
	return parts.map((p) => {
		const obj = p as Record<string, unknown>;
		if (obj.kind === 'atom') {
			return {
				kind: 'atom',
				atom: normalizeAtom((obj.atom ?? {}) as Record<string, unknown>),
				children: normalizeTextParts(obj.children)
			};
		}
		return {
			kind: obj.kind as 'text' | 'math' | 'code',
			text: String(obj.text ?? '')
		};
	});
}

function normalizeStep(raw: Record<string, unknown>): InteractiveStep {
	return {
		id: String(raw.id ?? ''),
		anchorHash: typeof raw.anchorHash === 'string' ? raw.anchorHash : undefined,
		kind: String(raw.kind ?? ''),
		text: normalizeTextParts(raw.text),
		leanSpans: Array.isArray(raw.leanSpans) ? (raw.leanSpans as RpcSpan[]) : [],
		originRelation: String(raw.originRelation ?? 'direct'),
		nodeIds: Array.isArray(raw.nodeIds) ? (raw.nodeIds as number[]) : [],
		nestingDepth: typeof raw.nestingDepth === 'number' ? raw.nestingDepth : 0,
		tactic: (raw['tactic?'] ?? raw.tactic ?? null) as string | null,
		sourceMode: (raw.sourceMode as StepSourceMode | undefined) ?? 'lean',
		englishSource: (raw['englishSource?'] ?? raw.englishSource ?? null) as string | null,
		leanSource: (raw['leanSource?'] ?? raw.leanSource ?? null) as string | null,
		implicitDetails: Array.isArray(raw.implicitDetails)
			? raw.implicitDetails.map((d) => {
					const obj = d as Record<string, unknown>;
					return {
						kind: String(obj.kind ?? 'implicit'),
						summary: String(obj.summary ?? ''),
						leanTactic: String(obj.leanTactic ?? '')
					};
				})
			: [],
		children: Array.isArray(raw.children)
			? raw.children.map((c) => normalizeStep(c as Record<string, unknown>))
			: [],
		hasExpansion: Boolean(raw.hasExpansion)
	};
}

function normalizeInspection(raw: Record<string, unknown>): DocumentInspection {
	const declarations = Array.isArray(raw.declarations)
		? raw.declarations.map((d) => {
				const obj = d as Record<string, unknown>;
				const rawStmt = obj['statement?'] ?? obj.statement ?? null;
				return {
					id: String(obj.id ?? ''),
					declName: String(obj.declName ?? ''),
					title: (obj['title?'] ?? obj.title ?? null) as string | null,
					role: String(obj.role ?? 'Theorem'),
					span: obj.span as RpcSpan,
					headerSpan: (obj['headerSpan?'] ?? obj.headerSpan ?? null) as RpcSpan | null,
					bodySpan: (obj['bodySpan?'] ?? obj.bodySpan ?? null) as RpcSpan | null,
					headerOrigin: (obj.headerOrigin as StepSourceMode | undefined) ?? 'lean',
					isTermProof: Boolean(obj.isTermProof),
					statement: rawStmt ? normalizeTextParts(rawStmt) : null,
					englishHeader: (obj['englishHeader?'] ?? obj.englishHeader ?? null) as string | null,
					leanHeader: (obj['leanHeader?'] ?? obj.leanHeader ?? null) as string | null,
					verification: obj.verification as VerificationSummary,
					steps: Array.isArray(obj.steps)
						? obj.steps.map((s) => normalizeStep(s as Record<string, unknown>))
						: []
				};
			})
		: [];
	const semanticTokens = Array.isArray(raw.semanticTokens)
		? raw.semanticTokens.map((t) => {
				const obj = t as Record<string, unknown>;
				return {
					line: Number(obj.line ?? 0),
					startChar: Number(obj.startChar ?? 0),
					length: Number(obj.length ?? 0),
					tokenType: String(obj.tokenType ?? ''),
					leanName: (obj['leanName?'] ?? obj.leanName ?? null) as string | null
				};
			})
		: [];
	const lines = Array.isArray(raw.lines)
		? raw.lines.map((l) => {
				const obj = l as Record<string, unknown>;
				return {
					line: Number(obj.line ?? 0),
					english: normalizeTextParts(obj.english)
				};
			})
		: [];
	const notations: NotationEntry[] = Array.isArray(raw.notations)
		? raw.notations.map((n) => {
				const obj = n as Record<string, unknown>;
				return {
					declName: String(obj.declName ?? ''),
					symbol: String(obj.symbol ?? ''),
					latex: String(obj.latex ?? ''),
					fixity: String(obj.fixity ?? 'infix'),
					precedence: Number(obj.precedence ?? 65),
					headConst: (obj['headConst?'] ?? obj.headConst ?? null) as string | null,
					isTemplate: Boolean(obj.isTemplate)
				};
			})
		: [];
	const mathSpans: MathSpan[] = Array.isArray(raw.mathSpans)
		? raw.mathSpans.map((m) => {
				const obj = m as Record<string, unknown>;
				return {
					startLine: Number(obj.startLine ?? 0),
					startCol: Number(obj.startCol ?? 0),
					endLine: Number(obj.endLine ?? 0),
					endCol: Number(obj.endCol ?? 0),
					raw: String(obj.raw ?? ''),
					latex: String(obj.latex ?? '')
				};
			})
		: [];
	if (notations.length > 0) setActiveNotations(notations);
	setActiveMathSpans(mathSpans);
	return {
		schemaVersion: Number(raw.schemaVersion ?? 1),
		declarations,
		semanticTokens,
		lines,
		notations,
		mathSpans
	};
}

function normalizeGoalContext(raw: Record<string, unknown>): GoalContext {
	const hypotheses = Array.isArray(raw.hypotheses)
		? raw.hypotheses.map((h) => {
				const obj = h as Record<string, unknown>;
				return {
					name: String(obj.name ?? ''),
					leanType: String(obj.leanType ?? ''),
					english: normalizeTextParts(obj.english),
					isProp: Boolean(obj.isProp),
					value: (obj['value?'] ?? obj.value ?? null) as string | null
				};
			})
		: [];
	const englishItems: EnglishContextItem[] = Array.isArray(raw.englishItems)
		? raw.englishItems.map((item, idx) => {
				const obj = item as Record<string, unknown>;
				return {
					id: String(obj.id ?? `item-${idx}`),
					text: normalizeTextParts(obj.text),
					isProp: Boolean(obj.isProp),
					leanNames: Array.isArray(obj.leanNames) ? obj.leanNames.map(String) : []
				};
			})
		: [];
	return {
		tag: String(raw.tag ?? ''),
		hypotheses,
		englishItems,
		targetLean: String(raw.targetLean ?? ''),
		targetEnglish: normalizeTextParts(raw.targetEnglish),
		englishSummary: normalizeTextParts(raw.englishSummary)
	};
}

function normalizeGoalAt(raw: Record<string, unknown>): GoalAtResult {
	return {
		found: Boolean(raw.found),
		line: Number(raw.line ?? 0),
		character: Number(raw.character ?? 0),
		tactic: (raw['tactic?'] ?? raw.tactic ?? null) as string | null,
		goalsBefore: Array.isArray(raw.goalsBefore)
			? raw.goalsBefore.map((g) => normalizeGoalContext(g as Record<string, unknown>))
			: [],
		goalsAfter: Array.isArray(raw.goalsAfter)
			? raw.goalsAfter.map((g) => normalizeGoalContext(g as Record<string, unknown>))
			: []
	};
}

// Each editor has its own relay connection and therefore its own Lean document.
export function connectLean(socket: WebSocket, initialCode: string, callbacks: Callbacks) {
	const uri = 'file:///Scratch.lean';
	const leanViewUri = 'file:///LeanView.lean';
	let code = initialCode;
	let version = 1;
	let opened = false;
	let disposed = false;
	let nextId = 1;
	// Independent background verification state for the generated Lean view
	let leanViewCode: string | null = null;
	let leanViewVersion = 0;
	let leanViewOpened = false;
	let leanViewDiags: Diagnostic[] = [];
	let pendingLeanViewText: string | null = null;

	// Lean sends session ids as strings because they don't fit in a JavaScript number.
	let sessionId: string | undefined;
	let keepAlive: ReturnType<typeof setInterval> | undefined;
	let checkedVersion = 0;
	const pending = new Map<
		number,
		(message: { result?: unknown; error?: { code: number; message: string } }) => void
	>();
	const atomCache = new Map<string, AtomInfo>();
	const expansionCache = new Map<string, InteractiveStep[]>();

	const needsRpc = Boolean(callbacks.ontranslation || callbacks.oninspection);

	function send(method: string, params: unknown, id?: number) {
		if (socket.readyState === WebSocket.OPEN) {
			socket.send(JSON.stringify({ jsonrpc: '2.0', id, method, params }));
		}
	}

	function request(method: string, params: unknown, onresponse: Parameters<typeof pending.set>[1]) {
		const id = nextId++;
		pending.set(id, onresponse);
		send(method, params, id);
	}

	function stopKeepAlive() {
		clearInterval(keepAlive);
		keepAlive = undefined;
		sessionId = undefined;
	}

	function sendLeanViewCheck(nextLeanText: string) {
		if (disposed || !opened || socket.readyState !== WebSocket.OPEN) {
			pendingLeanViewText = nextLeanText;
			return;
		}
		if (leanViewOpened && leanViewCode === nextLeanText) return;
		leanViewCode = nextLeanText;
		leanViewDiags = [];
		callbacks.onleanviewdiagnostics?.([]);
		callbacks.onleanviewstatus?.('checking');
		if (!leanViewOpened) {
			leanViewOpened = true;
			leanViewVersion = 1;
			send('textDocument/didOpen', {
				textDocument: {
					uri: leanViewUri,
					languageId: 'lean4',
					version: leanViewVersion,
					text: leanViewCode
				}
			});
		} else {
			send('textDocument/didChange', {
				textDocument: { uri: leanViewUri, version: ++leanViewVersion },
				contentChanges: [{ text: leanViewCode }]
			});
		}
	}

	function rpcCall<T>(method: string, params: unknown): Promise<T | null> {
		return new Promise((resolve) => {
			if (disposed || !sessionId || socket.readyState !== WebSocket.OPEN) {
				resolve(null);
				return;
			}
			const requestedVersion = version;
			request(
				'$/lean/rpc/call',
				{
					textDocument: { uri },
					position: { line: 0, character: 0 },
					sessionId,
					method,
					params
				},
				({ result, error }) => {
					if (disposed || requestedVersion !== version) {
						resolve(null);
						return;
					}
					if (error?.code === rpcNeedsReconnect) {
						stopKeepAlive();
						connectRpc();
						resolve(null);
					} else if (error) {
						resolve(null);
					} else {
						resolve(result as T);
					}
				}
			);
		});
	}

	function connectRpc() {
		request('$/lean/rpc/connect', { uri }, ({ result, error }) => {
			if (disposed) return;
			if (error) {
				callbacks.ontranslation?.(null);
				callbacks.oninspection?.(null, version);
				return;
			}
			sessionId = (result as { sessionId: string }).sessionId;
			clearInterval(keepAlive);
			keepAlive = setInterval(() => send('$/lean/rpc/keepAlive', { uri, sessionId }), keepAliveMs);
			syncAfterCheck();
		});
	}

	// Translate/inspect once Lean has finished checking the current version.
	function syncAfterCheck() {
		if (!sessionId || checkedVersion !== version) return;
		const requestedVersion = version;
		if (callbacks.oninspection) {
			request(
				'$/lean/rpc/call',
				{
					textDocument: { uri },
					position: { line: 0, character: 0 },
					sessionId,
					method: 'Distill.inspect',
					params: {}
				},
				({ result, error }) => {
					if (disposed || requestedVersion !== version) return;
					if (error?.code === rpcNeedsReconnect) {
						stopKeepAlive();
						connectRpc();
					} else if (error || !result) {
						callbacks.oninspection?.(null, requestedVersion);
						callbacks.ontranslation?.(null);
					} else {
						const inspection = normalizeInspection(result as Record<string, unknown>);
						if (inspection?.notations) setActiveNotations(inspection.notations);
						callbacks.oninspection?.(inspection, requestedVersion);
						callbacks.ontranslation?.(inspection.lines);
					}
				}
			);
		} else if (callbacks.ontranslation) {
			request(
				'$/lean/rpc/call',
				{
					textDocument: { uri },
					position: { line: 0, character: 0 },
					sessionId,
					method: 'Distill.translate',
					params: {}
				},
				({ result, error }) => {
					if (disposed || requestedVersion !== version) return;
					if (error?.code === rpcNeedsReconnect) {
						stopKeepAlive();
						connectRpc();
					} else {
						callbacks.ontranslation?.(error ? null : (result as LineTranslation[]));
					}
				}
			);
		}
	}

	callbacks.onstatus('Connecting…');
	socket.onopen = () => send('initialize', { processId: null, rootUri: null, capabilities: {} }, 0);
	socket.onclose = (event) => {
		opened = false;
		leanViewOpened = false;
		stopKeepAlive();
		pending.clear();
		callbacks.onstatus(
			event.reason ? `Disconnected: ${event.reason}` : 'Disconnected. Is the relay running?'
		);
		callbacks.onleanviewstatus?.('idle');
	};
	socket.onerror = () => callbacks.onstatus('Unable to connect to Lean. Is the relay running?');
	socket.onmessage = (event) => {
		const message = JSON.parse(event.data);
		if (message.id === 0 && !message.method) {
			if (message.error) {
				callbacks.onstatus(`Lean initialization failed: ${message.error.message}`);
				return;
			}
			send('initialized', {});
			send('textDocument/didOpen', {
				textDocument: { uri, languageId: 'lean4', version, text: code }
			});
			opened = true;
			callbacks.onstatus('Checking…');
			if (needsRpc) connectRpc();
			if (pendingLeanViewText !== null) {
				const pendingText = pendingLeanViewText;
				pendingLeanViewText = null;
				sendLeanViewCheck(pendingText);
			}
		} else if (!message.method && pending.has(message.id)) {
			const onresponse = pending.get(message.id)!;
			pending.delete(message.id);
			onresponse(message);
		} else if (message.method && message.id !== undefined) {
			// Lean requests a file watcher; this in-memory document doesn't need one.
			socket.send(JSON.stringify({ jsonrpc: '2.0', id: message.id, result: null }));
		} else if (message.method === 'textDocument/publishDiagnostics') {
			if (message.params.uri === uri && message.params.version === version) {
				callbacks.ondiagnostics(message.params.diagnostics);
			} else if (
				message.params.uri === leanViewUri &&
				message.params.version === leanViewVersion
			) {
				leanViewDiags = message.params.diagnostics ?? [];
				callbacks.onleanviewdiagnostics?.(leanViewDiags);
			}
		} else if (message.method === '$/lean/fileProgress') {
			const document = message.params.textDocument;
			if (document.uri === uri && document.version === version) {
				const done = message.params.processing.length === 0;
				callbacks.onstatus(done ? 'Done' : 'Checking…');
				if (done && checkedVersion !== version) {
					checkedVersion = version;
					syncAfterCheck();
				}
			} else if (document.uri === leanViewUri && document.version === leanViewVersion) {
				const done = message.params.processing.length === 0;
				if (!done) {
					callbacks.onleanviewstatus?.('checking');
				} else {
					const hasErr = leanViewDiags.some((d) => d.severity === 1);
					callbacks.onleanviewstatus?.(hasErr ? 'error' : 'verified');
				}
			}
		}
	};

	return {
		update(nextCode: string) {
			if (disposed || nextCode === code) return;
			code = nextCode;
			atomCache.clear();
			expansionCache.clear();
			callbacks.ondiagnostics([]);
			if (!opened || socket.readyState !== WebSocket.OPEN) return;
			callbacks.onstatus('Checking…');
			send('textDocument/didChange', {
				textDocument: { uri, version: ++version },
				contentChanges: [{ text: code }]
			});
		},
		/** Independently elaborate the generated Lean view on its own virtual LSP URI (`file:///LeanView.lean`). */
		verifyLeanView(nextLeanText: string) {
			sendLeanViewCheck(nextLeanText);
		},
		/** On-demand Lean + English proof context at 0-based `(line, character)`. */
		async goalAt(line: number, character: number): Promise<GoalAtResult | null> {
			if (!sessionId && opened && socket.readyState === WebSocket.OPEN) {
				connectRpc();
				return null;
			}
			const raw = await rpcCall<Record<string, unknown>>('Distill.goalAt', { line, character });
			return raw ? normalizeGoalAt(raw) : null;
		},
		/** On-demand hover resolution for a definition, theorem, or tactic atom (cached per version). */
		async resolveAtom(kind: AtomKind, leanName: string, title: string): Promise<AtomInfo | null> {
			const key = `${version}:${kind}:${leanName}`;
			const cached = atomCache.get(key);
			if (cached) return cached;
			const raw = await rpcCall<Record<string, unknown>>('Distill.resolveAtom', {
				kind,
				leanName,
				title
			});
			if (!raw) return null;
			const resolved = normalizeAtom(raw);
			atomCache.set(key, resolved);
			return resolved;
		},
		/** On-demand proof step expansion for steps with `hasExpansion = true` (cached per version). */
		async expandStep(decl: string, stepId: string): Promise<InteractiveStep[]> {
			const key = `${version}:${decl}:${stepId}`;
			const cached = expansionCache.get(key);
			if (cached) return cached;
			const raw = await rpcCall<unknown[]>('Distill.expandStep', { decl, stepId });
			if (!Array.isArray(raw)) return [];
			const steps = raw.map((s) => normalizeStep(s as Record<string, unknown>));
			expansionCache.set(key, steps);
			return steps;
		},
		/** Per-step bidirectional conversion (`english` or `lean`) via `Distill.convertStep`. */
		async convertStep(
			decl: string,
			stepId: string,
			targetMode: 'english' | 'lean'
		): Promise<ConvertStepResult | null> {
			const raw = await rpcCall<Record<string, unknown>>('Distill.convertStep', {
				decl,
				stepId,
				targetMode
			});
			if (!raw) return null;
			return {
				ok: Boolean(raw.ok),
				span: (raw['span?'] ?? raw.span ?? null) as RpcSpan | null,
				replacement: (raw['replacement?'] ?? raw.replacement ?? null) as string | null,
				reason: (raw['reason?'] ?? raw.reason ?? null) as string | null
			};
		},
		dispose() {
			if (disposed) return;
			disposed = true;
			stopKeepAlive();
			pending.clear();
			atomCache.clear();
			expansionCache.clear();
			if (opened) {
				send('textDocument/didClose', { textDocument: { uri } });
				if (leanViewOpened) {
					send('textDocument/didClose', { textDocument: { uri: leanViewUri } });
				}
			}
			socket.onopen = socket.onmessage = socket.onerror = socket.onclose = null;
			socket.close();
		}
	};
}
