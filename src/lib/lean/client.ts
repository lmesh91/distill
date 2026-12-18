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

export type StepOrigin = 'authored' | 'generated';

export type SpanAtom = {
	triggers: string[];
	atom: AtomInfo;
};

export type StepCorrespondenceState = 'verified' | 'unverified_reword' | 'disputed' | 'stale';

export type AuthoredOverlay = {
	nodeId: string;
	leanStartLine: number;
	leanEndLine: number;
	authoredText: string;
	correspondence: 'verified' | 'unverified_reword' | 'disputed';
};

export type InteractiveStep = {
	id: string;
	kind: string;
	text: TextPart[];
	leanSpans: RpcSpan[];
	originRelation: string;
	nodeIds: number[];
	tactic?: string | null;
	children: InteractiveStep[];
	hasExpansion: boolean;
	origin?: StepOrigin;
	authoredNodeId?: string | null;
	correspondenceStatus?: StepCorrespondenceState | null;
	spanAtoms?: SpanAtom[];
};

export type InteractiveDecl = {
	id: string;
	declName: string;
	role: string;
	span: RpcSpan;
	statement?: TextPart[] | null;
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

export type NodeId = { id: number };

export type DocumentRevision = {
	revisionId: number;
	authoredEnglishRevision: number;
	authoredLeanRevision: number;
	semanticRevision: number;
	elaborationRevision: number;
};

export type Origin = 'userAuthored' | 'imported' | 'synthesized';
export type InterpretationStatus = 'confirmed' | 'unconfirmed' | 'disputed';
export type CorrespondenceStatus = 'verified' | 'unknown' | 'disputed';

export type ClaimStatus = {
	origin: Origin;
	interpretation: InterpretationStatus;
	verification: VerificationStatus;
	correspondence: CorrespondenceStatus;
};

export type SemanticInterpretation = {
	id: string;
	label: string;
	leanCode: string;
	explanation: string;
};

export type ElaborationState =
	| { kind: 'unresolved'; hint: string }
	| { kind: 'ambiguous' }
	| { kind: 'elaborated'; leanCode: string }
	| { kind: 'rejected'; diagnostics: string[] };

export type MathIntent = {
	nodeId: NodeId;
	surface: string;
	candidates: SemanticInterpretation[];
	selected?: SemanticInterpretation | null;
	elaboration: ElaborationState;
	status: ClaimStatus;
};

export type ConflictKind = 'semantic' | 'interpretation' | 'synchronization' | 'verification';

export type Conflict = {
	kind: ConflictKind;
	nodeId?: NodeId | null;
	message: string;
	resolutions: string[];
};

export type ProvenanceRecord = {
	nodeId: string;
	documentRevision: number;
	authoredSpanStart: number;
	authoredSpanEnd: number;
	parsedKind: string;
	leanStartLine: number;
	leanEndLine: number;
	verified: boolean;
	status: string;
};

export type ApplyEnglishStepParams = {
	english: string;
	line: number;
	endLine?: number;
	character?: number;
	mode?: 'insert' | 'replace' | 'delete';
	selectedCandidateId?: string;
	/** Numeric legacy node ID or opaque correspondence `NodeId` (e.g. `step_1`). */
	nodeId?: string | number;
	documentRevision?: number;
	allowHoles?: boolean;
};

export type ApplyEnglishStepResult = {
	intent: MathIntent;
	leanSnippet: string | null;
	updatedLean: string | null;
	conflicts: Conflict[];
	needsPermission: boolean;
	permissionPrompt: string | null;
	rawError?: string | null;
	nodeId?: string;
	documentRevision?: number;
	provenance?: ProvenanceRecord;
	ambiguity?: string;
};

export type EnglishSuggestion = {
	id: string;
	label: string;
	english: string;
	leanPreview: string;
	category: 'introduce' | 'derive' | 'structure' | 'conclude' | 'gap' | string;
	detail: string;
};

export type SuggestEnglishResult = {
	goal: GoalContext | null;
	suggestions: EnglishSuggestion[];
};

export type ComposedDeclKind =
	| 'theorem'
	| 'lemma'
	| 'definition'
	| 'concept'
	| 'note'
	| 'passage';

export type ComposeDeclParams = {
	kind: ComposedDeclKind;
	name: string;
	statement: string;
	extra?: string;
	params?: string;
	body?: string;
	isProp?: boolean;
	documentRevision?: number;
	nodeId?: string;
};

export type ComposeDeclResult = {
	leanCode: string;
	leanName?: string;
	error?: string;
	parsedFormula?: string;
	nodeId?: string;
	documentRevision?: number;
};

type Callbacks = {
	onstatus: (status: string) => void;
	ondiagnostics: (diagnostics: Diagnostic[]) => void;
	/** Legacy flat line translation (`null` when Lean could not translate). */
	ontranslation?: (lines: LineTranslation[] | null) => void;
	/** Structured, versioned document inspection (`Distill.inspect`). */
	oninspection?: (inspection: DocumentInspection | null, version: number) => void;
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

const VALID_STEP_CORRESPONDENCE = new Set<StepCorrespondenceState>([
	'verified',
	'unverified_reword',
	'disputed',
	'stale'
]);

function normalizeSpanAtom(raw: Record<string, unknown>): SpanAtom {
	return {
		triggers: Array.isArray(raw.triggers) ? raw.triggers.map(String) : [],
		atom: normalizeAtom((raw.atom ?? {}) as Record<string, unknown>)
	};
}

export function normalizeStep(raw: Record<string, unknown>): InteractiveStep {
	const rawOrigin = raw.origin;
	const origin: StepOrigin = rawOrigin === 'authored' ? 'authored' : 'generated';
	const rawNodeId = raw['authoredNodeId?'] ?? raw.authoredNodeId ?? null;
	const authoredNodeId = typeof rawNodeId === 'string' && rawNodeId.length > 0 ? rawNodeId : null;
	const rawCorr = raw['correspondenceStatus?'] ?? raw.correspondenceStatus ?? null;
	const correspondenceStatus: StepCorrespondenceState | null =
		typeof rawCorr === 'string' && VALID_STEP_CORRESPONDENCE.has(rawCorr as StepCorrespondenceState)
			? (rawCorr as StepCorrespondenceState)
			: null;
	const spanAtoms = Array.isArray(raw.spanAtoms)
		? raw.spanAtoms.map((s) => normalizeSpanAtom((s ?? {}) as Record<string, unknown>))
		: [];
	return {
		id: String(raw.id ?? ''),
		kind: String(raw.kind ?? ''),
		text: normalizeTextParts(raw.text),
		leanSpans: Array.isArray(raw.leanSpans) ? (raw.leanSpans as RpcSpan[]) : [],
		originRelation: String(raw.originRelation ?? 'direct'),
		nodeIds: Array.isArray(raw.nodeIds) ? (raw.nodeIds as number[]) : [],
		tactic: (raw['tactic?'] ?? raw.tactic ?? null) as string | null,
		children: Array.isArray(raw.children)
			? raw.children.map((c) => normalizeStep(c as Record<string, unknown>))
			: [],
		hasExpansion: Boolean(raw.hasExpansion),
		origin,
		authoredNodeId,
		correspondenceStatus,
		spanAtoms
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
					role: String(obj.role ?? 'Theorem'),
					span: obj.span as RpcSpan,
					statement: rawStmt ? normalizeTextParts(rawStmt) : null,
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
	return {
		schemaVersion: Number(raw.schemaVersion ?? 1),
		declarations,
		semanticTokens,
		lines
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

function normalizeProvenanceRecord(raw: unknown): ProvenanceRecord | undefined {
	if (!raw || typeof raw !== 'object') return undefined;
	const obj = raw as Record<string, unknown>;
	if (typeof obj.nodeId !== 'string') return undefined;
	return {
		nodeId: obj.nodeId,
		documentRevision: Number(obj.documentRevision ?? 0),
		authoredSpanStart: Number(obj.authoredSpanStart ?? 0),
		authoredSpanEnd: Number(obj.authoredSpanEnd ?? 0),
		parsedKind: String(obj.parsedKind ?? ''),
		leanStartLine: Number(obj.leanStartLine ?? 0),
		leanEndLine: Number(obj.leanEndLine ?? 0),
		verified: Boolean(obj.verified),
		status: String(obj.status ?? '')
	};
}

function normalizeApplyEnglishResult(raw: Record<string, unknown>): ApplyEnglishStepResult {
	const rawIntent = (raw.intent ?? {}) as Record<string, unknown>;
	const intent: MathIntent = {
		nodeId: (rawIntent.nodeId ?? { id: 0 }) as NodeId,
		surface: String(rawIntent.surface ?? ''),
		candidates: Array.isArray(rawIntent.candidates)
			? (rawIntent.candidates as SemanticInterpretation[])
			: [],
		selected: (rawIntent['selected?'] ??
			rawIntent.selected ??
			null) as SemanticInterpretation | null,
		elaboration: (rawIntent.elaboration ?? { kind: 'unresolved', hint: '' }) as ElaborationState,
		status: (rawIntent.status ?? {
			origin: 'userAuthored',
			interpretation: 'unconfirmed',
			verification: 'unverified',
			correspondence: 'unknown'
		}) as ClaimStatus
	};
	const provenance = normalizeProvenanceRecord(raw['provenance?'] ?? raw.provenance);
	const rawAmbiguity = raw['ambiguity?'] ?? raw.ambiguity;
	const ambiguity = typeof rawAmbiguity === 'string' && rawAmbiguity.length > 0 ? rawAmbiguity : undefined;
	const rawNodeId = raw['nodeId?'] ?? raw.nodeId ?? provenance?.nodeId;
	const nodeId = typeof rawNodeId === 'string' && rawNodeId.length > 0 ? rawNodeId : undefined;
	const rawDocRev = raw['documentRevision?'] ?? raw.documentRevision ?? provenance?.documentRevision;
	const documentRevision = typeof rawDocRev === 'number' && Number.isFinite(rawDocRev) ? rawDocRev : undefined;
	const rawErrVal = raw['rawError?'] ?? raw.rawError ?? null;
	const rawError =
		typeof rawErrVal === 'string' && rawErrVal.trim().length > 0 ? rawErrVal : null;
	return {
		intent,
		leanSnippet: (raw['leanSnippet?'] ?? raw.leanSnippet ?? null) as string | null,
		updatedLean: (raw['updatedLean?'] ?? raw.updatedLean ?? null) as string | null,
		conflicts: Array.isArray(raw.conflicts) ? (raw.conflicts as Conflict[]) : [],
		needsPermission: Boolean(raw.needsPermission),
		permissionPrompt: (raw['permissionPrompt?'] ?? raw.permissionPrompt ?? null) as string | null,
		rawError,
		...(nodeId !== undefined ? { nodeId } : {}),
		...(documentRevision !== undefined ? { documentRevision } : {}),
		...(provenance !== undefined ? { provenance } : {}),
		...(ambiguity !== undefined ? { ambiguity } : {})
	};
}

function normalizeComposeDeclResult(raw: Record<string, unknown>): ComposeDeclResult {
	const rawLeanName = raw['leanName?'] ?? raw.leanName;
	const rawError = raw['error?'] ?? raw.error;
	const rawParsedFormula = raw['parsedFormula?'] ?? raw.parsedFormula;
	const rawNodeId = raw['nodeId?'] ?? raw.nodeId;
	const rawDocRev = raw['documentRevision?'] ?? raw.documentRevision;
	return {
		leanCode: String(raw.leanCode ?? ''),
		...(typeof rawLeanName === 'string' && rawLeanName.length > 0 ? { leanName: rawLeanName } : {}),
		...(typeof rawError === 'string' && rawError.length > 0 ? { error: rawError } : {}),
		...(typeof rawParsedFormula === 'string' && rawParsedFormula.length > 0
			? { parsedFormula: rawParsedFormula }
			: {}),
		...(typeof rawNodeId === 'string' && rawNodeId.length > 0 ? { nodeId: rawNodeId } : {}),
		...(typeof rawDocRev === 'number' && Number.isFinite(rawDocRev)
			? { documentRevision: rawDocRev }
			: {})
	};
}

function normalizeSuggestEnglishResult(raw: Record<string, unknown>): SuggestEnglishResult {
	const rawGoal = (raw['goal?'] ?? raw.goal ?? null) as Record<string, unknown> | null;
	return {
		goal: rawGoal ? normalizeGoalContext(rawGoal) : null,
		suggestions: Array.isArray(raw.suggestions) ? (raw.suggestions as EnglishSuggestion[]) : []
	};
}

export function connectLean(socket: WebSocket, initialCode: string, callbacks: Callbacks) {
	const uri = 'file:///Scratch.lean';
	let code = initialCode;
	let version = 1;
	let opened = false;
	let disposed = false;
	let nextId = 1;
	// Lean sends session ids as strings because they don't fit in a JavaScript number.
	let sessionId: string | undefined;
	let connectingRpc = false;
	let keepAlive: ReturnType<typeof setInterval> | undefined;
	let checkedVersion = 0;
	let inspectSeq = 0;
	let authoredOverlays: AuthoredOverlay[] = [];
	let overlaysKey = '';
	const pending = new Map<
		number,
		(message: { result?: unknown; error?: { code: number; message: string } }) => void
	>();
	const atomCache = new Map<string, AtomInfo>();
	const expansionCache = new Map<string, InteractiveStep[]>();

	function serializeOverlays(overlays: AuthoredOverlay[]): string {
		if (overlays.length === 0) return '';
		return JSON.stringify(overlays);
	}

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
		connectingRpc = false;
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
		if (connectingRpc) return;
		connectingRpc = true;
		request('$/lean/rpc/connect', { uri }, ({ result, error }) => {
			connectingRpc = false;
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
		const reqInspectSeq = ++inspectSeq;
		if (callbacks.oninspection) {
			const inspectParams =
				authoredOverlays.length > 0 ? { authoredOverlays } : {};
			request(
				'$/lean/rpc/call',
				{
					textDocument: { uri },
					position: { line: 0, character: 0 },
					sessionId,
					method: 'Distill.inspect',
					params: inspectParams
				},
				({ result, error }) => {
					if (disposed || requestedVersion !== version || reqInspectSeq !== inspectSeq) return;
					if (error?.code === rpcNeedsReconnect) {
						stopKeepAlive();
						connectRpc();
					} else if (error || !result) {
						callbacks.oninspection?.(null, requestedVersion);
						callbacks.ontranslation?.(null);
					} else {
						const inspection = normalizeInspection(result as Record<string, unknown>);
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
	function rejectPending(reason: string) {
		const callbacksToSettle = [...pending.values()];
		pending.clear();
		for (const cb of callbacksToSettle) {
			cb({ error: { code: -32000, message: reason } });
		}
	}
	socket.onclose = (event) => {
		opened = false;
		stopKeepAlive();
		rejectPending(event.reason || 'Connection closed');
		callbacks.onstatus(
			event.reason ? `Disconnected: ${event.reason}` : 'Disconnected. Is the relay running?'
		);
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
		/** Updates authored English overlays and triggers a fresh `Distill.inspect` when changed. */
		setAuthoredOverlays(nextOverlays: AuthoredOverlay[]) {
			if (disposed) return;
			const nextKey = serializeOverlays(nextOverlays);
			if (nextKey === overlaysKey) return;
			authoredOverlays = nextOverlays.map((o) => ({ ...o }));
			overlaysKey = nextKey;
			expansionCache.clear();
			if (sessionId && checkedVersion === version && callbacks.oninspection) {
				syncAfterCheck();
			}
		},
		/** On-demand proof step expansion for steps with `hasExpansion = true` (cached per version). */
		async expandStep(
			decl: string,
			stepId: string,
			overlays?: AuthoredOverlay[]
		): Promise<InteractiveStep[]> {
			const activeOverlays = overlays ?? authoredOverlays;
			const overlaySig = overlays ? serializeOverlays(overlays) : overlaysKey;
			const key = `${version}:${overlaySig}:${decl}:${stepId}`;
			const cached = expansionCache.get(key);
			if (cached) return cached;
			const payload: Record<string, unknown> = { decl, stepId };
			if (activeOverlays.length > 0) {
				payload.authoredOverlays = activeOverlays;
			}
			const raw = await rpcCall<unknown[]>('Distill.expandStep', payload);
			if (!Array.isArray(raw)) return [];
			const steps = raw.map((s) => normalizeStep(s as Record<string, unknown>));
			expansionCache.set(key, steps);
			return steps;
		},
		/** Returns true when the Lean LSP/RPC session is actively connected. */
		isConnected(): boolean {
			return !disposed && opened && Boolean(sessionId) && socket.readyState === WebSocket.OPEN;
		},
		/** Formalizes a single English proof step in the live goal context and returns a localized Lean patch. */
		async applyEnglishStep(params: ApplyEnglishStepParams): Promise<ApplyEnglishStepResult | null> {
			const payload: Record<string, unknown> = {
				english: params.english,
				line: params.line,
				character: params.character ?? 0,
				mode: params.mode ?? 'insert',
				nodeId: typeof params.nodeId === 'number' ? params.nodeId : 0,
				allowHoles: params.allowHoles ?? false
			};
			if (params.endLine !== undefined) payload.endLine = params.endLine;
			if (params.selectedCandidateId !== undefined) {
				payload.selectedCandidateId = params.selectedCandidateId;
			}
			if (typeof params.nodeId === 'string' && params.nodeId.length > 0) {
				payload.stepNodeId = params.nodeId;
			}
			if (params.documentRevision !== undefined) {
				payload.documentRevision = params.documentRevision;
			}
			const raw = await rpcCall<Record<string, unknown>>('Distill.applyEnglishStep', payload);
			return raw ? normalizeApplyEnglishResult(raw) : null;
		},
		/** Fetches context-aware English step suggestions for the live goal at `(line, character)`. */
		async suggestEnglishSteps(
			line: number,
			character = 0,
			prefixFilter = ''
		): Promise<SuggestEnglishResult | null> {
			const raw = await rpcCall<Record<string, unknown>>('Distill.suggestEnglishStepsRpc', {
				line,
				character,
				prefixFilter
			});
			return raw ? normalizeSuggestEnglishResult(raw) : null;
		},
		/** Authoritative Lean RPC for composing top-level English declarations, concepts, and passages. */
		async composeEnglishDecl(params: ComposeDeclParams): Promise<ComposeDeclResult | null> {
			const wireKind = params.kind === 'passage' ? 'note' : params.kind;
			const payload: Record<string, unknown> = {
				kind: wireKind,
				name: params.name,
				statement: params.statement,
				extra: params.extra ?? ''
			};
			if (params.params !== undefined) payload.params = params.params;
			if (params.body !== undefined) payload.body = params.body;
			if (params.isProp !== undefined) payload.isProp = params.isProp;
			if (params.documentRevision !== undefined) {
				payload.documentRevision = params.documentRevision;
			}
			if (params.nodeId !== undefined) payload.nodeId = params.nodeId;
			const raw = await rpcCall<Record<string, unknown>>('Distill.composeEnglishDecl', payload);
			return raw ? normalizeComposeDeclResult(raw) : null;
		},
		dispose() {
			if (disposed) return;
			disposed = true;
			stopKeepAlive();
			rejectPending('Client disposed');
			atomCache.clear();
			expansionCache.clear();
			if (opened) send('textDocument/didClose', { textDocument: { uri } });
			socket.onopen = socket.onmessage = socket.onerror = socket.onclose = null;
			socket.close();
		}
	};
}
