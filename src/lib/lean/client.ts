import { isFullyVerified } from '../document/verification.ts';
import type { StepKind, StepOrigin } from '$lib/document/types';
import { disconnected } from '../document/leanStatus.ts';
import type { LeanConnection } from './connection.ts';
import { headerOf, withEngine } from './header.ts';

import {
	setActiveNotations,
	setActiveMathSpans,
	type NotationEntry,
	type MathSpan,
	type WordSpan
} from '../math/notationRegistry.ts';
export type { NotationEntry, MathSpan, WordSpan };

export type Diagnostic = {
	severity: number;
	message: string;
	range: {
		start: { line: number; character: number };
		end?: { line: number; character: number };
	};
	/** Where it is in the source, if `range` is a place in a view. */
	sourceRange?: Diagnostic['range'];
};

/** A change to the source that Lean offers, such as a sentence that it can read. */
export type Suggestion = {
	title: string;
	range: { start: { line: number; character: number }; end: { line: number; character: number } };
	newText: string;
};

type CodeAction = {
	title: string;
	kind?: string;
	edit?: {
		documentChanges?: Array<{
			textDocument?: { uri: string };
			edits?: Array<Omit<Suggestion, 'title'>>;
		}>;
	};
};

type Processing = { kind?: number }[];

/** Lean has stopped (kind 2): at an `import` that does not work, or because a program in the document has ended it. */
const hasStopped = (processing: Processing) =>
	processing.length > 0 && processing.every(({ kind }) => kind === 2);

/** Whether Lean has said all that it will say, or a program in the document has `ended` it. An error in the imports also stops Lean, and then there
 * is nothing more to say. */
function progressIn(
	processing: Processing,
	diagnostics: Diagnostic[],
	text: string
): 'done' | 'going on' | 'ended' {
	if (processing.length === 0) return 'done';
	if (!hasStopped(processing)) return 'going on';
	const end = headerOf(text).code;
	return diagnostics.some(({ severity, range }) => severity === 1 && range.start.line < end)
		? 'done'
		: 'ended';
}
const ENDED = disconnected('a program in it has ended Lean');

/** The quick fixes among Lean's answers that make one change to the document `uri`. */
export function suggestionsFrom(actions: unknown, uri: string): Suggestion[] {
	if (!Array.isArray(actions)) return [];
	return (actions as Array<CodeAction | null>).flatMap((action) => {
		if (action?.kind !== 'quickfix') return [];
		const [change, ...others] = action.edit?.documentChanges ?? [];
		if (others.length || change?.textDocument?.uri !== uri || change.edits?.length !== 1) return [];
		const { range, newText } = change.edits[0];
		return [{ title: action.title, range, newText }];
	});
}

export type AtomKind = 'definition' | 'theorem' | 'axiom' | 'tactic' | 'hypothesis' | 'variable';

export type AtomInfo = {
	kind: AtomKind;
	title: string;
	leanName?: string | null;
	summary?: string | null;
	leanSignature?: string | null;
	module?: string | null;
	sourceLine?: number | null;
	doc?: string | null;
	/** What it means, in words. Only an atom that was resolved has it. */
	meaning?: TextPart[] | null;
};

/**
 * A piece of translated text: words, a formula, Lean code, or an interactive atom. A formula is as
 * Lean writes it, and `latex` is how Lean typesets it.
 */
export type TextPart =
	| { kind: 'text' | 'code'; text: string }
	| { kind: 'math'; text: string; latex?: string | null }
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
	hasDisallowedAxiom?: boolean;
	disallowedAxioms?: string[];
	skippedPasses: string[];
};

/** Something that a document asks Lean to accept, and that does not count as checked. */
export type Unchecked = { what: string; line: number; status: VerificationStatus; reason: string };

/**
 * What a document asks Lean to accept, whether or not it is shown. Lean's side counts it, from what
 * is in the environment (`Distill.Translation.Accounting`).
 */
export type Accounting = {
	isComplete: boolean;
	obligations: number;
	unchecked: Unchecked[];
	isVerified: boolean;
};

export type StepSourceMode = 'lean' | 'english' | 'mixed';

export type LeanViewStatus = 'idle' | 'checking' | 'verified' | 'error';

export type InteractiveStep = {
	origin?: StepOrigin;
	folded?: boolean;
	id: string;
	anchorHash?: string;
	kind: StepKind;
	text: TextPart[];
	leanSpans: RpcSpan[];
	originRelation: string;
	nodeIds: number[];
	nestingDepth?: number;
	tactic?: string | null;
	sourceMode?: StepSourceMode;
	englishSource?: string | null;
	/** The words of `englishSource`, if `text` says it in another way. */
	sourceText?: TextPart[] | null;
	leanSource?: string | null;
	/** The Lean around the steps of an indented English section. */
	leanFrame?: { opener: string[]; bullet: boolean; closer: string[] };
	children: InteractiveStep[];
	hasExpansion: boolean;
	/** For a detail: Lean has read its English in the place of the sentence. */
	isRead?: boolean;
	/** For a detail: the explanation that it is in says all that the sentence of the author does, so that can take its place. */
	isCovering?: boolean;
	admitted?: boolean;
	verifiedGivenAdmitted?: number[];
};

export type ConvertStepResult = {
	ok: boolean;
	span?: RpcSpan | null;
	replacement?: string | null;
	reason?: string | null;
};

/** What to show for a line of a structure or an inductive type, counted from its first line. */
/** With `isSentence`, the line stands by itself, and does not go on with the sentence of a structure. */
export type MemberLine = { line: number; text: TextPart[]; isSentence?: boolean };

export type InteractiveDecl = {
	id: string;
	declName: string;
	title?: string | null;
	role: string;
	span: RpcSpan;
	headerSpan?: RpcSpan | null;
	bodySpan?: RpcSpan | null;
	headerOrigin?: StepSourceMode;
	/** What Lean takes the declaration to say. */
	meaning?: string | null;
	/** Where a step can be parted from what is before it on its line. */
	stepStarts?: { line: number; character: number }[];
	/** Comments that follow something on its line. */
	comments?: { line: number; character: number }[];
	isTermProof?: boolean;
	endsUnfinished?: boolean;
	statement?: TextPart[] | null;
	/** The words of `englishHeader`, if `statement` says it in another way. */
	statementSource?: TextPart[] | null;
	/**
	 * The header in English, if its author wrote it in Lean. With a `doubt`, it cannot take the place of the Lean: Lean
	 * would make a declaration of it that is used in another way, or nobody could check what it means.
	 */
	englishHeader?: string | { text: string; doubt: EnglishDoubt } | null;
	leanHeader?: string | null;
	/** What a declaration in Lean has that its English does not say, as the lines to put before the English. */
	leanDetails?: string | null;
	attachedNotations?: NotationEntry[];
	members?: MemberLine[];
	verification: VerificationSummary;
	steps: InteractiveStep[];
	/** The directions and cases that `steps` go through, if the author has not indented them. */
	parts?: ProofPart[];
};

/** Steps next to each other that show one of several goals, such as a direction or a case. */
export type ProofPart = {
	/** The ids of its steps, in order, with those of `children`. */
	steps: string[];
	/** The first step says what the part is about, and `shown` and `announced` only what follows. */
	hasHeading: boolean;
	/** What the parts have been made by, on the first of them: "We show both directions." */
	lead: TextPart[];
	/** What the part has shown. Only one without anything open can say this. */
	shown: TextPart[];
	/** What it is there to show, which is true in any case. */
	announced: TextPart[];
	isFinished: boolean;
	children: ProofPart[];
};

export type EnglishDoubt = 'use' | 'meaning';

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
	wordSpans?: WordSpan[];
	/** What a command can start with at the end of the file. */
	commandWords?: string[];
	symbolAtoms?: AtomInfo[];
	/** Without it, nothing is known about what is not in `declarations`. */
	accounting?: Accounting;
	/** Whether the document is done, as Lean decides it. */
	isVerified?: boolean;
	/** What is to read is there, and Lean still confirms it: nothing can be said about what is checked. */
	isDraft?: boolean;
	/** The Lean for some steps can still become another text. What is proved does not depend on it. */
	isLeanOpen?: boolean;
};

/** The account of a document that Lean gives no account of. */
const UNANSWERED: Accounting = {
	isComplete: false,
	obligations: 0,
	unchecked: [
		{
			what: 'this document',
			line: 0,
			status: 'unverified',
			reason: 'Lean did not answer whether everything in it is checked'
		}
	],
	isVerified: false
};

/** What `Distill.confirm` says about a draft */
type Confirmation = Pick<DocumentInspection, 'accounting' | 'isVerified' | 'isLeanOpen'>;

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
	/** Later facts say it, too. A list in English alone leaves it out. */
	isSuperseded?: boolean;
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
	/** What to try if the connection is lost without a reason. */
	noConnection?: string;
	onstatus: (status: string) => void;
	ondiagnostics: (diagnostics: Diagnostic[]) => void;
	/** Legacy flat line translation (`null` when Lean could not translate). */
	ontranslation?: (lines: LineTranslation[] | null) => void;
	/** Structured, versioned document inspection (`Distill.inspect`). */
	oninspection?: (inspection: DocumentInspection | null, version: number) => void;
	/** Independent verification status for the generated Lean view (`file:///LeanView.lean`), and the text it is about. */
	onleanviewstatus?: (status: LeanViewStatus, source?: string) => void;
	/** What the generated Lean view declares, when Lean has checked it. */
	onleanviewinspection?: (inspection: DocumentInspection, source?: string) => void;
	/** Independent diagnostics for the generated Lean view (`file:///LeanView.lean`). */
	onleanviewdiagnostics?: (diagnostics: Diagnostic[], source?: string) => void;
};

// Lean drops RPC sessions that receive no keep-alive for 30 seconds.
const keepAliveMs = 10_000;
const rpcNeedsReconnect = -32900;

type ResponseHandler = (message: {
	result?: unknown;
	error?: { code: number; message: string };
}) => void;
type Request = (method: string, params: unknown, onresponse: ResponseHandler) => number;

/** A reference to something that Lean keeps for this session until it is released. */
type RpcRef = Record<string, unknown>;
type Answer = Parameters<ResponseHandler>[0];

/**
 * `Distill.inspect` for one document. Lean remembers the translation that it sent last, and
 * translates only what changed since then.
 *
 * With `onconfirmed`, the first answer is a draft with everything to read. What takes longer comes after it: the account of what is checked, and then, with
 * `onwritten`, whether the Lean for each step does that step. Nobody waits for that.
 */
function documentInspector(
	uri: string,
	request: Request,
	send: (method: string, params: unknown) => void,
	/** Nobody reads the answer: it is about what each theorem means, and whether it is proved. */
	onlyChecked = false
) {
	let session:
		| { id: string; last?: RpcRef; unused: RpcRef[]; named: Map<number, RpcRef | undefined> }
		| undefined;
	let confirming: number | undefined;

	return (
		sessionId: string,
		isCurrent: () => boolean,
		onresponse: ResponseHandler,
		onconfirmed?: ResponseHandler,
		onwritten?: ResponseHandler
	) => {
		// References belong to a session, and are gone with it.
		if (session?.id !== sessionId) session = { id: sessionId, unused: [], named: new Map() };
		const current = session;
		// Nobody needs to know any more what is checked of an earlier text.
		if (confirming !== undefined) send('$/cancelRequest', { id: confirming });
		confirming = undefined;

		/** Release what no request that is under way can name. */
		const release = () => {
			const inUse = new Set([...current.named.values()]);
			const refs = current.unused.filter((ref) => !inUse.has(ref));
			if (refs.length === 0) return;
			current.unused = current.unused.filter((ref) => inUse.has(ref));
			send('$/lean/rpc/release', { uri, sessionId, refs });
		};
		const call = (
			method: string,
			ref: RpcRef | undefined,
			params: Record<string, unknown>,
			onanswer: (message: Answer, ref?: RpcRef) => void
		) => {
			const place = { textDocument: { uri }, position: { line: 0, character: 0 }, sessionId };
			const id = request('$/lean/rpc/call', { ...place, method, params }, (message) => {
				current.named.delete(id);
				const made = (message.result as { document?: RpcRef } | null | undefined)?.document;
				if (made && isCurrent()) {
					if (current.last) current.unused.push(current.last);
					current.last = made;
				} else if (made) {
					// Lean stops checking a version when the next one arrives, so this can be half done.
					current.unused.push(made);
				}
				release();
				onanswer(message, made);
			});
			current.named.set(id, ref);
			return id;
		};
		const confirm = (draft: RpcRef, retriesLeft = 1) => {
			const id = call('Distill.confirm', draft, { draft }, (message, judged) => {
				// Another one has taken its place, or the session is a new one.
				if (confirming !== id) return;
				confirming = undefined;
				const { error } = message;
				if (error && error.code !== rpcNeedsReconnect && retriesLeft > 0 && isCurrent())
					confirm(draft, retriesLeft - 1);
				else {
					onconfirmed?.(message);
					const { isLeanOpen } = (message.result ?? {}) as { isLeanOpen?: boolean };
					if (isLeanOpen && judged && isCurrent()) write(judged);
				}
			});
			confirming = id;
		};
		const write = (judged: RpcRef, retriesLeft = 1) => {
			const id = call('Distill.writeLean', judged, { draft: judged }, (message) => {
				if (confirming !== id) return;
				confirming = undefined;
				const { error } = message;
				if (error && error.code !== rpcNeedsReconnect && retriesLeft > 0 && isCurrent())
					write(judged, retriesLeft - 1);
				else onwritten?.(message);
			});
			confirming = id;
		};
		const params = {
			keep: true,
			base: current.last,
			onlyChecked: onlyChecked || undefined,
			draft: onconfirmed ? true : undefined
		};
		call('Distill.inspect', current.last, params, (message, ref) => {
			// The draft is on its way to the page before anything else is asked.
			onresponse(message);
			if (onconfirmed && ref && isCurrent()) confirm(ref);
		});
	};
}

/** Typed JSON-RPC contract for every `Distill.*` Lean server method. */
export interface DistillRpcContract {
	'Distill.translate': { params: Record<string, never>; result: LineTranslation[] };
	'Distill.goalAt': { params: { line: number; character: number }; result: GoalAtResult };
	'Distill.resolveAtom': {
		params: { kind: AtomKind; leanName: string; title: string };
		result: AtomInfo;
	};
	'Distill.expandStep': { params: { decl: string; stepId: string }; result: InteractiveStep[] };
	'Distill.convertStep': {
		params: { decl: string; stepId: string; targetMode: 'english' | 'lean' };
		result: ConvertStepResult;
	};
}

/** Recursively strip Lean's `?` suffix from `Option` JSON fields (e.g. `leanName?` -> `leanName`). */
function stripOptionKeys<T>(val: unknown): T {
	if (Array.isArray(val)) return val.map((v) => stripOptionKeys(v)) as unknown as T;
	if (val && typeof val === 'object') {
		const out: Record<string, unknown> = {};
		for (const [k, v] of Object.entries(val as Record<string, unknown>)) {
			const cleanKey = k.endsWith('?') ? k.slice(0, -1) : k;
			out[cleanKey] = stripOptionKeys(v);
		}
		return out as T;
	}
	return val as T;
}

// Each editor has its own connection and therefore its own Lean document.
export function connectLean(
	socket: LeanConnection,
	initialCode: string,
	callbacks: Callbacks,
	/** Higher than any version of a connection before this one, so that its answers are not taken for old ones. */
	firstVersion = 1
) {
	const uri = 'file:///Scratch.lean';
	const leanViewUri = 'file:///LeanView.lean';
	let code = initialCode;
	let version = firstVersion;
	let opened = false;
	let disposed = false;
	let nextId = 1;
	// Independent background verification state for the generated Lean view
	let leanViewCode: string | null = null;
	let leanViewVersion = 0;
	let leanViewOpened = false;
	let leanViewDiags: Diagnostic[] = [];
	let pendingLeanViewText: string | null = null;
	let leanViewSessionId: string | undefined;
	let leanViewCheckedVersion = 0;

	// Lean sends session ids as strings because they don't fit in a JavaScript number.
	let sessionId: string | undefined;
	let keepAlive: ReturnType<typeof setInterval> | undefined;
	let diagnostics: Diagnostic[] = [];
	let processing: Processing = [];
	let leanViewProcessing: Processing = [];
	let checkedVersion = 0;
	const pending = new Map<number, ResponseHandler>();
	const atomCache = new Map<string, AtomInfo>();
	const expansionCache = new Map<string, InteractiveStep[]>();

	// What is said about the Lean view always comes with its text, since the page can have changed it.
	const sayLeanViewStatus = (status: LeanViewStatus) =>
		callbacks.onleanviewstatus?.(status, leanViewCode ?? undefined);
	const sayLeanViewDiagnostics = (diags: Diagnostic[]) =>
		callbacks.onleanviewdiagnostics?.(diags, leanViewCode ?? undefined);

	const needsRpc = Boolean(callbacks.ontranslation || callbacks.oninspection);

	function send(method: string, params: unknown, id?: number) {
		if (socket.readyState === WebSocket.OPEN) {
			socket.send(JSON.stringify({ jsonrpc: '2.0', id, method, params }));
		}
	}

	function request(method: string, params: unknown, onresponse: ResponseHandler) {
		const id = nextId++;
		pending.set(id, onresponse);
		send(method, params, id);
		return id;
	}

	const inspectDocument = documentInspector(uri, request, send);
	const inspectLeanView = documentInspector(leanViewUri, request, send, true);

	function stopKeepAlive() {
		clearInterval(keepAlive);
		keepAlive = undefined;
		sessionId = undefined;
		leanViewSessionId = undefined;
	}

	function sendLeanViewCheck(nextLeanText: string) {
		if (disposed || !opened || socket.readyState !== WebSocket.OPEN) {
			pendingLeanViewText = nextLeanText;
			return;
		}
		if (leanViewOpened && leanViewCode === nextLeanText) {
			// The page may have reset its state since, so it hears the result again, whatever that is.
			sayLeanViewDiagnostics(leanViewDiags);
			leanViewCheckedVersion = -1;
			sayLeanViewProgress();
			return;
		}
		leanViewCode = nextLeanText;
		leanViewDiags = [];
		// Until Lean says something about this text
		leanViewProcessing = [{}];
		sayLeanViewDiagnostics([]);
		sayLeanViewStatus('checking');
		if (!leanViewOpened) {
			leanViewOpened = true;
			leanViewVersion = 1;
			send('textDocument/didOpen', {
				textDocument: {
					uri: leanViewUri,
					languageId: 'lean4',
					version: leanViewVersion,
					text: withEngine(leanViewCode)
				}
			});
		} else {
			send('textDocument/didChange', {
				textDocument: { uri: leanViewUri, version: ++leanViewVersion },
				contentChanges: [{ text: withEngine(leanViewCode) }]
			});
		}
	}

	/** Whoever waits for an answer is told when there will be none. */
	const waiting = new Set<() => void>();

	function rpcCall<M extends keyof DistillRpcContract>(
		method: M,
		params: DistillRpcContract[M]['params'],
		/** The document that is asked about: the author's, or the Lean of Code view, which Lean checks by itself. */
		isAboutLeanView = false
	): Promise<DistillRpcContract[M]['result'] | null> {
		const session = isAboutLeanView ? leanViewSessionId : sessionId;
		const versionNow = () => (isAboutLeanView ? leanViewVersion : version);
		return new Promise((answer) => {
			if (disposed || !session || socket.readyState !== WebSocket.OPEN) {
				answer(null);
				return;
			}
			const resolve = (result: DistillRpcContract[M]['result'] | null) => {
				waiting.delete(giveUp);
				answer(result);
			};
			const giveUp = () => resolve(null);
			waiting.add(giveUp);
			const requestedVersion = versionNow();
			request(
				'$/lean/rpc/call',
				{
					textDocument: { uri: isAboutLeanView ? leanViewUri : uri },
					position: { line: 0, character: 0 },
					sessionId: session,
					method,
					params
				},
				({ result, error }) => {
					if (disposed || requestedVersion !== versionNow()) {
						resolve(null);
						return;
					}
					if (error?.code === rpcNeedsReconnect) {
						if (isAboutLeanView) leanViewSessionId = undefined;
						else {
							stopKeepAlive();
							connectRpc();
						}
						resolve(null);
					} else if (error) {
						resolve(null);
					} else {
						resolve(stripOptionKeys<DistillRpcContract[M]['result']>(result));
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
			keepAlive = setInterval(() => {
				if (sessionId) send('$/lean/rpc/keepAlive', { uri, sessionId });
				if (leanViewSessionId)
					send('$/lean/rpc/keepAlive', { uri: leanViewUri, sessionId: leanViewSessionId });
			}, keepAliveMs);
			syncAfterCheck();
		});
	}

	/** Open a session for the Lean of Code view. */
	function connectLeanView(then: (isConnected: boolean) => void) {
		request('$/lean/rpc/connect', { uri: leanViewUri }, ({ result, error }) => {
			if (!disposed && !error && result)
				leanViewSessionId = (result as { sessionId: string }).sessionId;
			then(!disposed && !error && !!result);
		});
	}

	function inspectLeanViewAfterCheck(retriesLeft = 1) {
		const requestedVersion = leanViewVersion;
		const runInspect = () => {
			if (disposed || !leanViewSessionId || requestedVersion !== leanViewVersion) return;
			inspectLeanView(
				leanViewSessionId,
				() => requestedVersion === leanViewVersion,
				({ result, error }) => {
					if (disposed || requestedVersion !== leanViewVersion) return;
					if (error?.code === rpcNeedsReconnect && retriesLeft > 0) {
						leanViewSessionId = undefined;
						inspectLeanViewAfterCheck(retriesLeft - 1);
						return;
					}
					const hasErrDiag = leanViewDiags.some((d) => d.severity === 1);
					if (error || !result) {
						sayLeanViewStatus(hasErrDiag ? 'error' : 'idle');
						return;
					}
					leanViewCheckedVersion = requestedVersion;
					const insp = stripOptionKeys<DocumentInspection>(result);
					const decls = insp.declarations ?? [];
					const anyErr = hasErrDiag || decls.some((d) => d.verification?.status === 'error');
					callbacks.onleanviewinspection?.(insp, leanViewCode ?? undefined);
					sayLeanViewStatus(anyErr ? 'error' : isFullyVerified(insp) ? 'verified' : 'idle');
				}
			);
		};
		if (leanViewSessionId) {
			runInspect();
		} else {
			connectLeanView((isConnected) => {
				if (disposed || requestedVersion !== leanViewVersion) return;
				if (isConnected) return runInspect();
				const hasErrDiag = leanViewDiags.some((d) => d.severity === 1);
				sayLeanViewStatus(hasErrDiag ? 'error' : 'idle');
			});
		}
	}

	// Translate/inspect once Lean has finished checking the current version.
	function syncAfterCheck() {
		if (!sessionId || checkedVersion !== version) return;
		const requestedVersion = version;
		let draft: DocumentInspection | undefined;
		let confirmed: DocumentInspection | undefined;
		const tell = (inspection: DocumentInspection) => {
			setActiveMathSpans(
				inspection.mathSpans ?? [],
				inspection.symbolAtoms ?? [],
				inspection.wordSpans ?? []
			);
			if (inspection.notations) setActiveNotations(inspection.notations);
			callbacks.oninspection?.(inspection, requestedVersion);
			callbacks.ontranslation?.(inspection.lines);
		};
		if (callbacks.oninspection) {
			inspectDocument(
				sessionId,
				() => requestedVersion === version,
				({ result, error }) => {
					if (disposed || requestedVersion !== version) return;
					if (error?.code === rpcNeedsReconnect) {
						stopKeepAlive();
						connectRpc();
					} else if (error || !result) {
						callbacks.oninspection?.(null, requestedVersion);
						callbacks.ontranslation?.(null);
					} else {
						// Without a reference, nothing more can be asked about it.
						const isDraft = 'document' in (result as object) || undefined;
						const inspection = stripOptionKeys<DocumentInspection>(result);
						draft = { ...inspection, isVerified: false, isDraft };
						tell(draft);
					}
				},
				({ result, error }) => {
					if (disposed || requestedVersion !== version || !draft) return;
					if (error?.code === rpcNeedsReconnect) {
						stopKeepAlive();
						connectRpc();
						return;
					}
					// Without an answer, nothing is verified, and nothing more comes.
					const { accounting, isVerified, isLeanOpen } = result
						? stripOptionKeys<Confirmation>(result)
						: { accounting: UNANSWERED, isVerified: false, isLeanOpen: false };
					confirmed = {
						...draft,
						accounting,
						isVerified,
						isDraft: undefined,
						isLeanOpen: isLeanOpen || undefined
					};
					callbacks.oninspection?.(confirmed, requestedVersion);
				},
				({ result, error }) => {
					if (disposed || requestedVersion !== version || !confirmed) return;
					if (error?.code === rpcNeedsReconnect) {
						stopKeepAlive();
						connectRpc();
						return;
					}
					// Without an answer, the Lean stays as it is, and Code view checks it by itself.
					tell(
						result
							? stripOptionKeys<DocumentInspection>(result)
							: { ...confirmed, isLeanOpen: undefined }
					);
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
		for (const giveUp of [...waiting]) giveUp();
		callbacks.onstatus(disconnected(event.reason, callbacks.noConnection));
		callbacks.onleanviewstatus?.('idle');
	};
	socket.onerror = () =>
		callbacks.onstatus(`Unable to connect to Lean. ${callbacks.noConnection ?? ''}`.trim());
	socket.onmessage = (event) => {
		const message = JSON.parse(event.data);
		if (message.id === 0 && !message.method) {
			if (message.error) {
				callbacks.onstatus(`Lean initialization failed: ${message.error.message}`);
				return;
			}
			send('initialized', {});
			send('textDocument/didOpen', {
				textDocument: { uri, languageId: 'lean4', version, text: withEngine(code) }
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
				diagnostics = message.params.diagnostics ?? [];
				callbacks.ondiagnostics(diagnostics);
				if (hasStopped(processing)) sayProgress();
			} else if (message.params.uri === leanViewUri && message.params.version === leanViewVersion) {
				leanViewDiags = message.params.diagnostics ?? [];
				sayLeanViewDiagnostics(leanViewDiags);
				if (hasStopped(leanViewProcessing)) sayLeanViewProgress();
			}
		} else if (message.method === '$/lean/fileProgress') {
			const document = message.params.textDocument;
			if (document.uri === uri && document.version === version) {
				processing = message.params.processing;
				sayProgress();
			} else if (document.uri === leanViewUri && document.version === leanViewVersion) {
				leanViewProcessing = message.params.processing;
				sayLeanViewProgress();
			}
		}
	};

	/** Lean says that it has stopped before it says why, so this waits for a moment. */
	let endedTimer: ReturnType<typeof setTimeout> | undefined;
	function sayProgress() {
		clearTimeout(endedTimer);
		const progress = progressIn(processing, diagnostics, code);
		if (progress === 'ended') {
			endedTimer = setTimeout(() => callbacks.onstatus(ENDED), 500);
			return;
		}
		const done = progress === 'done';
		callbacks.onstatus(done ? 'Done' : 'Checking…');
		if (done && checkedVersion !== version) {
			checkedVersion = version;
			syncAfterCheck();
		}
	}
	function sayLeanViewProgress() {
		const progress = progressIn(leanViewProcessing, leanViewDiags, leanViewCode ?? '');
		// Lean gave up on it, so nothing more is to come.
		if (progress === 'ended') sayLeanViewStatus('idle');
		else if (progress === 'going on') sayLeanViewStatus('checking');
		else if (leanViewCheckedVersion !== leanViewVersion) inspectLeanViewAfterCheck();
	}

	return {
		version: () => version,
		update(nextCode: string): number {
			if (disposed) return version;
			if (nextCode === code) {
				// Already checked, but the page may have reset its state since (e.g. the same document
				// was loaded again): report the result again rather than leaving it waiting.
				if (checkedVersion === version) {
					callbacks.ondiagnostics(diagnostics);
					syncAfterCheck();
				}
				return version;
			}
			code = nextCode;
			atomCache.clear();
			expansionCache.clear();
			clearTimeout(endedTimer);
			processing = [];
			diagnostics = [];
			callbacks.ondiagnostics(diagnostics);
			if (!opened || socket.readyState !== WebSocket.OPEN) return version;
			callbacks.onstatus('Checking…');
			send('textDocument/didChange', {
				textDocument: { uri, version: ++version },
				contentChanges: [{ text: withEngine(code) }]
			});
			return version;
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
			return rpcCall('Distill.goalAt', { line, character });
		},
		/** The same for a place in the Lean of Code view. `null` if Lean does not have `leanText` yet. */
		async goalInLeanView(
			leanText: string,
			line: number,
			character: number
		): Promise<GoalAtResult | null> {
			const ask = async () =>
				leanText === leanViewCode && leanViewSessionId
					? rpcCall('Distill.goalAt', { line, character }, true)
					: null;
			const answer = await ask();
			// A session ends while the computer sleeps, and nothing else asks for a new one as long as the text is the same.
			const isLost = !leanViewSessionId && leanViewCheckedVersion === leanViewVersion;
			if (answer || !isLost || leanText !== leanViewCode || !opened) return answer;
			if (disposed || socket.readyState !== WebSocket.OPEN) return null;
			return (await new Promise<boolean>(connectLeanView)) ? ask() : null;
		},
		/** On-demand hover resolution for a definition, theorem, or tactic atom (cached per version). */
		async resolveAtom(kind: AtomKind, leanName: string, title: string): Promise<AtomInfo | null> {
			const key = `${version}:${kind}:${leanName}:${title}`;
			const cached = atomCache.get(key);
			if (cached) return cached;
			const resolved = await rpcCall('Distill.resolveAtom', { kind, leanName, title });
			if (!resolved) return null;
			atomCache.set(key, resolved);
			return resolved;
		},
		/** The changes that Lean offers for a problem in the source. */
		suggestionsFor(range: Diagnostic['range']): Promise<Suggestion[]> {
			const asked = version;
			return new Promise((resolve) => {
				if (disposed || !opened) return resolve([]);
				request(
					'textDocument/codeAction',
					{
						textDocument: { uri },
						range: { start: range.start, end: range.end ?? range.start },
						context: { diagnostics: [] }
					},
					({ result, error }) =>
						resolve(error || asked !== version ? [] : suggestionsFrom(result, uri))
				);
			});
		},
		/** The details of a step with `hasExpansion`, kept for this version of the text. `null` if Lean has not answered, which is not the same as none. */
		async expandStep(decl: string, stepId: string): Promise<InteractiveStep[] | null> {
			const key = `${version}:${decl}:${stepId}`;
			const cached = expansionCache.get(key);
			if (cached) return cached;
			const steps = await rpcCall('Distill.expandStep', { decl, stepId });
			if (!Array.isArray(steps)) return null;
			expansionCache.set(key, steps);
			return steps;
		},
		/** Per-step bidirectional conversion (`english` or `lean`) via `Distill.convertStep`. */
		async convertStep(
			decl: string,
			stepId: string,
			targetMode: 'english' | 'lean'
		): Promise<ConvertStepResult | null> {
			return rpcCall('Distill.convertStep', { decl, stepId, targetMode });
		},
		dispose() {
			if (disposed) return;
			disposed = true;
			clearTimeout(endedTimer);
			stopKeepAlive();
			pending.clear();
			for (const giveUp of [...waiting]) giveUp();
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
