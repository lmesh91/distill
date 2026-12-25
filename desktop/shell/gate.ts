/**
 * The one place where text goes to Lean, which runs the programs in it.
 *
 * Every text belongs to a document. If that document may not run, its text stays here, and Lean hears nothing about
 * it. When it may, Lean gets the newest text, and then what was asked about it in the meantime.
 */

interface Message {
	id?: unknown;
	method?: unknown;
	params?: {
		uri?: unknown;
		textDocument?: { uri?: unknown; version?: unknown; text?: unknown };
	} & {
		contentChanges?: { text?: unknown; range?: unknown }[];
	};
}

interface Held {
	document: string | undefined;
	version: unknown;
	text: string;
	/** Requests for a session, which the page makes once and needs afterwards. */
	questions: string[];
}

export interface GateCallbacks {
	mayRun: (document: string | undefined, text: string) => boolean;
	/** Lean gets a text, and has to do with it from now on. */
	ontext: (uri: string, version: unknown) => void;
	/** Lean has nothing to do with it any more. */
	onclosed: (uri: string) => void;
	toLean: (message: string) => void;
	toPage: (message: string) => void;
	/** A text is held or let through. */
	onchange: () => void;
}

/** The whole text that a message brings, or nothing if it brings none. Throws for a part of a text. */
function textIn({ method, params }: Message): string | undefined {
	if (method !== 'textDocument/didOpen' && method !== 'textDocument/didChange') return undefined;
	const changes = params?.contentChanges;
	const text =
		method === 'textDocument/didOpen'
			? params?.textDocument?.text
			: changes?.length === 1 && changes[0].range === undefined
				? changes[0].text
				: undefined;
	if (typeof text !== 'string') throw new Error('A document is only sent as a whole');
	return text;
}

export function createGate({ mayRun, ontext, onclosed, toLean, toPage, onchange }: GateCallbacks) {
	let document: string | undefined;
	const open = new Set<string>();
	const held = new Map<string, Held>();

	function letThrough(uri: string, { version, text, questions }: Held) {
		held.delete(uri);
		const message = open.has(uri)
			? {
					method: 'textDocument/didChange',
					params: { textDocument: { uri, version }, contentChanges: [{ text }] }
				}
			: {
					method: 'textDocument/didOpen',
					params: { textDocument: { uri, languageId: 'lean4', version, text } }
				};
		open.add(uri);
		ontext(uri, version);
		toLean(JSON.stringify({ jsonrpc: '2.0', ...message }));
		questions.forEach(toLean);
	}

	return {
		/** The texts that come after this belong to `id`. */
		show(id: string) {
			document = id;
		},
		/** A message from the page. Throws if it is none. */
		receive(json: string) {
			const message = JSON.parse(json) as Message | null;
			if (typeof message !== 'object' || message === null) throw new Error('Expected a message');
			const { method, params, id } = message;
			const uri = params?.textDocument?.uri ?? params?.uri;
			const text = textIn(message);
			if (typeof uri !== 'string') {
				if (text !== undefined) throw new Error('A document has a name');
				return toLean(json);
			}
			const waiting = held.get(uri);
			if (text !== undefined) {
				const next: Held = {
					document,
					version: params?.textDocument?.version,
					text,
					questions: waiting?.questions ?? []
				};
				if (mayRun(document, text)) letThrough(uri, next);
				else held.set(uri, next);
				return onchange();
			}
			if (method === 'textDocument/didClose') {
				held.delete(uri);
				if (open.delete(uri)) {
					onclosed(uri);
					toLean(json);
				}
				return onchange();
			}
			if (!waiting) return toLean(json);
			// An answer now would be about an older text.
			if (method === '$/lean/rpc/connect') waiting.questions.push(json);
			else if (id !== undefined) {
				const error = { code: -32801, message: 'The document is not checked' };
				toPage(JSON.stringify({ jsonrpc: '2.0', id, error }));
			} else if (open.has(uri)) toLean(json);
		},
		/** Look again, since a document may run now. */
		review() {
			for (const [uri, text] of [...held])
				if (mayRun(text.document, text.text)) letThrough(uri, text);
			onchange();
		},
		isHeld: () => held.size > 0,
		document: () => document
	};
}
