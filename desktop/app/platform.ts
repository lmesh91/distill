import type { LeanConnection } from '$lib/lean/connection';
import type { Guard, GuardState, Platform } from '$lib/platform/platform';
import type { Bridge, FromPage, Problem } from '../shell/bridge';

declare global {
	interface Window {
		distill: Bridge;
	}
}

let state: GuardState = { protection: 'checking', isHeld: false };
const listeners = new Set<(state: GuardState) => void>();
let tell: ((message: FromPage) => void) | undefined;
let shown: FromPage | undefined;

function setState(next: GuardState) {
	state = next;
	listeners.forEach((run) => run(state));
}

/** The program around the page decides, and this passes on what both say. */
export const guard: Guard = {
	show(id, isOwn) {
		shown = { kind: 'document', id, isOwn };
		tell?.(shown);
	},
	pasted: (id, from, before, after) => tell?.({ kind: 'pasted', id, from, before, after }),
	allow: () => tell?.({ kind: 'allow' }),
	subscribe(run) {
		listeners.add(run);
		run(state);
		return () => listeners.delete(run);
	}
};

/** The Lean that the app starts. It takes messages as soon as it is started. */
function startLean(): LeanConnection {
	let readyState: number = WebSocket.CONNECTING;
	setState({ protection: 'checking', isHeld: false });
	const lean = window.distill.startLean((message) => {
		if (readyState === WebSocket.CLOSED) return;
		if (message.kind === 'message')
			connection.onmessage?.(new MessageEvent('message', { data: message.text }));
		else if (message.kind === 'guard') setState(message);
		else {
			readyState = WebSocket.CLOSED;
			setState({ ...state, isHeld: false });
			connection.onclose?.(new CloseEvent('close', { reason: message.reason }));
		}
	});
	tell = lean.send;
	if (shown) lean.send(shown);
	const connection: LeanConnection = {
		get readyState() {
			return readyState;
		},
		onopen: null,
		onmessage: null,
		onclose: null,
		onerror: null,
		send: (text) => lean.send({ kind: 'message', text }),
		close() {
			readyState = WebSocket.CLOSED;
			if (tell === lean.send) {
				tell = undefined;
				setState({ ...state, isHeld: false });
			}
			lean.stop();
		}
	};
	queueMicrotask(() => {
		if (readyState !== WebSocket.CONNECTING) return;
		readyState = WebSocket.OPEN;
		connection.onopen?.(new Event('open'));
	});
	return connection;
}

async function orThrow<T extends object>(
	result: Promise<T | Problem | undefined>
): Promise<T | undefined> {
	const value = await result;
	if (value && 'problem' in value) throw new Error(value.problem);
	return value as T | undefined;
}

/** What the page keeps, as a browser would have it. The program around it writes it to files. */
function createStorage(): ReturnType<Platform['drafts']> {
	const values = new Map(window.distill.drafts.all());
	return {
		get length() {
			return values.size;
		},
		key: (index) => [...values.keys()][index] ?? null,
		getItem: (key) => values.get(key) ?? null,
		setItem(key, value) {
			values.set(key, value);
			window.distill.drafts.set(key, value);
		},
		removeItem(key) {
			values.delete(key);
			window.distill.drafts.remove(key);
		}
	};
}
let storage: ReturnType<typeof createStorage> | undefined;
const lasting = () => (storage ??= createStorage());

/** The app: Lean runs on this computer, files are the author's own, and there is one window. */
export const desktop: Platform = {
	connectToLean: startLean,
	noConnection: '',
	guard,
	files: {
		async open() {
			const file = await orThrow(window.distill.openFile());
			return file && { read: async () => file };
		},
		save: ({ id, name, text }, isElsewhere = false) =>
			orThrow(window.distill.saveFile(id, name, text, isElsewhere)),
		export: (name, text) => orThrow(window.distill.exportFile(name, text)),
		kept: {
			look: (id, text) => orThrow(window.distill.lookAtFile(id, text)),
			dropped: (file) => orThrow(window.distill.openDropped(file)),
			reopen: (id) => orThrow(window.distill.reopenFile(id))
		}
	},
	drafts: lasting,
	onDraftProblem: (run) => window.distill.drafts.onProblem(run),
	// The app goes on with the same document when it is opened again.
	openDraft: lasting,
	keeper: { name: 'Distill', where: 'on this computer' },
	onClosing: (run) => window.distill.onClosing(run),
	onCommand: (run) => window.distill.onCommand(run)
};
