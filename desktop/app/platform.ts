import type { LeanConnection } from '$lib/lean/connection';
import type { Guard, GuardState, Platform } from '$lib/platform/platform';
import type { Bridge, FromPage } from '../shell/bridge';
import { createAppDesk } from './desk';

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

/** The app: Lean runs on this computer, files are the author's own, and there is one window. */
export const desktop: Platform = {
	connectToLean: startLean,
	noConnection: '',
	guard,
	get isTested() {
		return window.distill.isTested;
	},
	createDesk: () => createAppDesk(window.distill),
	onCommand: (run) => window.distill.onCommand(run)
};
