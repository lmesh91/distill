import type { LeanConnection } from '$lib/lean/connection';
import type { Platform } from '$lib/platform/platform';
import type { Bridge, Problem } from '../shell/bridge';

declare global {
	interface Window {
		distill: Bridge;
	}
}

/** The Lean that the app starts. It takes messages as soon as it is started. */
function startLean(): LeanConnection {
	let readyState: number = WebSocket.CONNECTING;
	const lean = window.distill.startLean(
		(data) => connection.onmessage?.(new MessageEvent('message', { data })),
		(reason) => {
			readyState = WebSocket.CLOSED;
			connection.onclose?.(new CloseEvent('close', { reason }));
		}
	);
	const connection: LeanConnection = {
		get readyState() {
			return readyState;
		},
		onopen: null,
		onmessage: null,
		onclose: null,
		onerror: null,
		send: lean.send,
		close() {
			readyState = WebSocket.CLOSED;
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

function orThrow<T extends object>(result: T | Problem | undefined): T | undefined {
	if (result && 'problem' in result) throw new Error(result.problem);
	return result;
}

/** What the page stores, written to the disk at once, so that a crash takes nothing with it. */
const lasting = {
	get length() {
		return localStorage.length;
	},
	key: (index: number) => localStorage.key(index),
	getItem: (key: string) => localStorage.getItem(key),
	setItem(key: string, value: string) {
		localStorage.setItem(key, value);
		window.distill.flush();
	},
	removeItem: (key: string) => localStorage.removeItem(key)
};

/** The app: Lean runs on this computer, files are the author's own, and there is one window. */
export const desktop: Platform = {
	connectToLean: startLean,
	files: {
		hasPlaces: true,
		open: async () => orThrow(await window.distill.openFile()),
		save: async (name, text, place) => orThrow(await window.distill.saveFile(name, text, place))
	},
	drafts: () => lasting,
	// The app goes on with the same document when it is opened again.
	openDraft: () => lasting,
	keeper: { name: 'This computer', where: 'on this computer' },
	onCommand: (run) => window.distill.onCommand(run)
};
