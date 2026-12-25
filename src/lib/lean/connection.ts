/**
 * A connection to a Lean language server, for one editor. Each message is one LSP message as JSON.
 *
 * It is the part of a `WebSocket` that `connectLean` uses, so a socket to the relay is one as it is. The
 * desktop app has another one, to the Lean that it starts itself.
 */
export interface LeanConnection {
	readonly readyState: number;
	onopen: ((event: Event) => void) | null;
	onmessage: ((event: MessageEvent) => void) | null;
	/** `reason` is shown to the author. */
	onclose: ((event: CloseEvent) => void) | null;
	onerror: ((event: Event) => void) | null;
	send(message: string): void;
	close(): void;
}
