/** The status of an editor that has lost its connection. `reason` is in words for the author. */
export const disconnected = (reason: string, advice = '') =>
	reason ? `Disconnected: ${reason}` : `Disconnected. ${advice}`.trim();

/** Why the connection was lost, if somebody knows. */
export function reasonIn(status: string): string | undefined {
	const start = 'Disconnected: ';
	return status.startsWith(start) ? status.slice(start.length) : undefined;
}

export const isDisconnected = (status: string) => status.startsWith('Disconnected');

/** The status of an editor whose author has told Lean to stop. */
export const STOPPED = 'Stopped';

/**
 * Whether Lean is there, and has said all or will say more. Any other status is the end of it, whatever it says, so that a page can wait only for what
 * can still come.
 */
export const isAtWork = (status: string) =>
	['Connecting…', 'Checking…', 'Done', 'Ready'].includes(status);
