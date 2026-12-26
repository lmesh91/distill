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
