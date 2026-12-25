/** The status of an editor that has lost its connection. `reason` is in words for the author. */
export const disconnected = (reason: string, advice = '') =>
	reason ? `Disconnected: ${reason}` : `Disconnected. ${advice}`.trim();

export const isDisconnected = (status: string) => status.startsWith('Disconnected');

/** The status of an editor whose author has told Lean to stop. */
export const STOPPED = 'Stopped';
