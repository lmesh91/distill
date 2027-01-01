/**
 * Notices when the author stops for a moment after writing something: that is when it helps to see what is left to
 * show. Whoever only reads is not interrupted, and neither is whoever goes on.
 */
export interface Pause {
	/** The author changed the text. */
	edited(): void;
	dispose(): void;
}

export function createPause(options: {
	onchange: (isPausing: boolean) => void;
	delayMs?: number;
}): Pause {
	const { onchange, delayMs = 2000 } = options;
	let timer: ReturnType<typeof setTimeout> | undefined;
	return {
		edited() {
			clearTimeout(timer);
			onchange(false);
			timer = setTimeout(() => onchange(true), delayMs);
		},
		dispose() {
			clearTimeout(timer);
		}
	};
}
