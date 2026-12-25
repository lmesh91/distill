/**
 * When it is too late for Lean to be done with a text. A text is a document and its version: that Lean is done with an older version
 * says nothing about the newest one, which can still run for ever.
 */
export function createDeadlines(milliseconds: number, onlate: () => void) {
	const waiting = new Map<string, { version: unknown; timer: NodeJS.Timeout }>();

	function forget(uri: string) {
		clearTimeout(waiting.get(uri)?.timer);
		waiting.delete(uri);
	}
	return {
		/** Lean has got this version, and has nothing more to do with the ones before it. */
		begin(uri: string, version: unknown) {
			forget(uri);
			waiting.set(uri, { version, timer: setTimeout(onlate, milliseconds) });
		},
		/** Lean says that it is done with this version. */
		done(uri: string, version: unknown) {
			if (waiting.has(uri) && waiting.get(uri)!.version === version) forget(uri);
		},
		/** The document is closed. */
		forget,
		stop: () => [...waiting.keys()].forEach(forget),
		isWaiting: () => waiting.size > 0
	};
}
