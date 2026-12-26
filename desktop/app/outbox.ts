/** A text that the page has, as the program around it gets it. */
export interface Said {
	id: string;
	version: number;
	source: string;
	isSample: boolean;
}

export interface OutboxOptions {
	/** Ends when the other side has taken it, and fails if it has not. */
	send: (said: Said) => Promise<unknown>;
	/** Something is known to be taken, or not to be. */
	onchange: () => void;
	/** Milliseconds until something that was not taken is sent again. */
	retry?: number;
}

/**
 * The texts that the other side has not taken yet: the newest one of each document, whichever is open now. A text leaves only
 * when the other side says that it has it, when there is a newer one of the same document, or when the author deletes the document.
 *
 * That it has been taken does not say that it is on the disk. `closing.ts` finds that out.
 */
export function createOutbox({ send, onchange, retry = 1000 }: OutboxOptions) {
	interface Waiting extends Said {
		isOnTheWay: boolean;
		hasFailed: boolean;
	}
	const waiting = new Map<string, Waiting>();
	let whenEmpty = Promise.withResolvers<void>();
	let timer: ReturnType<typeof setTimeout> | undefined;

	function leave(id: string) {
		waiting.delete(id);
		if (waiting.size > 0) return;
		whenEmpty.resolve();
		whenEmpty = Promise.withResolvers();
	}

	async function deliver(said: Waiting) {
		if (said.isOnTheWay) return;
		said.isOnTheWay = true;
		const { id, version, source, isSample } = said;
		try {
			await send({ id, version, source, isSample });
			// A newer one can have come meanwhile, and has to be taken itself.
			if (waiting.get(id) === said) leave(id);
		} catch (error) {
			console.error(error);
			said.isOnTheWay = false;
			said.hasFailed = true;
			timer ??= setTimeout(now, retry);
		}
		onchange();
	}

	/** Send everything that is not on its way. */
	function now() {
		clearTimeout(timer);
		timer = undefined;
		for (const said of [...waiting.values()]) void deliver(said);
	}

	return {
		/** The newest text of a document. It is sent with the next `now`. */
		put(said: Said) {
			const hasFailed = waiting.get(said.id)?.hasFailed ?? false;
			waiting.set(said.id, { ...said, hasFailed, isOnTheWay: false });
		},
		now,
		/** Ends when the other side has everything. */
		empty: () => (waiting.size === 0 ? Promise.resolve() : whenEmpty.promise),
		get: (id: string): Said | undefined => waiting.get(id),
		all: (): Said[] => [...waiting.values()],
		/** The documents with a text that could not be sent, and has not been since. */
		failed: () => [...waiting.values()].filter(({ hasFailed }) => hasFailed).map(({ id }) => id),
		/** The author has deleted this document. */
		drop(id: string) {
			if (waiting.has(id)) leave(id);
		}
	};
}
