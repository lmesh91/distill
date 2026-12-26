import type { PageNow, Said } from '../shell/bridge.ts';

export interface OutboxOptions {
	/** Only says what the page has. */
	send: (page: PageNow) => Promise<{ taken: Said['version'][] }>;
	/** The document that the page shows. */
	shown: () => string;
	/** Something is known to be taken, or not to be. */
	onchange: () => void;
	/** Milliseconds until something that was not taken is sent again. */
	retry?: number;
}

/**
 * The texts that the program around the page has not taken yet: the newest one of each document, whichever is open now. A text leaves
 * only when the program says that it has it.
 *
 * Whatever the page asks goes through `ask`, and has these texts with it. The program takes them first and answers then, so it always
 * answers about what the author sees, and nothing here has to be put together from two sides.
 *
 * That a text has been taken does not say that it is on the disk. `closing.ts` finds that out.
 */
export function createOutbox({ send, shown, onchange, retry = 1000 }: OutboxOptions) {
	const waiting = new Map<string, Said>();
	/** The versions that are on their way, so that nobody sends them once more only because something else is new. */
	const onTheWay = new Set<number>();
	const failed = new Set<string>();
	let timer: ReturnType<typeof setTimeout> | undefined;

	/** Distill has the text of an example anyway. */
	const wasRefused = ({ id, isSample }: Said) => void (isSample || failed.add(id));
	const now = (): PageNow => ({ shown: shown(), waiting: [...waiting.values()] });

	async function ask<T extends { taken: number[] }>(
		request: (page: PageNow) => Promise<T>
	): Promise<T> {
		const page = now();
		page.waiting.forEach(({ version }) => onTheWay.add(version));
		let taken: number[] = [];
		try {
			const answer = await request(page);
			taken = answer.taken;
			return answer;
		} finally {
			for (const said of page.waiting) {
				onTheWay.delete(said.version);
				const isTaken = taken.includes(said.version);
				if (!isTaken) wasRefused(said);
				// A newer one can have come meanwhile, and has to be taken itself.
				else if (waiting.get(said.id) === said) {
					waiting.delete(said.id);
					failed.delete(said.id);
				}
			}
			if (waiting.size > 0) timer ??= setTimeout(flush, retry);
			onchange();
		}
	}

	/** Say everything that is not on its way. */
	function flush() {
		clearTimeout(timer);
		timer = undefined;
		if ([...waiting.values()].some(({ version }) => !onTheWay.has(version)))
			ask(send).catch(console.error);
	}

	return {
		/** The newest text of a document. It is sent with the next `flush` or `ask`. */
		put: (said: Said) => void waiting.set(said.id, said),
		ask,
		flush,
		now,
		get: (id: string): Said | undefined => waiting.get(id),
		/** The documents with a text that could not be sent, and has not been since. */
		failed: () => [...failed]
	};
}
