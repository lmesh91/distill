import type { Desk, Opening } from './platform.ts';

/** What the page shows. */
export interface Shown {
	/** Empty before the page has begun. */
	id: string;
	source: string;
	/** Distill has this text anyway, so nobody would miss it. */
	isSample: boolean;
}

/**
 * When the page and the desk speak to each other. The desk hears of everything that the author has written, and of nothing
 * else: a text that the page still shows, but that the desk has just replaced, would come back as if it were new.
 */
export function createShowing(
	desk: Pick<Desk, 'put' | 'keep' | 'stay'>,
	page: { now(): Shown; show(opening: Opening): void }
) {
	/** Every wish of the author to see something has a number. */
	let wishes = 0;
	/** The newest wish that came true */
	let newest = 0;

	/** `isLeaving`: the page is about to show something else, so this does not wait for a pause. */
	function say(isLeaving = false) {
		const { id, source, isSample } = page.now();
		if (!id) return;
		desk.put(id, source, isSample);
		if (isLeaving) desk.keep();
	}

	function show(opening: Opening, wish = ++wishes) {
		newest = wish;
		// A newer version of the same document takes the place of the old one, which the desk knows.
		if (opening.id !== page.now().id) say(true);
		page.show(opening);
		say();
	}

	return {
		say,
		show: (opening: Opening) => show(opening),
		/**
		 * Show what somebody has asked the desk for, if they did not change their mind: a file can be slow, and what they began
		 * or opened after it stays.
		 */
		async ask(what: () => Promise<Opening | undefined> | Opening | undefined): Promise<void> {
			say(true);
			const wish = ++wishes;
			const before = page.now();
			const opening = await what();
			if (!opening) return;
			if (wish < newest) return desk.stay?.();
			const now = page.now();
			// The author has gone on writing in the same document meanwhile.
			const isWrittenIn = now.id === before.id && now.source !== before.source;
			if (opening.id === now.id && isWrittenIn) return;
			show(opening, wish);
		}
	};
}
