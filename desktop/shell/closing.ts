import { setTimeout } from 'node:timers/promises';

export interface Lost {
	id: string;
	title: string;
}

export interface ClosingOptions {
	/** The page takes no more words from now on, and says what it shows. Ends when it has, or when there is no page any more. */
	holdPage: () => Promise<'said' | 'gone'>;
	/** The page has crashed before it could say its last words. */
	askAboutCrash: () => Promise<'stay' | 'close'>;
	/** Grows with every text that the page says. */
	changes: () => number;
	/** Ends when every file is saved that the person wanted to save. */
	filesAreSaved: () => Promise<unknown>;
	/** Ends when nothing is left that the person has asked for, such as "Save as…", with the questions that belong to it. */
	requestsAreDone: () => Promise<unknown>;
	/** Whether something of that kind is not done yet. */
	hasRequests: () => boolean;
	/** Whether something of that kind was not done after this time of `performance.now()`, since they changed their mind or it did not work. */
	hasFailedSince: (time: number) => boolean;
	/** Ends when every draft is written, or cannot be. */
	draftsAreWritten: () => Promise<unknown>;
	/** The documents whose last text is nowhere but here, after a look at the files. */
	lost: () => Promise<Lost[]>;
	/** The same if the files do not answer: those without a draft that has everything. */
	lostWithoutFiles: () => Lost[];
	askAboutLoss: (lost: Lost[]) => Promise<'save' | 'discard' | 'cancel'>;
	/** Whether it is in a file now. */
	save: (id: string) => Promise<boolean>;
	/**
	 * The page does not answer, or a file takes very long, such as over a network. `close`: the person closes without it, and knows what
	 * that can cost. The signal says that the question is settled, since the answer has come.
	 */
	askToWait: (what: Awaited, signal: AbortSignal) => Promise<'wait' | 'stay' | 'close'>;
	/** The person is just being asked something, such as where to save. That takes as long as it takes. */
	isAsking: () => boolean;
	/** Ends when it has taken so long that the person is asked. */
	takesLong?: (what: Awaited) => Promise<unknown>;
}

export type Awaited = 'page' | 'files';

/** The person wants to go on with the document. */
class Stay extends Error {}

const late = Symbol('late');
const patience = { page: 2000, files: 10_000 };
/** The page is held, so its text only changes in between if it does not do what it should. */
const most = 20;

/**
 * Whether the window can close now. It can in two cases: everything that the page has said last is known to be on the disk, or the person
 * has agreed to lose what is not. Nothing else is a reason, and an error is none: then this throws, and the window stays open.
 *
 * Three rules keep it so. Nothing is waited for but in `waitFor`, so the person can always go back or close, whatever hangs. What the
 * person has asked for comes first, and if they cancel it, they stay. And the last that happens before `true` is that the page answers
 * and has nothing new.
 */
export async function mayClose(options: ClosingOptions): Promise<boolean> {
	const { changes, hasFailedSince, lostWithoutFiles, askAboutLoss, askToWait } = options;
	const since = performance.now();
	const takesLong = options.takesLong ?? ((what) => setTimeout(patience[what]));
	/** What the person does not want to wait for any longer. */
	const isGivenUp = { page: false, files: false };

	/** What comes out of it, or nothing if the person gives up on it. */
	async function waitFor<T>(what: Awaited, start: () => Promise<T>): Promise<T | undefined> {
		if (isGivenUp[what]) return undefined;
		const settled = new AbortController();
		const { promise: result, resolve, reject } = Promise.withResolvers<T>();
		const run = () => void start().then(resolve, reject);
		run();
		// Whoever waits for it hears of an error, and if nobody does any more, it is none.
		result.catch(() => {}).finally(() => settled.abort());
		for (;;) {
			const first = await Promise.race([result, takesLong(what).then(() => late)]);
			if (first !== late) return first as T;
			if (what === 'files' && options.isAsking()) continue;
			const choice = await askToWait(what, settled.signal);
			if (settled.signal.aborted) return result;
			if (choice === 'stay') throw new Stay();
			if (choice === 'close') {
				isGivenUp[what] = true;
				return undefined;
			}
			// A page that was not there yet has not heard the question.
			if (what === 'page') run();
		}
	}
	/** Whether the page has said what it shows since it was held for the first time. What comes later is only what it should not do. */
	let hasSaid = false;
	async function hold() {
		const answer = await waitFor('page', options.holdPage);
		if (answer === 'said') hasSaid = true;
		if (answer !== 'gone' || hasSaid) return;
		if ((await options.askAboutCrash()) === 'stay') throw new Stay();
		isGivenUp.page = true;
	}

	try {
		for (let round = 1; ; round++) {
			await hold();
			// Whatever is written from here on has at least this.
			const said = changes();
			await waitFor('files', options.requestsAreDone);
			// They have cancelled, or have to read what went wrong.
			if (!isGivenUp.files && hasFailedSince(since)) return false;
			await waitFor('files', options.filesAreSaved);
			await waitFor('files', options.draftsAreWritten);
			const left = (await waitFor('files', options.lost)) ?? lostWithoutFiles();
			if (left.length > 0) {
				const choice = await askAboutLoss(left);
				if (choice !== 'save') return choice === 'discard';
				isGivenUp.files = false;
				for (const { id } of left)
					if ((await waitFor('files', () => options.save(id))) === false) return false;
				// What was saved is looked at like everything else.
				continue;
			}
			await hold();
			// Nothing has come since then, so all of it is on the disk.
			const isIdle = isGivenUp.files || !options.hasRequests();
			if (changes() === said && isIdle) return isGivenUp.files || !hasFailedSince(since);
			if (round % most > 0) continue;
			const choice = await askToWait('page', new AbortController().signal);
			if (choice !== 'wait') return choice === 'close';
		}
	} catch (error) {
		if (error instanceof Stay) return false;
		throw error;
	}
}
