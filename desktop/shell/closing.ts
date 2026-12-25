import { setTimeout } from 'node:timers/promises';

export interface Lost {
	id: string;
	title: string;
}

export interface ClosingOptions {
	/** The page takes no more words from now on, and says what it shows. Ends when it has. */
	holdPage: () => Promise<unknown>;
	/** Grows with every text that the page says. */
	changes: () => number;
	/** Ends when every file is saved that the person wanted to save. */
	filesAreSaved: () => Promise<unknown>;
	/** Ends when every draft is written, or cannot be. */
	draftsAreWritten: () => Promise<unknown>;
	/** The documents whose last text is nowhere but here. */
	lost: () => Promise<Lost[]>;
	askAboutLoss: (lost: Lost[]) => Promise<'save' | 'discard' | 'cancel'>;
	/** Whether it is in a file now. */
	save: (id: string) => Promise<boolean>;
	/** The page does not answer, or saving takes very long, such as over a network. `false`: the person closes anyway, and knows what that can cost. */
	askToWait: (what: 'page' | 'files') => Promise<boolean>;
	/** Milliseconds, after which the person is asked. */
	patience?: { page: number; files: number };
}

const late = Symbol('late');
/** The page is held, so its text only changes in between if it does not do what it should. */
const most = 20;

/**
 * Whether the window can close now. It can in two cases: everything that the page has said last is known to be on the disk, or the person
 * has agreed to lose what is not. Nothing else is a reason, and an error is none: then this throws, and the window stays open.
 */
export async function mayClose({
	holdPage,
	changes,
	filesAreSaved,
	draftsAreWritten,
	lost,
	askAboutLoss,
	save,
	askToWait,
	patience = { page: 2000, files: 10_000 }
}: ClosingOptions): Promise<boolean> {
	/** `false` if the person does not want to wait any longer. */
	async function waitFor(what: Promise<unknown>, kind: 'page' | 'files'): Promise<boolean> {
		for (;;) {
			if ((await Promise.race([what, setTimeout(patience[kind], late)])) !== late) return true;
			if (!(await askToWait(kind))) return false;
		}
	}
	/** Whether the person has agreed to close without the last words of the page. */
	let isPageGivenUp = false;
	for (let round = 0; ; round++) {
		if (!isPageGivenUp) isPageGivenUp = !(await waitFor(holdPage(), 'page'));
		// Whatever is written from here on has at least this.
		const said = changes();
		await waitFor(filesAreSaved(), 'files');
		await waitFor(draftsAreWritten(), 'files');
		const left = await lost();
		if (left.length > 0) {
			const choice = await askAboutLoss(left);
			if (choice !== 'save') return choice === 'discard';
			for (const { id } of left) if (!(await save(id))) return false;
			// What was saved is looked at like everything else.
			continue;
		}
		// Nothing has come since then, so all of it is on the disk.
		if (changes() === said || isPageGivenUp) return true;
		if (round >= most) isPageGivenUp = !(await askToWait('page'));
	}
}
