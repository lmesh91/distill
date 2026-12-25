import { setTimeout } from 'node:timers/promises';

export interface Lost {
	id: string;
	title: string;
}

export interface ClosingOptions {
	/** Has the page say what it shows. Ends when it has. */
	askPage: () => Promise<unknown>;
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
	/** The page does not answer, or saving takes very long, such as over a network. */
	askToWait: (what: 'page' | 'files') => Promise<boolean>;
	/** Milliseconds, after which the person is asked. */
	patience?: { page: number; files: number };
}

const late = Symbol('late');

/** Whether the window can close now without losing anything that the person has not agreed to lose. */
export async function mayClose({
	askPage,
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
	/** What the page had said when everything was written. */
	let written = -1;
	// The person can go on typing while this waits. Someone who never stops does not keep the window open.
	for (let round = 0; round < 20; round++) {
		const hasAnswered = await waitFor(askPage(), 'page');
		if (changes() === written) return true;
		written = changes();
		await waitFor(filesAreSaved(), 'files');
		await waitFor(draftsAreWritten(), 'files');
		const left = await lost();
		if (left.length > 0) {
			const choice = await askAboutLoss(left);
			if (choice !== 'save') return choice === 'discard';
			for (const { id } of left) if (!(await save(id))) return false;
			written = -1;
		}
		if (!hasAnswered) return true;
	}
	return true;
}
