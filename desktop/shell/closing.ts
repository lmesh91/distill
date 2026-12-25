import { setTimeout } from 'node:timers/promises';
import type { OpenAtClosing } from '../../src/lib/platform/platform.ts';

export interface ClosingOptions {
	/** Has the page write down what it has, or save the document, and say how the open document is then. */
	askPage: (what: 'keep' | 'save') => Promise<OpenAtClosing>;
	/** Ends when every file is saved that the person wanted to save. */
	filesAreSaved: () => Promise<void>;
	/** Writes the drafts. The names of the documents that this did not work for. */
	writeDrafts: () => Promise<string[]>;
	/** The text of the author is nowhere but in the window: that of the open document, or only that of others. */
	askAboutLoss: (whose: 'open' | 'others') => Promise<'save' | 'discard' | 'cancel'>;
	/** Saving takes very long, such as over a network. */
	askToWait: () => Promise<boolean>;
	/** Milliseconds, after which a page that does not answer is not waited for, and after which the person is asked. */
	patience?: { page: number; files: number };
}

const late = Symbol('late');

/** Whether the window can close now without losing anything that the person has not agreed to lose. */
export async function mayClose({
	askPage,
	filesAreSaved,
	writeDrafts,
	askAboutLoss,
	askToWait,
	patience = { page: 2000, files: 10_000 }
}: ClosingOptions): Promise<boolean> {
	/** `undefined` if the person does not want to wait any longer. */
	async function waitFor<T>(what: Promise<T>): Promise<T | undefined> {
		for (;;) {
			const result = await Promise.race([what, setTimeout(patience.files, late)]);
			if (result !== late) return result;
			if (!(await askToWait())) return undefined;
		}
	}
	// The page can hang. What it has written so far is safe then, and it cannot write more.
	let open = await Promise.race([
		askPage('keep'),
		setTimeout(patience.page, { draftId: '', isInFile: false })
	]);
	for (;;) {
		await waitFor(filesAreSaved());
		const unwritten = (await waitFor(writeDrafts())) ?? [];
		// The draft of a document that is in its file is no loss.
		const lost = unwritten.filter((id) => !(open.isInFile && id === open.draftId));
		if (lost.length === 0) return true;
		const choice = await askAboutLoss(open.isInFile ? 'others' : 'open');
		if (choice !== 'save') return choice === 'discard';
		open = await askPage('save');
		if (!open.isInFile) return false;
	}
}
