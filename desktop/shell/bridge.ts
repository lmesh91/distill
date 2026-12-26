import type {
	Command,
	DeskNotice,
	DeskState,
	DraftEntry,
	GuardState,
	Opening
} from '../../src/lib/platform/platform.ts';

/** What the page and the program around it say to each other. No other file names a channel. */
export const CHANNELS = {
	/** From the page, with a port that everything about this Lean goes through. Closing it ends that Lean. */
	connect: 'lean:connect',
	/** The document that is open, and what the page shows of it. */
	opening: 'desk:opening',
	put: 'desk:put',
	/** To the page: what is known of the open document. */
	state: 'desk:state',
	dismiss: 'desk:dismiss',
	list: 'draft:list',
	openDraft: 'draft:open',
	removeDraft: 'draft:remove',
	showDamaged: 'draft:damaged',
	open: 'file:open',
	openFileOf: 'file:open-again',
	dropped: 'file:dropped',
	save: 'file:save',
	export: 'file:export',
	/** To the page: the window is about to close, so it takes no more words. And the answer, when it has said what it shows. */
	closing: 'window:closing',
	readyToClose: 'window:ready',
	/** To the page: the window stays open after all. */
	stay: 'window:stay',
	/** To the page: something was chosen in the menu. */
	command: 'command'
} as const;

export type FromPage =
	| { kind: 'message'; text: string }
	/** The messages after this one are about the document `id`. `isOwn`: its text began here. */
	| { kind: 'document'; id: string; isOwn: boolean }
	/** Text was pasted into the document `id`, from the document `from` or from outside. */
	| { kind: 'pasted'; id: string; from?: string; before: string; after: string }
	/** The person wants this document to be checked although nothing holds it back. */
	| { kind: 'allow' };

export type ToPage =
	| { kind: 'message'; text: string }
	| ({ kind: 'guard' } & GuardState)
	/** The last one, with a reason for the author. */
	| { kind: 'end'; reason: string };

/** Why something did not work, in words for the author. */
export interface Problem {
	problem: string;
}

/** `version` is the last text of the page that this is about. */
export type VersionedState = DeskState & { version: number };

/** All that the page can ask of the program around it. `preload.ts` puts it in `window.distill`. */
export interface Bridge {
	startLean(onmessage: (message: ToPage) => void): { send(message: FromPage): void; stop(): void };
	/** Everything about the author's documents. `documents.ts` is behind it, and knows more than the page. */
	desk: {
		opening(): Opening | undefined;
		/**
		 * The page counts what it says, and `state` gives the number back. Ends when the program has the text, which does not mean that
		 * it is on the disk. `isShown`: it is the document that is open.
		 */
		put(
			id: string,
			version: number,
			source: string,
			isSample: boolean,
			isShown: boolean
		): Promise<void>;
		onState(run: (state: VersionedState) => void): () => void;
		dismiss(notice: DeskNotice): void;
		list(): Promise<DraftEntry[]>;
		openDraft(id: string): Promise<Opening | Problem | undefined>;
		remove(id: string): Promise<void>;
		showDamaged(): void;
		open(): Promise<Opening | Problem | undefined>;
		openFileOf(id: string): Promise<Opening | Problem | undefined>;
		/** The page has a file only if a person has dropped it there, and never learns where it is. */
		openDropped(file: File): Promise<Opening | Problem | undefined>;
		save(
			id: string,
			source: string,
			isElsewhere: boolean
		): Promise<{ name: string } | Problem | undefined>;
		export(name: string, text: string): Promise<{ name: string } | Problem | undefined>;
	};
	/** Calls `hold` before the window closes, which waits until that has ended, and `letGo` if it stays open. */
	onClosing(page: { hold: () => void | Promise<void>; letGo: () => void }): () => void;
	/** Calls `run` for what is chosen in the menu, until the function that it returns is called. */
	onCommand(run: (command: Command) => void): () => void;
}
