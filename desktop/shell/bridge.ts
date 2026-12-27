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
	openGiven: 'file:given',
	save: 'file:save',
	export: 'file:export',
	/** A page has begun, and hears what it is asked from here on. */
	begun: 'window:begun',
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

/** A text of a document. The page counts its texts, over all documents. */
export interface Said {
	id: string;
	version: number;
	source: string;
	/** Distill has this text anyway, so nobody would miss it. */
	isSample: boolean;
}

/**
 * What the page has. It comes with everything that the page asks, and the program takes it before it answers. Electron keeps the order of
 * the messages of one page, so a text never arrives after a newer one.
 */
export interface PageNow {
	/** The document that it shows. */
	shown: string;
	/** The newest text of each document that the program has not said to have. */
	waiting: Said[];
}

/** `taken`: the versions that the program has now. That does not mean that they are on the disk. */
export interface Answer<T> {
	taken: number[];
	value: T;
}
type Ask<Values extends unknown[], T> = (page: PageNow, ...values: Values) => Promise<Answer<T>>;

/** All that the page can ask of the program around it. `preload.ts` puts it in `window.distill`. */
export interface Bridge {
	/** Whether the app was started with a folder for its data, as the tests do. */
	isTested: boolean;
	startLean(onmessage: (message: ToPage) => void): { send(message: FromPage): void; stop(): void };
	/** Everything about the author's documents. `documents.ts` is behind it, and knows more than the page. */
	desk: {
		opening(): Opening | undefined;
		/** Only says what the page has. */
		put: Ask<[], void>;
		/** Gives the number of the last text that this is about. */
		onState(run: (state: VersionedState) => void): () => void;
		dismiss(notice: DeskNotice): void;
		list: Ask<[], DraftEntry[] | Problem>;
		openDraft: Ask<[id: string], Opening | Problem | undefined>;
		remove: Ask<[id: string], void | Problem>;
		showDamaged(): void;
		open: Ask<[], Opening | Problem | undefined>;
		openFileOf: Ask<[id: string], Opening | Problem | undefined>;
		/** The page has a file only if a person has dropped it there, and never learns where it is. */
		openDropped: Ask<[file: File], Opening | Problem | undefined>;
		/** The file that the system has asked the app to open, if any. */
		openGiven: Ask<[], Opening | Problem | undefined>;
		save: Ask<
			[id: string, source: string, isElsewhere: boolean],
			{ name: string } | Problem | undefined
		>;
		export: Ask<[name: string, text: string], { name: string } | Problem | undefined>;
	};
	/** Calls `hold` before the window closes, which waits for what the page has, and `letGo` if it stays open. */
	onClosing(page: { hold: () => Promise<PageNow>; letGo: () => void }): () => void;
	/** Calls `run` for what is chosen in the menu, until the function that it returns is called. */
	onCommand(run: (command: Command) => void): () => void;
}
