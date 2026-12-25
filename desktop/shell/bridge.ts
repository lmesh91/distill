import type {
	Command,
	DraftProblem,
	FileState,
	GuardState,
	OpenAtClosing,
	OpenedFile
} from '../../src/lib/platform/platform.ts';

/** What the page and the program around it say to each other. No other file names a channel. */
export const CHANNELS = {
	/** From the page, with a port that everything about this Lean goes through. Closing it ends that Lean. */
	connect: 'lean:connect',
	open: 'file:open',
	reopen: 'file:reopen',
	dropped: 'file:dropped',
	save: 'file:save',
	export: 'file:export',
	look: 'file:look',
	readDrafts: 'drafts:read',
	setDraft: 'drafts:set',
	removeDraft: 'drafts:remove',
	/** To the page: drafts cannot be written, or can be again. */
	draftProblem: 'drafts:problem',
	/** To the page: the window is about to close. And its answer. */
	closing: 'window:closing',
	readyToClose: 'window:ready',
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

/** All that the page can ask of the program around it. `preload.ts` puts it in `window.distill`. */
export interface Bridge {
	startLean(onmessage: (message: ToPage) => void): { send(message: FromPage): void; stop(): void };
	openFile(): Promise<OpenedFile | Problem | undefined>;
	/** The page has a file only if a person has dropped it there, and never learns where it is. */
	openDropped(file: File): Promise<OpenedFile | Problem | undefined>;
	reopenFile(id: string): Promise<OpenedFile | Problem | undefined>;
	saveFile(
		id: string,
		name: string,
		text: string,
		isElsewhere: boolean
	): Promise<{ name: string } | Problem | undefined>;
	exportFile(name: string, text: string): Promise<{ name: string } | Problem | undefined>;
	lookAtFile(id: string, text: string): Promise<FileState | undefined>;
	/** What the page keeps. The program has it in memory at once, and on the disk soon after. */
	drafts: {
		all(): [key: string, value: string][];
		set(key: string, value: string): void;
		remove(key: string): void;
		onProblem(run: (problem: DraftProblem | undefined) => void): () => void;
	};
	/** Calls `run` before the window closes, which waits for its answer. */
	onClosing(run: (what: 'keep' | 'save') => Promise<OpenAtClosing>): () => void;
	/** Calls `run` for what is chosen in the menu, until the function that it returns is called. */
	onCommand(run: (command: Command) => void): () => void;
}
