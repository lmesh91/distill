import type {
	Command,
	FileState,
	GuardState,
	OpenedFile
} from '../../src/lib/platform/platform.ts';

/** What the page and the program around it say to each other. No other file names a channel. */
export const CHANNELS = {
	/** From the page, with a port that everything about this Lean goes through. Closing it ends that Lean. */
	connect: 'lean:connect',
	open: 'file:open',
	reopen: 'file:reopen',
	save: 'file:save',
	export: 'file:export',
	look: 'file:look',
	flush: 'storage:flush',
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
	reopenFile(id: string): Promise<OpenedFile | Problem | undefined>;
	saveFile(
		id: string,
		name: string,
		text: string,
		isElsewhere: boolean
	): Promise<{ name: string } | Problem | undefined>;
	exportFile(name: string, text: string): Promise<{ name: string } | Problem | undefined>;
	lookAtFile(id: string, text: string): Promise<FileState | undefined>;
	/** Write what the page has stored to the disk now, and not some seconds later. */
	flush(): void;
	/** Calls `run` for what is chosen in the menu, until the function that it returns is called. */
	onCommand(run: (command: Command) => void): () => void;
}
