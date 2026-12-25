import { createContext } from 'svelte';
import type { LeanConnection } from '../lean/connection.ts';

/** A file as it was read. */
export interface OpenedFile {
	name: string;
	text: string;
	/** A name for the document, where someone else keeps account of it. Its draft has the same. */
	id?: string;
	/** The documents that have come from this file before. Their drafts can have something that is not in it. */
	others?: string[];
}

/** A file that the author has chosen, and that is not read yet. */
export interface ChosenFile {
	/** Fails with words for the author. */
	read(): Promise<OpenedFile>;
}

/** How a document and its file are to each other. */
export interface FileState {
	/** The document is as it was read or saved last. */
	isSaved: boolean;
	/** Another program has written to the file since. */
	isChanged: boolean;
	/** The file is not where it was. */
	isMissing: boolean;
}

/** The author's own files. An error is in words for the author, and `undefined` means that they chose nothing. */
export interface Files {
	open(): Promise<ChosenFile | undefined>;
	/** Writes the document to its file, or to another one that the author chooses. */
	save(
		document: { id: string; name: string; text: string },
		isElsewhere?: boolean
	): Promise<{ name: string } | undefined>;
	/** Writes something that is not the document. */
	export(name: string, text: string): Promise<{ name: string } | undefined>;
	/** Where a document stays with its file: a browser only gives a copy, and has none of these. */
	kept?: {
		look(id: string, text: string): Promise<FileState | undefined>;
		/** What is in the file now, as another document. */
		reopen(id: string): Promise<OpenedFile | undefined>;
		/** A file that was dropped on the window. */
		dropped(file: File): Promise<OpenedFile | undefined>;
	};
}

/**
 * Whether Lean is kept away from the author's files: in a `sandbox`, by `none`, or `unknown` if that could not be found
 * out.
 */
export type Protection = 'checking' | 'sandbox' | 'none' | 'unknown';

export interface GuardState {
	protection: Protection;
	/** Lean does not get the text that is open, because of where it is from. */
	isHeld: boolean;
	/** Something was pasted into it from outside. Otherwise it came from a file. */
	isPasted?: boolean;
}

/** Decides which documents Lean may see. Lean runs the programs in a document when it checks it. */
export interface Guard {
	/** What goes to Lean after this is the document `id`. `isOwn`: its text began here, and not in a file. */
	show(id: string, isOwn: boolean): void;
	/**
	 * The next text of the document `id` has something in it that was pasted: from the document `from`, or from outside of
	 * the app.
	 */
	pasted(id: string, from: string | undefined, before: string, after: string): void;
	/** The author wants the document to be checked anyway. */
	allow(): void;
	/** Calls `run` now and after each change, until the function that it returns is called. */
	subscribe(run: (state: GuardState) => void): () => void;
}

/** Why drafts are not kept. `full` can be helped by making room, and `unavailable` cannot. */
export type DraftProblem = 'full' | 'unavailable';

/** What someone can ask for outside the page, such as in the menu of a window. */
export type Command = 'new' | 'open' | 'save' | 'save-as' | 'export' | 'undo' | 'redo' | 'restart';

/** The document that is open when the window closes. `isInFile`: nothing of it is lost without a draft. */
export interface OpenAtClosing {
	draftId: string;
	isInFile: boolean;
}

/** What the editor needs from where it runs. A site and an app on the desktop are different here, and only here. */
export interface Platform {
	connectToLean(): LeanConnection;
	/** What to try if there is no connection, and nobody knows why. */
	noConnection: string;
	files: Files;
	/** None if every document may go to Lean. */
	guard?: Guard;
	/** Where drafts are kept until the author deletes them. */
	drafts: () => Pick<Storage, 'getItem' | 'setItem' | 'removeItem' | 'key' | 'length'>;
	/** Calls `run` when drafts cannot be written any more, and when they can, if that is only known afterwards. */
	onDraftProblem?(run: (problem: DraftProblem | undefined) => void): () => void;
	/** Remembers which draft is open, for as long as a window should go on with it. */
	openDraft: () => Pick<Storage, 'getItem' | 'setItem' | 'removeItem'>;
	/** What keeps the drafts: "This browser has no more room", "Drafts in this browser". */
	keeper: { name: string; where: string };
	/**
	 * Calls `run` before the window closes, and waits for it. `keep`: write down what there is. `save`: save the document
	 * to its file, or ask for one. The answer is how the open document is then.
	 */
	onClosing?(run: (what: 'keep' | 'save') => Promise<OpenAtClosing>): () => void;
	/** Calls `run` for each command, until the function that it returns is called. */
	onCommand?(run: (command: Command) => void): () => void;
}

/** The root layout says which platform it is, and components ask for it. */
export const [getPlatform, setPlatform] = createContext<Platform>();
