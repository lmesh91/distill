import { createContext } from 'svelte';
import type { LeanConnection } from '../lean/connection.ts';

/** A document that the page is to show. It has the same name wherever it is spoken of. */
export interface Opening {
	id: string;
	source: string;
	/** Its text begins here, and not in a file or a draft. */
	isOwn?: boolean;
}

/** One of the texts that are kept, in the list of drafts. */
export interface DraftEntry {
	id: string;
	/** The version of it, if there can be more than one. */
	revision?: string;
	title: string;
	fileName?: string;
	savedAt: number;
	/** It went apart from another one, because both were changed. */
	isSeparate?: boolean;
}

/**
 * Where the document is. `Edited`: its file has what Distill read or saved last, and the page has something else.
 * `File changed`: the file has a third text. `Not saved`: the text is in no file, and there should be one or a draft.
 */
export type Label =
	'Draft' | 'Saved' | 'Edited' | 'File changed' | 'Not saved' | 'File not reachable';

/** Why drafts are not kept. `full` can be helped by making room, and `unavailable` cannot. */
export type DraftProblem = 'full' | 'unavailable';

/** Something about the document that the author should know. The page finds the words. */
export type DeskNotice =
	/** The text cannot be kept. `isOther`: not that of the open document, but of another one. */
	| { kind: 'problem'; problem: DraftProblem; isOther: boolean }
	/** Its file has another text. `isKnown`: someone wrote it while the document was open here. */
	| { kind: 'changed'; isKnown: boolean; isEdited: boolean }
	| { kind: 'missing' }
	/** It has been written to its file for a while, and that is not done. */
	| { kind: 'saving'; name: string; isKept: boolean }
	/** That, or an export, did not work in the end. It can be about another document. */
	| { kind: 'failed'; problem: string }
	/** Its file cannot be read now, such as on a drive that does not answer. */
	| { kind: 'unreachable'; isKept: boolean }
	/** It cannot be written down which file the document is in, so the next start may not know. */
	| { kind: 'record' }
	/** There is a draft that is not the same as this file. */
	| { kind: 'version'; entry: DraftEntry }
	/** Another tab has the same document. `isSeparate`: both have gone on, so there are two. */
	| { kind: 'tab'; entry: DraftEntry; isSeparate: boolean }
	/** This is an older text, and not what one might expect. */
	| { kind: 'draft'; savedAt: number; isInstead: boolean }
	/** There are drafts that cannot be read. */
	| { kind: 'damaged'; count: number }
	/** It could not be read which file each document is in. The texts are all there. */
	| { kind: 'forgotten' };

/** What is known of the document that is open. */
export interface DeskState {
	id: string;
	fileName?: string;
	label?: Label;
	/** The most important one first. */
	notices: DeskNotice[];
}

/**
 * Keeps what the author writes: as drafts, and in files. It is the only one who knows how the text on the page, the
 * draft and the file are to each other. The page tells it what it shows, and shows what it is told.
 *
 * What does not work is an error in words for the author, and `undefined` means that they chose nothing.
 */
export interface Desk {
	/** A document stays with its file here. A browser only takes and gives copies. */
	hasFiles: boolean;
	/** What keeps the drafts: "This browser has no more room", "Drafts in this browser". */
	keeper: { name: string; where: string };
	/** Calls `run` now and after each change, until the function that it returns is called. */
	subscribe(run: (state: DeskState) => void): () => void;

	/** What was open the last time. */
	start(): Opening | undefined;
	/** A new document with this text. */
	begin(source: string): Opening;
	/** What the page shows now. `isSample`: Distill has this text anyway, so nobody would miss it. */
	put(id: string, source: string, isSample: boolean): void;
	/** Do not wait for a pause to write down what was put last. */
	keep(): void;
	/** Something was opened, and the page does not show it: what was put last is still what the author sees. */
	stay?(): void;

	/** What there is besides the open document, the newest first. */
	list(): Promise<DraftEntry[]> | DraftEntry[];
	openDraft(entry: DraftEntry): Promise<Opening | undefined> | Opening | undefined;
	remove(entry: DraftEntry): Promise<void> | void;

	/** A file that the author chooses. */
	open(): Promise<Opening | undefined>;
	/** A file that was dropped on the window. */
	openDropped?(file: File): Promise<Opening | undefined>;
	/** The file that the system has asked the app to open, if any. */
	openGiven?(): Promise<Opening | undefined>;
	/** What is in the file of a document, whatever the author has made of it. */
	openFileOf?(id: string): Promise<Opening | undefined>;
	/** Writes the document to its file, or to another one that the author chooses. */
	save(id: string, source: string, isElsewhere: boolean): Promise<void>;
	/** Writes something that is not the document. Whether it did: the author can decide against it. */
	export(name: string, text: string): Promise<boolean>;

	/** The author has read this. */
	dismiss(notice: DeskNotice): void;
	/** Shows where the drafts are that cannot be read. */
	showDamaged?(): void;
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

/** What someone can ask for outside the page, such as in the menu of a window. */
export type Command =
	'new' | 'open' | 'save' | 'save-as' | 'export' | 'undo' | 'redo' | 'restart' | 'report' | 'given';

/** What the editor needs from where it runs. A site and an app on the desktop are different here, and only here. */
export interface Platform {
	connectToLean(): LeanConnection;
	/** What to try if there is no connection, and nobody knows why. */
	noConnection: string;
	/** None if every document may go to Lean. */
	guard?: Guard;
	/** `owner` says whose drafts they are. */
	createDesk(owner: () => string): Desk;
	/** Whether a test asks the page what it knows (`window.__distill`). */
	isTested?: boolean;
	/** Calls `run` for each command, until the function that it returns is called. */
	onCommand?(run: (command: Command) => void): () => void;
}

/** The root layout says which platform it is, and components ask for it. */
export const [getPlatform, setPlatform] = createContext<Platform>();
