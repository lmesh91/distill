import { createContext } from 'svelte';
import type { LeanConnection } from '../lean/connection.ts';

/** A file that the author chose. */
export interface OpenedFile {
	name: string;
	text: string;
	/** Which file it is, if it can be written to again. */
	place?: string;
}

export interface SavedFile {
	name: string;
	place?: string;
}

/** The author's own files. */
export interface Files {
	/** Lets the author choose one. `undefined` if they choose none, and an error if it cannot be read. */
	open(): Promise<OpenedFile | undefined>;
	/**
	 * Writes the file at `place`, or a new one that is called `name`. `undefined` if the author changes their
	 * mind, and an error if it cannot be written.
	 */
	save(name: string, text: string, place?: string): Promise<SavedFile | undefined>;
	/** Whether `save` can write to the file that was opened, so that saving elsewhere is a choice of its own. */
	hasPlaces: boolean;
}

/** What someone can ask for outside the page, such as in the menu of a window. */
export type Command = 'open' | 'save' | 'save-as' | 'export' | 'undo' | 'redo';

/** What the editor needs from where it runs. A site and an app on the desktop are different here, and only here. */
export interface Platform {
	connectToLean(): LeanConnection;
	files: Files;
	/** Where drafts are kept until the author deletes them. */
	drafts: () => Pick<Storage, 'getItem' | 'setItem' | 'removeItem' | 'key' | 'length'>;
	/** Remembers which draft is open, for as long as a window should go on with it. */
	openDraft: () => Pick<Storage, 'getItem' | 'setItem' | 'removeItem'>;
	/** What keeps the drafts: "This browser has no more room", "Drafts in this browser". */
	keeper: { name: string; where: string };
	/** Calls `run` for each command, until the function that it returns is called. */
	onCommand?(run: (command: Command) => void): () => void;
}

/** The root layout says which platform it is, and components ask for it. */
export const [getPlatform, setPlatform] = createContext<Platform>();
