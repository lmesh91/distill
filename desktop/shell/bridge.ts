import type { Command, OpenedFile, SavedFile } from '../../src/lib/platform/platform.ts';

/** Why something did not work, in words for the author. */
export interface Problem {
	problem: string;
}

/** All that the page can ask of the program around it. `preload.ts` puts it in `window.distill`. */
export interface Bridge {
	/** Start Lean. `onend` is called once if it ends by itself, with a reason for the author. */
	startLean(
		onmessage: (message: string) => void,
		onend: (reason: string) => void
	): { send(message: string): void; stop(): void };
	openFile(): Promise<OpenedFile | Problem | undefined>;
	saveFile(name: string, text: string, place?: string): Promise<SavedFile | Problem | undefined>;
	/** Write what the page has stored to the disk now, and not some seconds later. */
	flush(): void;
	/** Calls `run` for what is chosen in the menu, until the function that it returns is called. */
	onCommand(run: (command: Command) => void): () => void;
}
