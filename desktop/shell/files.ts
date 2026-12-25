import { createHash, randomUUID } from 'node:crypto';
import { mkdir, readFile, rename, writeFile } from 'node:fs/promises';
import { basename, dirname } from 'node:path';
import type { OpenedFile, SavedFile } from '../../src/lib/platform/platform.ts';
import type { Problem } from './bridge.ts';

/** What the person is asked. Each answers with nothing, or `false`, if they change their mind. */
export interface Questions {
	whichFile(): Promise<string | undefined>;
	whereToSave(name: string): Promise<string | undefined>;
	/** The file can run programs on this computer, and there is no sandbox that stops it. */
	mayRun(name: string): Promise<boolean>;
	/** Another program has written to the file since. */
	mayReplace(name: string): Promise<boolean>;
}

interface Known {
	/** The files that the page can write to, by the names that it has for them, and what was in them last. */
	places: Record<string, { path: string; content: string }>;
	/** The content of files that Lean has run without a sandbox already, so asking again protects nothing. */
	trusted: string[];
}

const largest = 5_000_000;

const digest = (data: string | Buffer) => createHash('sha256').update(data).digest('hex');

const codeOf = (error: unknown) => (error as NodeJS.ErrnoException).code;

/**
 * The author's files. The page never names a path: it gets a name for a file that the person has chosen, and can
 * only write to that one. `memory` is where this is kept for the next time.
 */
export function createFiles(memory: string, ask: Questions, isConfined: () => Promise<boolean>) {
	const load = async (): Promise<Known> => {
		try {
			const known = JSON.parse(await readFile(memory, 'utf8')) as Partial<Known>;
			return { places: known.places ?? {}, trusted: known.trusted ?? [] };
		} catch {
			return { places: {}, trusted: [] };
		}
	};
	const loaded = load();

	async function remember(path: string, content: string): Promise<string> {
		const known = await loaded;
		const place = Object.keys(known.places).find((p) => known.places[p].path === path);
		const id = place ?? randomUUID();
		known.places[id] = { path, content };
		if (!(await isConfined()))
			known.trusted = [content, ...known.trusted.filter((c) => c !== content)].slice(0, 1000);
		await mkdir(dirname(memory), { recursive: true });
		await writeFile(`${memory}.new`, JSON.stringify(known));
		await rename(`${memory}.new`, memory);
		return id;
	}

	return {
		async open(): Promise<OpenedFile | Problem | undefined> {
			const path = await ask.whichFile();
			if (path === undefined) return undefined;
			const name = basename(path);
			let data: Buffer;
			try {
				data = await readFile(path);
			} catch {
				return { problem: `${name} could not be read.` };
			}
			if (data.length > largest) return { problem: `${name} is too large for Distill.` };
			let text: string;
			try {
				// Other bytes would be lost when the file is saved.
				text = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(data);
			} catch {
				return { problem: `${name} is not a text file that Distill can read.` };
			}
			const content = digest(data);
			const isKnown = (await loaded).trusted.includes(content);
			if (!isKnown && !(await isConfined()) && !(await ask.mayRun(name))) return undefined;
			return { name, text, place: await remember(path, content) };
		},

		async save(
			name: string,
			text: string,
			place?: string
		): Promise<SavedFile | Problem | undefined> {
			const known = place === undefined ? undefined : (await loaded).places[place];
			const path = known?.path ?? (await ask.whereToSave(basename(name)));
			if (path === undefined) return undefined;
			const file = basename(path);
			try {
				if (known) {
					const now = await readFile(path).catch((error) => {
						if (codeOf(error) === 'ENOENT') return undefined;
						throw error;
					});
					const isChanged = now !== undefined && digest(now) !== known.content;
					if (isChanged && !(await ask.mayReplace(file))) return undefined;
				}
				await writeFile(path, text);
			} catch {
				return {
					problem: `${file} could not be saved. Choose “Save as…” in the File menu to put it somewhere else.`
				};
			}
			return { name: file, place: await remember(path, digest(text)) };
		}
	};
}
