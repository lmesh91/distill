import { createHash, randomUUID } from 'node:crypto';
import { existsSync } from 'node:fs';
import { mkdir, readFile } from 'node:fs/promises';
import { basename, dirname } from 'node:path';
import type { FileState, OpenedFile } from '../../src/lib/platform/platform.ts';
import type { Problem } from './bridge.ts';
import { canRunPrograms, surroundings } from './programs.ts';
import { CannotReplace, writeSafely } from './write.ts';

/** What the person is asked. Each answers with nothing, or `false`, if they change their mind. */
export interface Questions {
	whichFile(): Promise<string | undefined>;
	whereToSave(name: string): Promise<string | undefined>;
	/** Another program has written to the file since this document was read from it or saved to it. */
	mayReplace(name: string): Promise<boolean>;
	/** The file can only be written in a way that can lose it, such as when the power fails. */
	mayRisk(name: string): Promise<boolean>;
}

/**
 * Whose text a document has. `own`: the author began it here. `file`: it came from a file. `pasted`: something that can
 * run programs was pasted into it from outside. `allowed`: it came from outside, and the author has said that it may run.
 */
export type Origin = 'own' | 'file' | 'pasted' | 'allowed';

/** What is known about a document, whether it is open or a draft. */
interface Known {
	origin: Origin;
	/** The file that it is in, and what was in there when this document was last the same. */
	path?: string;
	content?: string;
	/** What Distill has begun to write to a file. If it is in there, that was Distill, also if it could not say so any more. */
	next?: { path: string; content: string };
}

const isTrusted = (origin: Origin | undefined) => origin === 'own' || origin === 'allowed';

const largest = 5_000_000;
const remembered = 1000;

const digest = (data: string | Buffer) => createHash('sha256').update(data).digest('hex');
const codeOf = (error: unknown) => (error as NodeJS.ErrnoException | undefined)?.code;
const isMissing = (error: unknown) => codeOf(error) === 'ENOENT';

/** The newest last, and only so many. */
function put<V>(map: Map<string, V>, key: string, value: V) {
	map.delete(key);
	map.set(key, value);
	for (const oldest of map.keys()) {
		if (map.size <= remembered) break;
		map.delete(oldest);
	}
}

function problemOf(name: string, error: unknown): Problem {
	const code = codeOf(error) ?? codeOf((error as Error).cause);
	const reason =
		code === 'ENOSPC' || code === 'EDQUOT'
			? 'There is no room left on the disk. '
			: code === 'EACCES' || code === 'EPERM' || code === 'EROFS'
				? 'You may not change it. '
				: error instanceof Error && error.cause
					? `${error.message}. `
					: '';
	return {
		problem: `${name} could not be saved. ${reason}Choose “Save as…” in the File menu to put your text somewhere else.`
	};
}

/**
 * The author's documents: which file each is in, and whether its programs may run. The page has a name for each, which
 * its drafts keep, and never sees a path. What is not known here may not run. `memory` is where it is kept.
 */
export function createDocuments(memory: string, ask: Questions) {
	let documents = new Map<string, Known>();
	/** What was in files whose programs could run anyway, so asking again would protect nothing. */
	let trusted = new Map<string, true>();
	/** What Distill has last read from or written to a file, by its path. */
	let written = new Map<string, string>();

	/** Files that the person has agreed to write in this way. They are asked again the next time. */
	const risked = new Set<string>();

	const ready = readFile(memory, 'utf8')
		.then((text) => {
			const known = JSON.parse(text);
			const maps = [known.documents, known.trusted, known.written].map((pairs) => new Map(pairs));
			[documents, trusted, written] = maps as [typeof documents, typeof trusted, typeof written];
		})
		.catch((error) => {
			if (!isMissing(error)) console.error(error);
		});

	/** One after the other, since they are all about the same files. */
	let last: Promise<unknown> = ready;
	function inTurn<T>(what: () => Promise<T>): Promise<T> {
		const result = last.then(what);
		last = result.catch(() => {});
		return result;
	}

	/** If this fails, the author's files are still right, and Distill asks once more than it has to. */
	async function remember() {
		try {
			await mkdir(dirname(memory), { recursive: true });
			await writeSafely(
				memory,
				JSON.stringify({
					documents: [...documents],
					trusted: [...trusted],
					written: [...written]
				})
			);
		} catch (error) {
			console.error(error);
		}
	}

	async function read(path: string, isAnother: boolean): Promise<Required<OpenedFile> | Problem> {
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
		const others: string[] = [];
		for (const [id, known] of documents) {
			await settle(id, known);
			if (documents.get(id)?.path === path) others.unshift(id);
		}
		// If the file is as this document has seen it, it is still the same one. Otherwise its drafts have an older text,
		// and it would be wrong to save them over this one without a question.
		const same = others.find((id) => documents.get(id)?.content === content);
		const id = isAnother || same === undefined ? randomUUID() : same;
		const origin = (id === same && documents.get(id)?.origin) || 'file';
		put(documents, id, {
			origin: trusted.has(content) && origin === 'file' ? 'allowed' : origin,
			path,
			content
		});
		put(written, path, content);
		await remember();
		return { id, name, text, others: others.filter((other) => other !== id) };
	}

	/** If something was about to be written, find out whether it was. */
	async function settle(id: string, known: Known | undefined): Promise<Known | undefined> {
		if (!known?.next) return known;
		const { next, ...before } = known;
		const isWritten = await isStill(next.path, next.content, false).catch(() => false);
		const now = isWritten ? { ...before, ...next } : before;
		documents.set(id, now);
		return now;
	}

	/** Whether what is in the file is `content`, or there is no file. */
	async function isStill(
		path: string,
		content: string | undefined,
		ifMissing = true
	): Promise<boolean> {
		try {
			return digest(await readFile(path)) === content;
		} catch (error) {
			if (isMissing(error)) return ifMissing;
			throw error;
		}
	}

	/** Write to `path`, which had `content` as far as the author knows. Gives what is in the file now. */
	async function write(
		path: string,
		text: string,
		content: string | undefined
	): Promise<string | Problem | undefined> {
		const name = basename(path);
		try {
			if (content !== undefined && !(await isStill(path, content)) && !(await ask.mayReplace(name)))
				return undefined;
			try {
				await writeSafely(path, text);
			} catch (error) {
				if (!(error instanceof CannotReplace)) throw error;
				if (!risked.has(path) && !(await ask.mayRisk(name))) return undefined;
				risked.add(path);
				await writeSafely(path, text, true);
			}
		} catch (error) {
			return problemOf(name, error);
		}
		const now = digest(text);
		put(written, path, now);
		return now;
	}

	return {
		ready,
		/** Ends when everything is done that was asked for until now. */
		settle: () => inTurn(async () => {}),

		/** The page has a document that the author began here. */
		begin(id: string) {
			if (documents.has(id)) return;
			put(documents, id, { origin: 'own' });
			void inTurn(remember);
		},

		/** `file` for a document that is not known. */
		originOf: (id: string | undefined): Origin =>
			(id === undefined ? undefined : documents.get(id)?.origin) ?? 'file',

		/**
		 * Whether this text of a document may run without a sandbox. A document that something was pasted into may as soon
		 * as there is nothing in it any more that can run, such as after an undo.
		 */
		mayRun(id: string | undefined, text: string): boolean {
			const origin = this.originOf(id);
			return isTrusted(origin) || (origin === 'pasted' && !canRunPrograms(text));
		},

		/**
		 * Something was pasted into a document that comes from outside of the app, or from the document `from`. This holds
		 * whatever happens to the document later, unless the person allows it.
		 */
		paste(id: string, from: string | undefined, before: string, after: string) {
			const known = documents.get(id);
			if (!known || !isTrusted(known.origin) || from === id) return;
			if (from !== undefined && isTrusted(documents.get(from)?.origin)) return;
			if (!canRunPrograms(surroundings(before, after))) return;
			put(documents, id, { ...known, origin: 'pasted' });
			void inTurn(remember);
		},

		/** The person has said that its programs may run. */
		trust(id: string) {
			const known = documents.get(id);
			put(documents, id, { ...known, origin: 'allowed' });
			if (known?.content) put(trusted, known.content, true);
			return inTurn(remember);
		},

		open: () =>
			inTurn(async () => {
				const path = await ask.whichFile();
				return path === undefined ? undefined : read(path, false);
			}),

		/** What is at a path that the person has dropped on the window. */
		openAt: (path: string) => inTurn(() => read(path, false)),

		/** What is in the file of a document now, as another document. */
		reopen: (id: string) =>
			inTurn(async () => {
				const path = documents.get(id)?.path;
				return path === undefined ? undefined : read(path, true);
			}),

		/** How a document with this text and its file are to each other. */
		look: (id: string, text: string) =>
			inTurn(async (): Promise<FileState | undefined> => {
				const { path, content } = (await settle(id, documents.get(id))) ?? {};
				if (path === undefined) return undefined;
				return {
					isSaved: digest(text) === content,
					isChanged: !(await isStill(path, content).catch(() => true)),
					isMissing: !existsSync(path)
				};
			}),

		save: (id: string, name: string, text: string, isElsewhere: boolean) =>
			inTurn(async (): Promise<{ name: string } | Problem | undefined> => {
				const known = (await settle(id, documents.get(id))) ?? { origin: 'file' };
				const own = isElsewhere ? undefined : known.path;
				const path = own ?? (await ask.whereToSave(basename(name)));
				if (path === undefined) return undefined;
				// Written down before, in case that Distill ends in between.
				put(documents, id, { ...known, next: { path, content: digest(text) } });
				await remember();
				const now = await write(path, text, own ? known.content : written.get(path));
				if (typeof now !== 'string') {
					put(documents, id, { ...known, origin: documents.get(id)?.origin ?? 'file' });
					await remember();
					return now;
				}
				put(documents, id, { origin: documents.get(id)?.origin ?? 'file', path, content: now });
				if (isTrusted(documents.get(id)?.origin)) put(trusted, now, true);
				await remember();
				return { name: basename(path) };
			}),

		export: (name: string, text: string) =>
			inTurn(async (): Promise<{ name: string } | Problem | undefined> => {
				const path = await ask.whereToSave(basename(name));
				if (path === undefined) return undefined;
				const now = await write(path, text, written.get(path));
				if (typeof now !== 'string') return now;
				await remember();
				return { name: basename(path) };
			})
	};
}
