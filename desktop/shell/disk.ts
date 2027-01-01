import { mkdir, readdir, readFile, realpath, rename, rm, stat } from 'node:fs/promises';
import { writeSafely } from './write.ts';

/** All that the drafts and documents do with files. A test has another one, which can be full or stop in the middle. */
export interface Disk {
	read(path: string): Promise<Buffer>;
	/** All of the text or nothing, by way of `copy` next to the file. See `writeSafely`. */
	write(path: string, text: string, isInPlaceFine?: boolean, copy?: string): Promise<void>;
	remove(path: string): Promise<void>;
	makeFolder(path: string): Promise<unknown>;
	/** Gives a file another name in the same folder. */
	move(from: string, to: string): Promise<void>;
	/** The names in a folder. None if there is no such folder. */
	list(folder: string): Promise<string[]>;
	/** Where a path leads to. The same for two names of one file by a symbolic link. */
	real(path: string): Promise<string>;
	/** Something that is another one when the file is, also if it was replaced as a whole. Empty if there is none. */
	stamp(path: string): Promise<string>;
}

export const realDisk: Disk = {
	read: (path) => readFile(path),
	write: writeSafely,
	remove: (path) => rm(path, { force: true }),
	move: (from, to) => rename(from, to),
	makeFolder: (path) => mkdir(path, { recursive: true }),
	list: (folder) =>
		readdir(folder).catch((error) => {
			// Any other error does not mean that there is nothing.
			if (isMissing(error)) return [];
			throw error;
		}),
	real: (path) => realpath(path).catch(() => path),
	stamp: (path) =>
		stat(path).then(
			({ mtimeMs, size, ino }) => `${mtimeMs} ${size} ${ino}`,
			() => ''
		)
};

export const codeOf = (error: unknown) => (error as NodeJS.ErrnoException | undefined)?.code;
export const isMissing = (error: unknown) => codeOf(error) === 'ENOENT';
export const isFull = (error: unknown) => ['ENOSPC', 'EDQUOT'].includes(codeOf(error) ?? '');

/** Something else has the file for a moment, such as a virus scanner or a backup. */
const isInTheWay = (error: unknown) =>
	['EBUSY', 'EAGAIN', 'EIO', 'EMFILE', 'ENFILE', 'EPERM', 'EACCES'].includes(codeOf(error) ?? '');

/** Reads one of Distill's own files, and tries again if that does not work at once. */
export const readOwn = (disk: Disk, path: string) => tryAgain(() => disk.read(path));

export async function tryAgain<T>(what: () => Promise<T>, waits = [50, 200, 600]): Promise<T> {
	for (const wait of waits)
		try {
			return await what();
		} catch (error) {
			if (!isInTheWay(error)) throw error;
			await new Promise((resolve) => setTimeout(resolve, wait));
		}
	return what();
}

/** A drive on another computer can hang for minutes. */
export class NoAnswer extends Error {}

/**
 * The same disk, where nobody waits longer than `patience` to read or delete a file of the author. While one does not answer, it is not asked again, and
 * the others are not held up.
 */
export function patient(disk: Disk, patience: number): Disk {
	const silent = new Set<string>();
	function within<T>(path: string, what: () => Promise<T>): Promise<T> {
		if (silent.has(path)) return Promise.reject(new NoAnswer(path));
		const { promise, resolve, reject } = Promise.withResolvers<T>();
		const timer = setTimeout(() => {
			silent.add(path);
			reject(new NoAnswer(path));
		}, patience);
		what()
			.then(resolve, reject)
			.finally(() => {
				clearTimeout(timer);
				silent.delete(path);
			});
		return promise;
	}
	return {
		...disk,
		read: (path) => within(path, () => disk.read(path)),
		real: (path) => within(path, () => disk.real(path)),
		remove: (path) => within(path, () => disk.remove(path))
	};
}
