import { mkdir, readdir, readFile, realpath, rm } from 'node:fs/promises';
import { writeSafely } from './write.ts';

/** All that the drafts and documents do with files. A test has another one, which can be full or stop in the middle. */
export interface Disk {
	read(path: string): Promise<Buffer>;
	/** All of the text or nothing, by way of `copy` next to the file. See `writeSafely`. */
	write(path: string, text: string, isInPlaceFine?: boolean, copy?: string): Promise<void>;
	remove(path: string): Promise<void>;
	makeFolder(path: string): Promise<unknown>;
	/** The names in a folder. None if there is no such folder. */
	list(folder: string): Promise<string[]>;
	/** Where a path leads to. The same for two names of one file by a symbolic link. */
	real(path: string): Promise<string>;
}

export const realDisk: Disk = {
	read: (path) => readFile(path),
	write: writeSafely,
	remove: (path) => rm(path, { force: true }),
	makeFolder: (path) => mkdir(path, { recursive: true }),
	list: (folder) => readdir(folder).catch(() => []),
	real: (path) => realpath(path).catch(() => path)
};

export const codeOf = (error: unknown) => (error as NodeJS.ErrnoException | undefined)?.code;
export const isMissing = (error: unknown) => codeOf(error) === 'ENOENT';
export const isFull = (error: unknown) => ['ENOSPC', 'EDQUOT'].includes(codeOf(error) ?? '');
