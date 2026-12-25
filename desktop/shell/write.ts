import { randomUUID } from 'node:crypto';
import { constants } from 'node:fs';
import { access, open, realpath, rename, rm, stat, type FileHandle } from 'node:fs/promises';
import { basename, dirname, join } from 'node:path';

/** Nothing was written, because it could only be done in a way that can lose the old file. */
export class CannotReplace extends Error {}

async function fill(file: FileHandle, text: string) {
	await file.writeFile(text);
	await file.sync();
}

/**
 * Writes a file so that it has the old text or the new one, and never a part of it: the new text is written next to it
 * and takes its place. Permissions stay, and so does what a symbolic link points to.
 *
 * Some files cannot be replaced: with a second name (a hard link), or of another owner. Their text is changed where
 * it is, while the whole new text lies next to it, and that copy stays if this fails. If there can be nothing next to
 * the file, it throws `CannotReplace`, unless `isInPlaceFine`.
 */
export async function writeSafely(
	path: string,
	text: string,
	isInPlaceFine = false
): Promise<void> {
	const target = await realpath(path).catch(() => path);
	const old = await stat(target).catch((error) => {
		if (error.code === 'ENOENT') return undefined;
		throw error;
	});
	if (old && !old.isFile()) throw new Error('This is not a file');
	// Renaming would also replace a file that its owner has protected.
	if (old) await access(target, constants.W_OK);

	if (isInPlaceFine) {
		const file = await open(target, 'w');
		try {
			return await fill(file, text);
		} finally {
			await file.close();
		}
	}

	const copy = join(dirname(target), `.${basename(target).slice(0, 100)}.${randomUUID()}.new`);
	let file: FileHandle;
	try {
		file = await open(copy, 'wx', old?.mode ?? 0o666);
	} catch (error) {
		const { code } = error as NodeJS.ErrnoException;
		if (old && (code === 'EACCES' || code === 'EPERM')) throw new CannotReplace();
		throw error;
	}
	let isCopyNeeded = false;
	try {
		let isReplaced = true;
		try {
			await fill(file, text);
			if (old) {
				await file.chmod(old.mode);
				const { uid, gid } = await file.stat();
				if (uid !== old.uid || gid !== old.gid)
					await file.chown(old.uid, old.gid).catch(() => (isReplaced = false));
				isReplaced &&= old.nlink === 1;
			}
		} finally {
			await file.close();
		}
		if (isReplaced) {
			await rename(copy, target);
			// So that the new name is on the disk, too. Windows has no such thing.
			const folder = await open(dirname(target), 'r').catch(() => undefined);
			await folder?.sync().catch(() => {});
			await folder?.close();
			return;
		}
		const same = await open(target, 'r+');
		try {
			await same.truncate(0);
			await fill(same, text);
		} catch (error) {
			isCopyNeeded = true;
			throw new Error(`Its new text is in ${basename(copy)}`, { cause: error });
		} finally {
			await same.close();
		}
	} finally {
		if (!isCopyNeeded) await rm(copy, { force: true });
	}
}
