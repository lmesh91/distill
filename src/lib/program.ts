import { accessSync, constants, statSync } from 'node:fs';
import { delimiter, isAbsolute, join } from 'node:path';

/**
 * The full path of a program on PATH, for builds and tests. Relative places on PATH are left out, and so is the current folder, in which Windows looks
 * first: what lies in a folder of documents must not run because it is called `git`.
 */
export function programOnPath(name: string): string {
	if (isAbsolute(name)) return name;
	const file = process.platform === 'win32' ? `${name}.exe` : name;
	for (const entry of (process.env.PATH ?? '').split(delimiter)) {
		// Windows allows quotes around a folder.
		const folder = entry.replace(/^"(.*)"$/, '$1');
		if (!isAbsolute(folder)) continue;
		const path = join(folder, file);
		try {
			accessSync(path, constants.X_OK);
			if (statSync(path).isFile()) return path;
		} catch {
			// It is not there.
		}
	}
	throw new Error(`${name} is not on PATH`);
}
