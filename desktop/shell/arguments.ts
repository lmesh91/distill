import { existsSync, statSync } from 'node:fs';
import { resolve } from 'node:path';

const isFile = (path: string) => existsSync(path) && statSync(path).isFile();

/** The file that the system starts the app with, as for "Open with". `values` is `process.argv`, whose first value is the program. */
export const fileFrom = (
	values: string[],
	folder: string,
	exists: (path: string) => boolean = isFile
): string | undefined =>
	values
		.slice(1)
		.filter((value) => !value.startsWith('-') && value !== '.')
		.map((value) => resolve(folder, value))
		.findLast(exists);
