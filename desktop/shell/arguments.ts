import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

/** A desktop can give a file as an address. */
function pathOf(value: string): string {
	try {
		return value.startsWith('file:') ? fileURLToPath(value) : value;
	} catch {
		return value;
	}
}

/**
 * The file that the system starts the app with, as for "Open with". `values` is `process.argv`, whose first value is
 * the program. Before it is packed, that is Electron, and the second one is the folder of the app (`own`: how many are not from outside). Whether there is
 * such a file is for whoever opens it to find out and to say. Behind `--`, everything is a file.
 */
export function fileFrom(values: string[], folder: string, own = 1): string | undefined {
	const rest = values.slice(own);
	const end = rest.indexOf('--');
	const isFile = (value: string, index: number) =>
		value !== '' && ((end >= 0 && index > end) || !value.startsWith('-'));
	const last = rest.filter((value, index) => isFile(value, index)).at(-1);
	return last === undefined ? undefined : resolve(folder, pathOf(last));
}
