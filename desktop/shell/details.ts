import { appendFileSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';

const largest = 200_000;

/** Where an error was made: the first lines of its stack, without its message */
const place = ({ stack = '', message }: Error) =>
	stack
		.replace(message, '')
		.split('\n')
		.filter((line) => /^\s/.test(line) && line.trimStart().startsWith('at '))
		.slice(0, 3)
		.map((line) => line.trim())
		.join(' ');

/** What went wrong in the program, in a file that the person can send. It has no text of a document. */
export function createLog(path: string) {
	/** The name of the person is often a part of a path. */
	const clean = (text: string) => text.replaceAll(homedir(), '~');
	function add(values: unknown[]) {
		const text = values
			.map((value) =>
				value instanceof Error
					? // The message of an error can have a piece of what was read in it, and only the system's own have a code.
						`${value.name}: ${(value as NodeJS.ErrnoException).code === undefined ? place(value) : value.message}`
					: typeof value === 'string'
						? value
						: typeof value
			)
			.join(' ');
		try {
			// Only the end is kept.
			if ((statSync(path, { throwIfNoEntry: false })?.size ?? 0) > largest)
				writeFileSync(path, readFileSync(path, 'utf8').slice(-largest / 2));
			appendFileSync(path, `${new Date().toISOString()} ${clean(text).slice(0, 2000)}\n`);
		} catch {
			// There is no place to say it.
		}
	}
	return {
		add,
		/** The last lines */
		tail(count: number): string[] {
			try {
				return readFileSync(path, 'utf8').trimEnd().split('\n').slice(-count);
			} catch {
				return [];
			}
		}
	};
}

const SANDBOX: Record<string, string> = {
	sandbox: 'works',
	none: 'there is none',
	unknown: 'could not be found out',
	checking: 'not known yet'
};

export interface Machine {
	version: string;
	build: string;
	platform: string;
	release: string;
	arch: string;
	memory: number;
	protection: string;
}

/** For a report: which Distill this is, where it runs, and what went wrong last. */
export function detailsOf(machine: Machine, last: string[]): string {
	const { version, build, platform, release, arch, memory, protection } = machine;
	const system = { darwin: 'macOS', win32: 'Windows', linux: 'Linux' }[platform] ?? platform;
	return [
		`Distill ${version} (${build})`,
		`${system} ${release}, ${arch}, ${Math.round(memory / 1024 ** 3)} GB of memory`,
		`Sandbox for Lean: ${SANDBOX[protection] ?? protection}`,
		...(last.length > 0 ? ['', 'What went wrong last:', ...last] : [])
	].join('\n');
}
