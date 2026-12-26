import { appendFileSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { inspect } from 'node:util';

const largest = 200_000;

/** What went wrong in the program, in a file that the person can send. It has no text of a document. */
export function createLog(path: string) {
	/** The name of the person is often a part of a path. */
	const clean = (text: string) => text.replaceAll(homedir(), '~');
	function add(values: unknown[]) {
		const text = values
			.map((value) =>
				value instanceof Error
					? `${value.name}: ${value.message} (${(value as NodeJS.ErrnoException).code ?? 'no code'})`
					: typeof value === 'string'
						? value
						: inspect(value, { depth: 1 })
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
		`Sandbox for Lean: ${protection}`,
		...(last.length > 0 ? ['', 'What went wrong last:', ...last] : [])
	].join('\n');
}
