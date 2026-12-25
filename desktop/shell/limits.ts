import { execFile } from 'node:child_process';
import { readdir, readFile } from 'node:fs/promises';
import { totalmem } from 'node:os';
import { promisify } from 'node:util';

const megabyte = 1024 * 1024;

/** Lean's own library, which each of its processes has in memory. It is shared, and not what a document takes. */
const library = 1700;

export interface Limits {
	/** Megabytes that Lean may take for the documents of the editor, in all of its processes. */
	memory: number;
	/** Seconds that Lean may take for one text. */
	time: number;
}

/** Half of the memory of this computer, but not less than Lean needs. `DISTILL_LIMITS=300:20` is for tests. */
export function limitsHere(given = process.env.DISTILL_LIMITS): Limits {
	const [memory, time] = (given ?? '').split(':').map(Number);
	const half = Math.round(totalmem() / megabyte / 2);
	return { memory: memory || Math.min(Math.max(half, 2048), 8192), time: time || 300 };
}

/**
 * What Lean is told about its own limit. It counts the library, and looks only now and then, but on every system. It ends
 * the process then, and says so in its output.
 */
export const memoryOption = ({ memory }: Limits) => `--memory=${memory + library}`;
/**
 * The same for all of its processes together, where the system keeps to it: a job on Windows. Lean has three processes for a
 * document, and Windows counts the library for each. This is for what Lean does not notice itself.
 */
export const memoryOfAll = ({ memory }: Limits) => memory + 3 * library;
export const saysTooMuch = (output: string) =>
	/excessive memory consumption|out of memory/i.test(output);

interface Process {
	id: number;
	parent: number;
	/** Megabytes, without what it shares with others where the system tells. */
	memory: number;
}

const execFileAsync = promisify(execFile);

async function processes(): Promise<Process[]> {
	if (process.platform === 'linux') {
		const ids = (await readdir('/proc')).filter((name) => /^\d+$/.test(name));
		const read = async (id: string) => {
			// A process can be gone by now.
			const status = await readFile(`/proc/${id}/status`, 'utf8').catch(() => '');
			const field = (name: string) =>
				Number(new RegExp(`^${name}:\\s+(\\d+)`, 'm').exec(status)?.[1]);
			return { id: Number(id), parent: field('PPid'), memory: (field('RssAnon') || 0) / 1024 };
		};
		return Promise.all(ids.map(read));
	}
	if (process.platform === 'darwin') {
		const { stdout } = await execFileAsync('/bin/ps', ['-axo', 'pid=,ppid=,rss=']);
		return stdout
			.trim()
			.split('\n')
			.map((line) => line.trim().split(/\s+/).map(Number))
			.map(([id, parent, size]) => ({ id, parent, memory: size / 1024 - library }));
	}
	// Windows has only what Lean itself looks at.
	return [];
}

/** What all processes take that `root` has started, in megabytes. */
export async function memoryUnder(root: number): Promise<number> {
	const all = await processes();
	const children = Map.groupBy(all, ({ parent }) => parent);
	const under = (id: number): Process[] =>
		(children.get(id) ?? []).flatMap((child) => [child, ...under(child.id)]);
	return under(root).reduce((sum, { memory }) => sum + Math.max(0, memory), 0);
}
