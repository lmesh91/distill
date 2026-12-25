import { createHash } from 'node:crypto';
import { mkdir, readdir, readFile, rm } from 'node:fs/promises';
import { join } from 'node:path';
import type { DraftProblem } from '../../src/lib/platform/platform.ts';
import { writeSafely } from './write.ts';

const most = 20_000_000;

/**
 * What the page keeps, such as drafts: each value is a file of its own in `folder`. A browser's storage does not say when
 * the disk is full, and can lose everything then.
 *
 * What is new is written first, and only when all of it is there is anything deleted. So as long as something cannot be
 * written, its older version stays. `onproblem` hears when that begins, and when it is over.
 */
export function createDrafts(
	folder: string,
	onproblem: (problem: DraftProblem | undefined) => void
) {
	const values = new Map<string, string>();
	const unwritten = new Set<string>();
	const unwanted = new Set<string>();
	let problem: DraftProblem | undefined;
	let running: Promise<void> | undefined;
	let timer: NodeJS.Timeout | undefined;

	/** A page that has gone wrong could fill the disk. */
	const isTooMuch = (key: string, value: string) =>
		key.length + value.length > most || values.size > 5000;

	const placeOf = (key: string) =>
		join(folder, `${createHash('sha256').update(key).digest('hex')}.json`);

	async function writeAll() {
		while (unwritten.size > 0 || unwanted.size > 0) {
			let failure: unknown;
			for (const key of [...unwritten]) {
				unwritten.delete(key);
				const value = values.get(key);
				if (value === undefined) continue;
				try {
					if (isTooMuch(key, value)) throw Object.assign(new Error('Too much'), { code: 'EDQUOT' });
					await mkdir(folder, { recursive: true });
					await writeSafely(placeOf(key), JSON.stringify({ key, value }));
				} catch (error) {
					// It may be only this one that cannot be written.
					unwritten.add(key);
					failure ??= error;
				}
			}
			if (failure !== undefined) throw failure;
			for (const key of unwanted) {
				unwanted.delete(key);
				if (!values.has(key)) await rm(placeOf(key), { force: true });
				// Something new can have come in the meantime, and goes first.
				if (unwritten.size > 0) break;
			}
		}
	}

	function setProblem(next: DraftProblem | undefined) {
		if (next === problem) return;
		problem = next;
		onproblem(problem);
	}

	function write(): Promise<void> {
		clearTimeout(timer);
		running ??= writeAll()
			.then(
				() => setProblem(undefined),
				(error) => {
					console.error(error);
					setProblem(['ENOSPC', 'EDQUOT'].includes(error.code) ? 'full' : 'unavailable');
					// There can be room again without anybody typing.
					timer = setTimeout(() => void write(), 5000);
					timer.unref();
				}
			)
			.finally(() => (running = undefined));
		return running;
	}

	return {
		/** Read what is there from the last time. */
		async load() {
			const names = await readdir(folder).catch(() => []);
			for (const name of names) {
				const place = join(folder, name);
				if (name.endsWith('.new')) await rm(place, { force: true }).catch(console.error);
				if (!name.endsWith('.json')) continue;
				try {
					const { key, value } = JSON.parse(await readFile(place, 'utf8'));
					if (typeof key === 'string' && typeof value === 'string') values.set(key, value);
				} catch (error) {
					console.error(error);
				}
			}
		},
		all: () => [...values],
		problem: () => problem,
		set(key: string, value: string) {
			values.set(key, value);
			unwanted.delete(key);
			unwritten.add(key);
			void write();
		},
		remove(key: string) {
			if (!values.delete(key)) return;
			unwritten.delete(key);
			unwanted.add(key);
			void write();
		},
		/** Write what is left now. Gives the names of what could not be written. */
		async settle(): Promise<string[]> {
			// One that runs already may not know of the last ones.
			await running;
			do await write();
			while (unwritten.size > 0 && problem === undefined);
			return [...unwritten];
		}
	};
}
