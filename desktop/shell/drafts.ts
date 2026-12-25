import { createHash } from 'node:crypto';
import { join } from 'node:path';
import type { FileDetails } from '../../src/lib/editor/drafts.ts';
import type { DraftProblem } from '../../src/lib/platform/platform.ts';
import { isFull, realDisk, type Disk } from './disk.ts';
import { isCopy } from './write.ts';

const isSame = (a: Draft | undefined, b: Draft) =>
	a?.text === b.text &&
	(a.form === b.form || JSON.stringify(a.form ?? {}) === JSON.stringify(b.form ?? {}));

/** What the author has in a document, for when the app is opened again. */
export interface Draft {
	id: string;
	text: string;
	savedAt: number;
	/** How its file writes the same text. */
	form?: { crlf?: boolean; details?: FileDetails };
}

const largest = 20_000_000;
const most = 5000;

function readDraft(data: Buffer): Draft | undefined {
	const draft = JSON.parse(data.toString('utf8')) as Draft | null;
	const isDraft =
		typeof draft?.id === 'string' &&
		typeof draft.text === 'string' &&
		typeof draft.savedAt === 'number';
	return isDraft ? draft : undefined;
}

/**
 * The drafts on the disk: one file for each document, which is replaced as a whole. So there is always one version of
 * it, the older or the newer one. What cannot be written is tried again, until it can be or is not wanted any more.
 *
 * `onchange` hears whenever something is on the disk, or cannot be put there.
 */
export function createDrafts(folder: string, onchange: () => void, disk: Disk = realDisk) {
	/** What is on the disk. */
	const kept = new Map<string, Draft>();
	/** What should be there. `undefined`: nothing. */
	const wanted = new Map<string, Draft | undefined>();
	let problem: DraftProblem | undefined;
	let running: Promise<void> | undefined;
	let timer: NodeJS.Timeout | undefined;

	const placeOf = (id: string) =>
		join(folder, `${createHash('sha256').update(id).digest('hex')}.json`);

	/** Deleting makes room, so it does not wait for anything that needs room. */
	async function removeAll(): Promise<boolean> {
		let hasRemoved = false;
		for (const [id, draft] of [...wanted]) {
			if (draft !== undefined) continue;
			await disk.remove(placeOf(id)).catch(console.error);
			kept.delete(id);
			if (wanted.get(id) === undefined) wanted.delete(id);
			hasRemoved = true;
		}
		return hasRemoved;
	}

	async function write(draft: Draft) {
		// A page that has gone wrong could fill the disk.
		if (draft.text.length > largest || kept.size > most)
			throw Object.assign(new Error('Too much'), { code: 'EDQUOT' });
		await disk.makeFolder(folder);
		await disk.write(placeOf(draft.id), JSON.stringify(draft));
	}

	async function writeAll() {
		const failed = new Map<string, Draft>();
		let failure: unknown;
		for (;;) {
			// There can be room now for what did not fit before.
			if (await removeAll()) failed.clear();
			const next = [...wanted.values()].find((draft) => draft && failed.get(draft.id) !== draft);
			if (!next) break;
			try {
				await write(next);
				kept.set(next.id, next);
				// Something newer can have come in the meantime.
				if (wanted.get(next.id) === next) wanted.delete(next.id);
			} catch (error) {
				if (failed.size === 0) console.error(error);
				failure = error;
				failed.set(next.id, next);
			}
		}
		problem = failed.size === 0 ? undefined : isFull(failure) ? 'full' : 'unavailable';
	}

	function start(): Promise<void> {
		clearTimeout(timer);
		return (running ??= writeAll().finally(() => {
			running = undefined;
			onchange();
			// There can be room again without anybody typing.
			if (problem) timer = setTimeout(() => void start(), 5000).unref();
			// What came at the very end is not in this run.
			else if (wanted.size > 0) void start();
		}));
	}

	return {
		/** Read what is there from the last time. The answer is where those are that cannot be read. */
		async load(): Promise<string[]> {
			const damaged: string[] = [];
			for (const name of await disk.list(folder)) {
				const place = join(folder, name);
				if (isCopy(name)) await disk.remove(place).catch(console.error);
				if (!name.endsWith('.json')) continue;
				try {
					const draft = readDraft(await disk.read(place));
					if (draft) kept.set(draft.id, draft);
					else damaged.push(place);
				} catch (error) {
					console.error(error);
					damaged.push(place);
				}
			}
			return damaged;
		},
		all: () => [...kept.values()],
		/** The text of a draft as it is on the disk. */
		textOf: (id: string) => kept.get(id)?.text,
		problem: () => problem,
		set(draft: Draft) {
			const last = wanted.has(draft.id) ? wanted.get(draft.id) : kept.get(draft.id);
			if (isSame(last, draft)) return;
			wanted.set(draft.id, draft);
			void start();
		},
		remove(id: string) {
			if (!wanted.has(id) && !kept.has(id)) return;
			wanted.set(id, undefined);
			void start();
		},
		/** Ends when all that is wanted now has been tried. */
		async settle() {
			// One that runs already may be past what came last.
			await running;
			while (wanted.size > 0) {
				await start();
				if (problem) return;
			}
		}
	};
}
export type Drafts = ReturnType<typeof createDrafts>;
