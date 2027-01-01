import { createHash } from 'node:crypto';
import { basename, dirname, join } from 'node:path';
import type { FileDetails } from '../../src/lib/editor/drafts.ts';
import type { DraftProblem } from '../../src/lib/platform/platform.ts';
import { isFull, readOwn, realDisk, tryAgain, type Disk } from './disk.ts';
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
const most = 50_000;
/** How long a draft may take to be written before the author hears of it */
const slow = 5000;

/**
 * The format of a draft. A change that an older Distill must not overlook makes this larger. What is only new can be left out by an older one,
 * and needs no new number. A draft of a newer format is not read here, and stays as it is.
 */
const FORMAT = 1;

function readDraft(data: Buffer): Draft | undefined {
	const draft = JSON.parse(data.toString('utf8')) as (Draft & { format?: number }) | null;
	if ((draft?.format ?? 1) > FORMAT) return undefined;
	const isDraft =
		typeof draft?.id === 'string' &&
		typeof draft.text === 'string' &&
		typeof draft.savedAt === 'number';
	if (!isDraft) return undefined;
	delete draft.format;
	return draft;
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

	/** Files that could not be read. Whatever is in them, nothing may be written over it. */
	const unread = new Set<string>();
	/** Where new drafts go. Another folder if this one cannot be looked into: then nobody knows what would be written over. */
	let home = folder;
	/** Where each draft is, if that is not the usual place. */
	const places = new Map<string, string>();
	const hash = (text: string) => createHash('sha256').update(text).digest('hex');
	function placeOf(id: string): string {
		const known = places.get(id);
		if (known !== undefined) return known;
		let place = join(home, `${hash(id)}.json`);
		for (let i = 2; unread.has(place); i++) place = join(home, `${hash(id)}-${i}.json`);
		return place;
	}

	/** Deleting makes room, so it does not wait for anything that needs room. */
	async function removeAll(): Promise<boolean> {
		let hasRemoved = false;
		for (const [id, draft] of [...wanted]) {
			if (draft !== undefined) continue;
			await disk.remove(placeOf(id)).catch(console.error);
			kept.delete(id);
			places.delete(id);
			if (wanted.get(id) === undefined) wanted.delete(id);
			hasRemoved = true;
		}
		return hasRemoved;
	}

	async function write(draft: Draft) {
		// A page that has gone wrong could fill the disk.
		if (draft.text.length > largest || kept.size > most)
			throw Object.assign(new Error('Too much'), { code: 'EDQUOT' });
		await disk.makeFolder(home);
		await disk.write(placeOf(draft.id), JSON.stringify({ format: FORMAT, ...draft }));
	}

	async function writeAll() {
		const failed = new Map<string, Draft>();
		let failure: unknown;
		for (;;) {
			// There can be room now for what did not fit before.
			if (await removeAll()) failed.clear();
			const next = [...wanted.values()].find((draft) => draft && failed.get(draft.id) !== draft);
			if (!next) break;
			// If the disk hangs, nothing is known to have failed, but the author has to know that this is not written yet.
			const timer = setTimeout(() => {
				problem = 'unavailable';
				onchange();
			}, slow).unref();
			try {
				await write(next).finally(() => clearTimeout(timer));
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

	/** A draft that could not be read once lies beside the one that was made meanwhile. Both are kept, and the older one is a document of its own. */
	function add(place: string, draft: Draft) {
		const other = kept.get(draft.id);
		if (other && other.savedAt > draft.savedAt) {
			const id = `older-${hash(place)}`;
			kept.set(id, { ...draft, id });
			places.set(id, place);
			return;
		}
		const before = places.get(draft.id);
		kept.set(draft.id, draft);
		places.set(draft.id, place);
		if (other && before !== undefined) {
			const id = `older-${hash(before)}`;
			kept.set(id, { ...other, id });
			places.set(id, before);
		}
	}

	/** Everything in the folder, and in those that took its place at some time. */
	async function allPlaces(): Promise<string[]> {
		const all: string[] = [];
		const beside = await tryAgain(() => disk.list(dirname(folder))).catch(() => []);
		const isOther = (name: string) => name.startsWith(`${basename(folder)}-`) && /-\d+$/.test(name);
		const others = beside.filter(isOther).map((name) => join(dirname(folder), name));
		for (const each of [folder, ...others])
			try {
				all.push(...(await tryAgain(() => disk.list(each))).map((name) => join(each, name)));
			} catch (error) {
				console.error(error);
				unread.add(each);
			}
		if (unread.has(folder)) home = `${folder}-${Date.now()}`;
		return all;
	}

	return {
		/** Read what is there from the last time. The answer is where those are that cannot be read. */
		async load(): Promise<string[]> {
			for (const place of await allPlaces()) {
				const name = basename(place);
				if (isCopy(name)) await disk.remove(place).catch(console.error);
				if (!name.endsWith('.json')) continue;
				try {
					const draft = readDraft(await readOwn(disk, place));
					if (draft) add(place, draft);
					else unread.add(place);
				} catch (error) {
					console.error(error);
					unread.add(place);
				}
			}
			return [...unread];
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
