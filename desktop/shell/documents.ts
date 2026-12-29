import { createHash, randomUUID } from 'node:crypto';
import { basename, dirname } from 'node:path';
import { fileNameOf, readText, titleOf, writeText } from '../../src/lib/editor/drafts.ts';
import type {
	DeskNotice,
	DeskState,
	DraftEntry,
	Opening
} from '../../src/lib/platform/platform.ts';
import type { PageNow, Problem, Said } from './bridge.ts';
import { codeOf, isMissing, NoAnswer, patient, readOwn, realDisk, type Disk } from './disk.ts';
import type { Draft, Drafts } from './drafts.ts';
import { canRunPrograms, surroundings } from './programs.ts';
import {
	isFileChanged,
	isFileMissing,
	isFileUnreachable,
	isInFile,
	isSafe,
	labelOf,
	needsDraft,
	toShow,
	type Document,
	type Now
} from './state.ts';
import { CannotReplace, copyFor } from './write.ts';

/** What the person is asked. Each answers with nothing, or `false`, if they change their mind. */
export interface Questions {
	whichFile(): Promise<string | undefined>;
	whereToSave(name: string): Promise<string | undefined>;
	/** The file has something that Distill has not read. `isKnown`: another program wrote it since this one was opened. */
	mayReplace(name: string, isKnown: boolean): Promise<boolean>;
	/** The file can only be written in a way that can lose it, such as when the power fails. */
	mayRisk(name: string): Promise<boolean>;
}

export interface DocumentsOptions {
	drafts: Drafts;
	disk?: Disk;
	/** The disk for the files of the author, if that is another one. See `files.ts`. */
	files?: Disk;
	/** The page hears what is known of the open document. */
	onstate?: (state: DeskState) => void;
	/** Calls `run` whenever something may have written to the file. Gives a function that ends this. */
	watch?: (path: string, run: () => void) => () => void;
	/** How long a file of the author may take to be read. */
	patience?: number;
	/** After this time, a save goes on by itself, and the author hears that it is not done. */
	slow?: number;
}

/**
 * Whose text a document has. `own`: the author began it here. `file`: it came from a file. `pasted`: something that can
 * run programs was pasted into it from outside. `allowed`: it came from outside, and the author has said that it may run.
 */
export type Origin = 'own' | 'file' | 'pasted' | 'allowed';

/** What is remembered of a document, whether it is open or a draft. */
interface Known {
	origin: Origin;
	/** The file that it is in, and what was in there when this document was last the same. */
	path?: string;
	/** Where that leads to, since a file can have two names */
	real?: string;
	content?: string;
	/** The author saved it there, and did not only read it. */
	isMine?: boolean;
	/** The text of this document when the author was told of it and went on with a newer one of the same file. They are not told again. */
	settled?: string;
	/** What Distill has begun to write to a file. If it is in there, that was Distill, also if it could not say so any more. */
	next?: { path: string; content: string; copy?: string };
}

/** The text of a document that was open since the app has started, or has a draft. */
interface Text extends Omit<Draft, 'id'> {
	isSample: boolean;
	/** The page counts its texts, and this is the last one that came from there. */
	version: number;
	now?: Now;
	/** The file was as Distill knows it at some time since the app has started. */
	wasSame?: boolean;
	/** It was opened as an older text, and not instead of its file or instead of it. */
	shownFrom?: { savedAt: number; isInstead: boolean };
	/** Another document that came from the same file, and that the author should know of. */
	other?: string;
	/** The notices that the author has closed, by what they were about. */
	closed: Set<string>;
}

/** A file that is just being written */
interface Writing {
	/** The document whose text this is */
	id?: string;
	path: string;
	real?: string;
	copy: string;
	/** The author does not wait for it any more, and has been told. */
	isSlow: boolean;
	end: Promise<void>;
}

/** What is in a file, and how the text is written there. */
type Read = { content: string; source: string; form: NonNullable<Draft['form']> };

const isTrusted = (origin: Origin | undefined) => origin === 'own' || origin === 'allowed';

const largest = 5_000_000;
/** The format of the record, with the same meaning as that of a draft (`drafts.ts`) */
const FORMAT = 1;
const remembered = 1000;

const digest = (data: string | Buffer) => createHash('sha256').update(data).digest('hex');
const writtenAs = ({ text, form }: Pick<Draft, 'text' | 'form'>) =>
	writeText(text, form?.crlf, form?.details);

/** The newest last, and only so many, but those that are needed stay. */
function put<V>(
	map: Map<string, V>,
	key: string,
	value: V,
	isNeeded: (key: string) => boolean = () => false
) {
	map.delete(key);
	map.set(key, value);
	for (const oldest of map.keys()) {
		if (map.size <= remembered) break;
		if (!isNeeded(oldest) && oldest !== key) map.delete(oldest);
	}
}

/** `advice`: what to do, if it is not the open document that could not be saved */
function problemOf(name: string, error: unknown, advice?: string): Problem {
	if (error instanceof NoAnswer)
		return {
			problem: `${name} could not be saved, because its drive did not answer. ${advice ?? 'Your text is kept as a draft. Save it again, or choose “Save as…” in the File menu to put it somewhere else.'}`
		};
	const code = codeOf(error) ?? codeOf((error as Error).cause);
	const reason =
		code === 'ENOSPC' || code === 'EDQUOT'
			? 'There is no room left on the disk. '
			: code === 'EACCES' || code === 'EPERM' || code === 'EROFS'
				? 'You may not change it. '
				: error instanceof Error && error.cause
					? `${error.message}. `
					: '';
	return {
		problem: `${name} could not be saved. ${reason}${advice ?? 'Choose “Save as…” in the File menu to put your text somewhere else.'}`
	};
}

/**
 * The author's documents: the one owner of what is on the page, in the drafts and in the files. The page has a name for
 * each, and never sees a path. What is not known here may not run. `memory` is where it is written down which file each
 * document has, and whether its programs may run.
 *
 * Each fact has one place: the text of a document in `drafts`, its file in `memory`, and what is in that file on the disk.
 * How they are to each other is never written down, but worked out by `state.ts` each time.
 */
export function createDocuments(
	memory: string,
	ask: Questions,
	{
		drafts,
		disk: own = realDisk,
		files = own,
		onstate,
		watch,
		patience = 3000,
		slow = 5000
	}: DocumentsOptions
) {
	/** For the files of the author. What Distill writes for itself is in its own folder, which answers. */
	const disk = patient(files, patience);
	/** For a file that the person has just chosen, and waits for */
	const chosen = patient(files, 4 * patience);
	/** Where a path leads to, if that can be found out now. */
	const realOf = (path: string) => disk.real(path).catch(() => undefined);
	/** What is just being written. Nobody else touches these files until that is done. */
	const writing = new Set<Writing>();
	const isBeingWritten = (path: string, real?: string) =>
		[...writing].some((each) => each.path === path || (real !== undefined && each.real === real));
	/** Whether this is the last save of its document that has begun */
	const isLast = ({ id, copy }: Writing) =>
		id !== undefined && documents.get(id)?.next?.copy === copy;
	/** A save or an export that nobody waited for any more has failed. That is told whatever document is open. */
	const failures = new Map<string, string>();
	/** What is told of them: the one about the open document first */
	const failureFor = (id: string) => failures.get(id) ?? [...failures.values()][0];
	/** Ends when nothing is written there any more, or after `patience`: a drive can hang. The answer is whether it can be used now. */
	async function free(path: string): Promise<boolean> {
		const real = writing.size > 0 ? await realOf(path) : undefined;
		const ends = [...writing]
			.filter((each) => each.path === path || (real !== undefined && each.real === real))
			.map(({ end }) => end);
		if (ends.length === 0) return true;
		const enough = new Promise((resolve) => setTimeout(resolve, patience, 'late').unref());
		return (await Promise.race([Promise.all(ends), enough])) !== 'late';
	}
	let documents = new Map<string, Known>();
	/** What was in files whose programs could run anyway, so asking again would protect nothing. */
	let trusted = new Map<string, true>();
	/** What Distill has last read from or written to a file, by its path. */
	let written = new Map<string, string>();
	/** The one that the page shows. */
	let open: string | undefined;

	let isRemembered = false;

	const texts = new Map<string, Text>();
	/** Counts what has come from the page. */
	let changes = 0;
	let damaged = 0;

	/** Files that the person has agreed to write in this way. They are asked again the next time. */
	const risked = new Set<string>();

	/** `memory` could not be read, and is still there. Nothing may be written over it. */
	let isUnread = false;
	/** There was a record, and nobody knows what is in it. */
	let hasForgotten = false;

	const ready = readOwn(own, memory)
		.then((data) => {
			const known = JSON.parse(data.toString('utf8'));
			if ((known.format ?? 1) > FORMAT) throw new Error('This record is from a newer Distill');
			const maps = [known.documents, known.trusted, known.written].map((pairs) => new Map(pairs));
			[documents, trusted, written] = maps as [typeof documents, typeof trusted, typeof written];
			if (typeof known.open === 'string') open = known.open;
			isRemembered = true;
		})
		.catch((error) => {
			if (isMissing(error)) return;
			console.error(error);
			isUnread = hasForgotten = true;
		});

	/** One after the other, since they are all about the same files. */
	let last: Promise<unknown> = ready;
	function inTurn<T>(what: () => Promise<T>): Promise<T> {
		const result = last.then(what);
		last = result.catch(() => {});
		return result;
	}

	/** `memory` cannot be written, so what is in there is older than what is known here. */
	let isBehind = false;
	/** The documents that are not in the file any more that `memory` names. */
	const moved = new Set<string>();
	let timer: NodeJS.Timeout | undefined;

	/** If this fails, the author's files are still right, and Distill knows less about them the next time. */
	async function remember() {
		clearTimeout(timer);
		const write = async () =>
			own.write(
				memory,
				JSON.stringify({
					format: FORMAT,
					documents: [...documents],
					trusted: [...trusted],
					written: [...written],
					open
				})
			);
		const wasBehind = isBehind;
		try {
			await own.makeFolder(dirname(memory));
			if (isUnread) {
				await own.move(memory, `${memory}.${Date.now()}.unread`);
				isUnread = false;
			}
			await write().catch(async (error) => {
				if (moved.size === 0) throw error;
				// The next save would go to the wrong file without a question. Without a record it asks. This needs no room,
				// and may make enough of it.
				if (isUnread) throw error;
				await own.remove(memory);
				await write();
			});
			isBehind = false;
			moved.clear();
		} catch (error) {
			if (!isBehind) console.error(error);
			isBehind = true;
			timer = setTimeout(() => void inTurn(remember), 5000);
			timer.unref();
		}
		if (isBehind !== wasBehind) say();
	}

	/** The author goes on with the document `id`, and knows that there is an older text of its file. That stays in the list of drafts. */
	function settleOther(id: string) {
		const other = texts.get(id)?.other;
		const older = other === undefined ? undefined : texts.get(other);
		if (other === undefined || !older) return;
		put(
			documents,
			other,
			{ origin: 'file', ...documents.get(other), settled: digest(older.text) },
			isInUse
		);
	}

	/** Whose record may not be forgotten, however many there are. */
	const isInUse = (id: string) => texts.has(id);

	// ── What is known ──

	function documentOf(id: string, text: Text): Document {
		const { path, content } = documents.get(id) ?? {};
		return {
			text: text.text,
			isSample: text.isSample,
			draft: drafts.textOf(id),
			file: path === undefined ? undefined : { content, now: text.now }
		};
	}
	const nameOf = (id: string) => {
		const path = documents.get(id)?.path;
		return path === undefined ? undefined : basename(path);
	};
	const entryOf = (id: string, text: Text): DraftEntry => ({
		id,
		title: titleOf(text.text),
		fileName: nameOf(id),
		savedAt: text.savedAt
	});
	const named = ([id, text]: [string, Text]) => ({ id, title: nameOf(id) ?? titleOf(text.text) });
	/** Those whose text would be gone if the app ended now. */
	const unsafe = () => [...texts].filter(([id, text]) => !isSafe(documentOf(id, text)));

	/** What the author can have closed: a notice, and what it was about. */
	const nameOfNotice = (notice: DeskNotice, now: Now | undefined) =>
		JSON.stringify([
			notice.kind,
			notice.kind === 'changed' && typeof now === 'object' ? now.content : '',
			notice.kind === 'version' ? notice.entry.id : ''
		]);

	function noticesOf(id: string, text: Text): DeskNotice[] {
		const document = documentOf(id, text);
		const problem = drafts.problem();
		const other = text.other === undefined ? undefined : texts.get(text.other);
		const { shownFrom } = text;
		const all: (DeskNotice | false | undefined)[] = [
			problem && unsafe().length > 0 && { kind: 'problem', problem, isOther: isSafe(document) },
			isFileChanged(document) && {
				kind: 'changed',
				isKnown: text.wasSame === true,
				isEdited: digest(writtenAs(text)) !== document.file?.content
			},
			...[...writing]
				// If the author has saved it in another place since, that is where it is, and this one is no news.
				.filter((each) => each.id === id && each.isSlow && isLast(each))
				.map(({ path }): DeskNotice => ({
					kind: 'saving',
					name: basename(path),
					isKept: drafts.textOf(id) === text.text
				})),
			failures.size > 0 && { kind: 'failed', problem: failureFor(id) },
			isFileMissing(document) && { kind: 'missing' },
			isFileUnreachable(document) && { kind: 'unreachable', isKept: isSafe(document) },
			isBehind && document.file !== undefined && { kind: 'record' },
			other &&
				typeof text.now === 'object' &&
				other.text !== text.now.source && {
					kind: 'version',
					entry: entryOf(text.other!, other)
				},
			shownFrom && !isInFile(document) && { kind: 'draft', ...shownFrom },
			damaged > 0 && { kind: 'damaged', count: damaged },
			hasForgotten && { kind: 'forgotten' }
		];
		return all.filter(
			(notice): notice is DeskNotice => !!notice && !text.closed.has(nameOfNotice(notice, text.now))
		);
	}

	function stateOf(id: string): (DeskState & { version: number }) | undefined {
		const text = texts.get(id);
		if (!text) return undefined;
		return {
			id,
			version: text.version,
			fileName: nameOf(id),
			label: labelOf(documentOf(id, text), drafts.problem() !== undefined),
			notices: noticesOf(id, text)
		};
	}
	const say = () => {
		const state = open === undefined ? undefined : stateOf(open);
		if (state) onstate?.(state);
	};

	/** Have the draft of a document be what its text is now. */
	function keep(id: string, text: Text) {
		if (needsDraft(documentOf(id, text))) {
			const { savedAt, form } = text;
			drafts.set({ id, text: text.text, savedAt, form });
		} else drafts.remove(id);
	}

	function begun(id: string, text: string, form?: Draft['form'], savedAt = Date.now()): Text {
		const made = { text, form, savedAt, isSample: false, version: 0, closed: new Set<string>() };
		texts.set(id, made);
		return made;
	}

	let unwatch: (() => void) | undefined;
	let watched: string | undefined;
	function watchOpen() {
		const path = open === undefined ? undefined : documents.get(open)?.path;
		if (path === watched) return;
		unwatch?.();
		watched = path;
		unwatch = path === undefined ? undefined : watch?.(path, () => void look());
	}

	function setOpen(id: string) {
		if (open !== id) {
			open = id;
			void inTurn(remember);
		}
		watchOpen();
	}

	function show(id: string, text: Text): Opening {
		setOpen(id);
		say();
		return { id, source: text.text };
	}

	// ── Files ──

	/** What is in a file now. */
	async function read(
		path: string,
		from: Disk = disk
	): Promise<(Read & { size: number }) | Problem | 'missing'> {
		const name = basename(path);
		let data: Buffer;
		try {
			data = await from.read(path);
		} catch (error) {
			if (isMissing(error)) return 'missing';
			if (error instanceof NoAnswer)
				return { problem: `${name} is on a drive that does not answer.` };
			return { problem: `${name} could not be read.` };
		}
		try {
			// Other bytes would be lost when the file is saved.
			const text = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(data);
			const { source, crlf, details } = readText(text);
			return { content: digest(data), source, form: { crlf, details }, size: data.length };
		} catch {
			return {
				problem: `${name} is no text in UTF-8, which is what Distill reads. If it is a text, save it as UTF-8 in the program that it comes from.`
			};
		}
	}

	/** If something was about to be written, find out whether it was, and clear away what is left of it. */
	async function settle(id: string): Promise<Known | undefined> {
		const known = documents.get(id);
		if (!known?.next || [...writing].some((each) => each.id === id)) return known;
		const { next } = known;
		const contentOf = (path: string) =>
			disk.read(path).then(digest, (error) => {
				if (isMissing(error)) return undefined;
				throw error;
			});
		let found: string | undefined;
		let copied: string | undefined;
		try {
			found = await contentOf(next.path);
			if (next.copy !== undefined && found !== next.content) copied = await contentOf(next.copy);
		} catch {
			// Nobody knows whether it was written, so everything stays as it is until somebody can look.
			return known;
		}
		const isWritten = found === next.content;
		const text = drafts.all().find((draft) => draft.id === id);
		// The copy can be the only place where the whole new text is. It stays until the document is saved.
		const isNeeded =
			!isWritten && copied === next.content && !(text && digest(writtenAs(text)) === next.content);
		if (isNeeded) return known;
		if (next.copy !== undefined) await disk.remove(next.copy).catch(console.error);
		// Something can have been pasted into it since.
		const now: Known = { ...(documents.get(id) ?? known), next: undefined };
		if (isWritten) Object.assign(now, { path: next.path, content: next.content });
		documents.set(id, now);
		if (isWritten) put(written, next.path, next.content);
		return now;
	}

	/** See what is in the file of a document. */
	async function lookAt(id: string) {
		const known = await settle(id);
		const text = texts.get(id);
		// What is in there now can be the new text already, and that is nobody else's change.
		if (!text || known?.path === undefined || isBeingWritten(known.path)) return;
		const found = await read(known.path);
		text.now = typeof found === 'object' && 'problem' in found ? 'unreachable' : found;
		if (typeof text.now !== 'object') return;
		const { content, source, form } = found as Read;
		// If it is gone once more, that is news again.
		for (const kind of ['missing', 'unreachable'] as const)
			text.closed.delete(JSON.stringify([kind, '', '']));
		const isKnown = content === known.content;
		if (isKnown) text.wasSame = true;
		else if (source !== text.text) return;
		// The text is that of the file, or was made from it, so it is written as it is there. Other line ends alone are
		// nobody's change.
		text.form = form;
		keep(id, text);
		if (isKnown) return;
		text.wasSame = true;
		put(documents, id, { ...documents.get(id)!, content }, isInUse);
		put(written, known.path, content);
		await remember();
	}
	/** The open document, and those that are in no draft, so that their file is all there is. */
	const look = () =>
		inTurn(async () => {
			for (const [id, text] of [...texts])
				if (id === open || drafts.textOf(id) !== text.text) await lookAt(id);
			say();
		});

	/**
	 * Open a file. `isAsItIs`: also if the author has a draft of it with changes. Reading it can take long, and if it is not
	 * wanted any more by then, nothing happens.
	 */
	async function openPath(
		path: string,
		isAsItIs: boolean,
		isWanted = () => true
	): Promise<Opening | Problem | undefined> {
		// What is read now could be the old text or the new one.
		const found = await read(path, chosen);
		if (found === 'missing') return { problem: `${basename(path)} could not be read.` };
		if ('problem' in found) return found;
		const { content, source, form, size } = found;
		// What Distill has saved there can be opened again.
		if (size > largest && written.get(path) !== content)
			return { problem: `${basename(path)} is too large for Distill.` };

		/** The documents that have come from this file before, the newest first. */
		const same: string[] = [];
		const real = await realOf(path);
		// What has been read could be the old text or the new one.
		if (isBeingWritten(path, real)) return { problem: `${basename(path)} is still being saved.` };
		const candidates = await Promise.all(
			[...documents].map(async ([id, before]) => {
				const known = before.next ? await settle(id) : before;
				if (known?.path === undefined || known.path === path) return known && known.path && id;
				// Another name of the same file. Only those are asked for that may be one, since a drive can hang. What was so once can have
				// changed: a link that leads somewhere else now is another file.
				const mayBe = known.real === undefined || known.real === real;
				return mayBe && real !== undefined && (await realOf(known.path)) === real ? id : undefined;
			})
		);
		for (const id of candidates) if (id) same.unshift(id);
		if (!isWanted()) return undefined;
		const isAsItWas = (id: string) =>
			digest(writtenAs(texts.get(id)!)) === documents.get(id)?.content;
		const others = same
			.filter((id) => texts.has(id) && texts.get(id)!.text !== source)
			.sort((a, b) => texts.get(b)!.savedAt - texts.get(a)!.savedAt)
			// One that the author has changed matters more than one that only was in the file once.
			.sort((a, b) => Number(isAsItWas(a)) - Number(isAsItWas(b)));
		const isUnchanged = (id: string) => documents.get(id)?.content === content;

		// What the author has changed is not hidden behind the file that it was made from.
		const changed = others.find(isUnchanged);
		if (changed !== undefined && !isAsItIs) {
			const text = texts.get(changed)!;
			await lookAt(changed);
			if (!isWanted()) return undefined;
			text.shownFrom = { savedAt: text.savedAt, isInstead: true };
			text.closed.clear();
			return show(changed, text);
		}

		// If the file is as this document has seen it, it is still the same one. Otherwise its drafts have an older text,
		// and it would be wrong to save them over this one without a question.
		const id = same.find((id) => isUnchanged(id) && !others.includes(id)) ?? randomUUID();
		const origin = documents.get(id)?.origin ?? 'file';
		put(
			documents,
			id,
			{
				origin: trusted.has(content) && origin === 'file' ? 'allowed' : origin,
				path: documents.get(id)?.path ?? path,
				real,
				content,
				isMine: documents.get(id)?.isMine
			},
			isInUse
		);
		put(written, path, content);
		const text = texts.get(id) ?? begun(id, source, form);
		Object.assign(text, { form, now: { content, source }, wasSame: true, shownFrom: undefined });
		// What somebody has only read is in the list, and nothing to speak of.
		text.other = others.find(
			(other) =>
				(!isAsItWas(other) || documents.get(other)?.isMine) &&
				documents.get(other)?.settled !== digest(texts.get(other)!.text)
		);
		text.closed.clear();
		// One that has the same text as this one has nothing to add.
		for (const other of same)
			if (other !== id && !others.includes(other)) {
				texts.delete(other);
				drafts.remove(other);
			}
		open = id;
		await remember();
		keep(id, text);
		return show(id, text);
	}

	/** `openPath`, after a save of this file */
	async function openAfterSaving(
		path: string | undefined,
		isAsItIs: boolean,
		isWanted?: () => boolean
	) {
		if (path === undefined) return undefined;
		await free(path);
		return inTurn(() => openPath(path, isAsItIs, isWanted));
	}

	type Outcome = { written: string } | { found: string } | 'risk' | 'slow' | Problem;
	/**
	 * Write to `path`, if there is what the author knows of, or `agreed`. A drive can take long or hang, so the turn of others only waits for what comes
	 * before and after. If it is `slow`, the author does not wait either. It goes on, and ends as it would have. `onwritten` is a part of that.
	 */
	async function write(
		id: string | undefined,
		path: string,
		text: string,
		expected: string | undefined,
		agreed: string | undefined,
		onwritten?: () => void
	): Promise<Outcome> {
		if (!(await free(path)))
			return {
				problem: `${basename(path)} is still being saved from before. Save it again when that is done, or choose “Save as…” in the File menu.`
			};
		const content = digest(text);
		type Begun = { now: Writing; outcome: Promise<Outcome> };
		const begun = await inTurn(async (): Promise<Begun | { found: string } | Problem> => {
			const real = await realOf(path);
			const now: Writing = {
				id,
				path,
				real,
				copy: copyFor(real ?? path),
				isSlow: false,
				end: ready
			};
			let found: string | undefined;
			try {
				found = await disk.read(path).then(digest);
			} catch (error) {
				if (!isMissing(error)) return problemOf(basename(path), error);
			}
			const isExpected = [undefined, expected, agreed, content].includes(found);
			if (expected !== undefined && !isExpected) return { found: found! };
			// Written down before, in case that Distill ends in between.
			let older: string | undefined;
			if (id !== undefined) {
				older = documents.get(id)?.next?.copy;
				const known: Known = {
					origin: 'file',
					...documents.get(id),
					next: { path, content, copy: now.copy }
				};
				if (known.path !== undefined && known.path !== path) moved.add(id);
				put(documents, id, known, isInUse);
				await remember();
			}
			writing.add(now);
			const outcome = perform(now, text, onwritten);
			// The copy of a save that nobody has heard the end of. While this one is not in its file, that can be the only whole text.
			void outcome.then((result) => {
				const isDone = typeof result === 'object' && 'written' in result;
				const isInUse = [...writing].some(({ copy }) => copy === older);
				if (isDone && older !== undefined && !isInUse) disk.remove(older).catch(console.error);
			});
			now.end = outcome.then(() => {});
			return { now, outcome };
		});
		if (!('outcome' in begun)) return begun;
		const { now, outcome } = begun;
		let timer: NodeJS.Timeout | undefined;
		const enough = new Promise<'slow'>((resolve) => {
			timer = setTimeout(resolve, slow, 'slow').unref();
		});
		const first = await Promise.race([outcome, enough]);
		clearTimeout(timer);
		if (first === 'slow') {
			now.isSlow = true;
			say();
		}
		return first;
	}

	/** The part of `write` that can take long, and what is known after it. It never throws. */
	async function perform(now: Writing, text: string, onwritten?: () => void): Promise<Outcome> {
		const { id, path, real, copy } = now;
		const content = digest(text);
		const failed = await disk
			.write(path, text, false, copy)
			.catch((error) => {
				if (!(error instanceof CannotReplace) || !risked.has(path)) throw error;
				return disk.write(path, text, true);
			})
			.then(
				() => undefined,
				(error) => ({ error })
			);
		const outcome = await inTurn(async (): Promise<Outcome> => {
			writing.delete(now);
			const known = id === undefined ? undefined : documents.get(id);
			/** Otherwise the author has saved it in another place meanwhile. */
			const isNow = isLast(now) || id === undefined;
			if (failed) {
				const { error } = failed;
				// If nobody answered, nobody knows what is in the file and next to it. `settle` finds out later.
				if (known && id !== undefined && isNow && !(error instanceof NoAnswer)) {
					moved.delete(id);
					put(documents, id, { ...known, next: undefined }, isInUse);
					await remember();
				}
				const problem = problemOf(basename(path), error);
				if (now.isSlow && isNow) {
					// What is open then can be another document, so “Save as…” would be the wrong advice.
					const advice =
						id === undefined ? 'Export it again.' : 'Open it in the File menu, and save it again.';
					failures.set(
						id ?? path,
						problemOf(basename(path), error, id === open ? undefined : advice).problem
					);
				}
				return error instanceof CannotReplace && !now.isSlow ? 'risk' : problem;
			}
			put(written, path, content);
			const { source } = readText(text);
			if (known && id !== undefined) {
				const { origin } = known;
				if (isNow) put(documents, id, { origin, path, real, content, isMine: true }, isInUse);
				// It was Distill that has changed this file, also if the author is saving the document elsewhere.
				else if (known.path === path) put(documents, id, { ...known, content }, isInUse);
			}
			for (const [other, { path: place }] of documents)
				if (place === path && texts.has(other))
					// It is no other program that has changed the file of those.
					Object.assign(texts.get(other)!, { now: { content, source }, wasSame: other === id });
			if (isNow) onwritten?.();
			await remember();
			return { written: content };
		}).catch((error) => {
			console.error(error);
			writing.delete(now);
			return problemOf(basename(path), error);
		});
		// Another program can have written to it at the end, when nobody looked.
		void look();
		return outcome;
	}

	/** Write, and ask the person if there is something to ask. Nothing else waits for their answer. */
	async function writeOrAsk(
		id: string | undefined,
		path: string,
		text: string,
		expected: string | undefined,
		onwritten?: () => void
	): Promise<{ written: string } | 'slow' | Problem | undefined> {
		let agreed: string | undefined;
		for (;;) {
			const outcome = await write(id, path, text, expected, agreed, onwritten);
			if (outcome === 'risk') {
				if (!(await ask.mayRisk(basename(path)))) return undefined;
				risked.add(path);
			} else if (typeof outcome === 'object' && 'found' in outcome) {
				const isOwn = id !== undefined && documents.get(id)?.path === path;
				const isKnown = isOwn && texts.get(id)?.wasSame === true;
				if (!(await ask.mayReplace(basename(path), isKnown))) return undefined;
				agreed = outcome.found;
			} else return outcome;
		}
	}

	/** Two that are saved at once are not both asked for a place. */
	let saving: Promise<unknown> = ready;
	function oneAfterTheOther<T>(what: () => Promise<T>): Promise<T> {
		const result = saving.then(what);
		saving = result.catch(() => {});
		return result;
	}

	/** What the person has asked for and is not done, with the questions that belong to it */
	const requests = new Set<Promise<unknown>>();
	/** When the last of that did not work, and when the person last changed their mind about it, by a clock that nobody can set */
	let [failedAt, cancelledAt] = [-Infinity, -Infinity];
	function requested<T extends object>(what: () => Promise<T | undefined>): Promise<T | undefined> {
		const result = oneAfterTheOther(what);
		const end: Promise<unknown> = result
			.then(
				(value) => {
					if (value === undefined) cancelledAt = performance.now();
					else if ('problem' in value) failedAt = performance.now();
				},
				() => void (failedAt = performance.now())
			)
			.finally(() => requests.delete(end));
		requests.add(end);
		return result;
	}

	/** The page has this text for a document. */
	function take({ id, version, source, isSample }: Said) {
		const text = texts.get(id) ?? begun(id, source);
		if (text.text !== source || text.version === 0) changes++;
		if (text.text !== source) text.savedAt = Date.now();
		Object.assign(text, { text: source, version, isSample });
		keep(id, text);
		say();
	}

	return {
		ready,
		/** Ends when nothing is being read or written. It waits for no dialog. */
		async settle() {
			await inTurn(async () => {});
			while (writing.size > 0) await Promise.all([...writing].map(({ end }) => end));
			await inTurn(async () => {});
		},

		/** Ends when nothing is left that the person has asked for. This waits for the dialogs, too. */
		requestsAreDone: () => Promise.all(requests),
		/**
		 * Whether some of that was not done in the end, after this time of `performance.now()`. Who saves and closes at once has not read yet
		 * what went wrong a moment before, and knows what they have cancelled.
		 */
		hasFailedSince: (time: number) => failedAt >= time - 1000 || cancelledAt >= time,
		hasRequests: () => requests.size > 0,

		// ── Whose text it is ──
		/** The page has a document that the author began here. */
		begin(id: string) {
			if (documents.has(id)) return;
			put(documents, id, { origin: 'own' }, isInUse);
			void inTurn(remember);
		},

		/** `file` for a document that is not known. */
		originOf: (id: string | undefined): Origin =>
			(id === undefined ? undefined : documents.get(id)?.origin) ?? 'file',

		/**
		 * Whether this text of a document may run without a sandbox. A document that something was pasted into may as soon
		 * as there is nothing in it any more that can run, such as after an undo.
		 */
		mayRun(id: string | undefined, text: string): boolean {
			const origin = this.originOf(id);
			return isTrusted(origin) || (origin === 'pasted' && !canRunPrograms(text));
		},

		/**
		 * Something was pasted into a document that comes from outside of the app, or from the document `from`. This holds
		 * whatever happens to the document later, unless the person allows it.
		 */
		paste(id: string, from: string | undefined, before: string, after: string) {
			const known = documents.get(id);
			if (!known || !isTrusted(known.origin) || from === id) return;
			if (from !== undefined && isTrusted(documents.get(from)?.origin)) return;
			if (!canRunPrograms(surroundings(before, after))) return;
			put(documents, id, { ...known, origin: 'pasted' }, isInUse);
			void inTurn(remember);
		},

		/** The person has said that its programs may run. */
		trust(id: string) {
			const known = documents.get(id);
			put(documents, id, { ...known, origin: 'allowed' }, isInUse);
			if (known?.content) put(trusted, known.content, true);
			return inTurn(remember);
		},

		// ── The page ──

		/**
		 * Read the drafts, and find out what the page shows first. A file that does not answer is not waited for long. The
		 * answer is where the drafts are that cannot be read.
		 */
		async load(patience = 2000): Promise<string[]> {
			const unread = await drafts.load();
			damaged = unread.length;
			await ready;
			for (const { id, text, form, savedAt } of drafts.all()) begun(id, text, form, savedAt);
			// If the record is gone, the last thing that was written is the best guess.
			const [newest] = [...texts].sort(([, a], [, b]) => b.savedAt - a.savedAt);
			if (!isRemembered) open = newest?.[0];
			const id = open;
			if (id === undefined) return unread;
			/** The page has begun with what there was. It is not taken away again. */
			let isLate = false;
			const isWanted = () => !isLate;
			const opened = inTurn(async () => {
				const text = texts.get(id);
				const path = (await settle(id))?.path;
				// There was no room for a draft, but the file is there.
				if (!text) return void (path !== undefined && (await openPath(path, false, isWanted)));
				text.shownFrom = { savedAt: text.savedAt, isInstead: false };
				await lookAt(id);
				if (isLate) return say();
				const document = documentOf(id, text);
				const isAsItWasInFile = digest(writtenAs(text)) === document.file?.content;
				if (path !== undefined && toShow(document, isAsItWasInFile) === 'file')
					await openPath(path, true, isWanted);
			}).catch(console.error);
			await Promise.race([opened, new Promise((resolve) => setTimeout(resolve, patience))]);
			isLate = true;
			watchOpen();
			// What a crash has left next to other files.
			void inTurn(async () => {
				for (const other of [...documents.keys()]) await settle(other);
			});
			return unread;
		},

		/** What the page has to show when it is loaded, also if it is loaded again. */
		opening(): Opening | undefined {
			const text = open === undefined ? undefined : texts.get(open);
			return text && !(text.isSample && !documents.get(open!)?.path)
				? { id: open!, source: text.text }
				: undefined;
		},
		stateOf,
		/** A draft was written, or cannot be. That is tried again every few seconds. */
		draftsChanged: () => (drafts.problem() ? void look() : say()),

		/** Take what the page has. The answer is which texts are known here now. */
		hear({ shown, waiting }: PageNow): number[] {
			const taken: number[] = [];
			for (const said of waiting)
				try {
					take(said);
					taken.push(said.version);
				} catch (error) {
					// The others have nothing to do with it.
					console.error(error);
				}
			if (open !== shown && texts.has(shown)) {
				// The page has gone back to another document, and nobody has looked at its file meanwhile.
				const hasFile = documents.get(shown)?.path !== undefined;
				if (hasFile) texts.get(shown)!.now = undefined;
				setOpen(shown);
				say();
				if (hasFile) void look();
			}
			return taken;
		},

		/** Grows with every text that comes from the page. */
		changes: () => changes,

		/** What there is besides the open document, the newest first. */
		list: (): DraftEntry[] =>
			[...texts]
				.filter(([id, text]) => id !== open && needsDraft(documentOf(id, text)))
				.map(([id, text]) => entryOf(id, text))
				.sort((a, b) => b.savedAt - a.savedAt),

		openDraft: (id: string) =>
			inTurn(async (): Promise<Opening | undefined> => {
				const text = texts.get(id);
				if (!text) return undefined;
				await lookAt(id);
				text.closed.clear();
				return show(id, text);
			}),

		remove(id: string) {
			if (id === open) return;
			texts.delete(id);
			drafts.remove(id);
			say();
		},

		/** The author has read a notice. */
		dismiss(notice: DeskNotice) {
			const text = open === undefined ? undefined : texts.get(open);
			if (notice.kind === 'damaged') damaged = 0;
			else if (notice.kind === 'forgotten') hasForgotten = false;
			else if (notice.kind === 'failed') {
				const told = [...failures].find(([, problem]) => problem === notice.problem);
				if (told) failures.delete(told[0]);
			} else text?.closed.add(nameOfNotice(notice, text.now));
			if (notice.kind === 'version') {
				settleOther(open!);
				void remember();
			}
			say();
		},

		/** Something may have written to the file of the open document. */
		look,

		/** The documents whose last text is nowhere but here. */
		async lost(): Promise<{ id: string; title: string }[]> {
			// A file that has the text of a document now can have another one later.
			await look();
			return unsafe().map(named);
		},
		/** Without a look at the files, so nothing that was in them once counts. */
		lostWithoutFiles: () =>
			[...texts]
				.filter(([id, text]) => {
					const { file, ...document } = documentOf(id, text);
					return !isSafe({ ...document, file: file && { ...file, now: undefined } });
				})
				.map(named),

		// ── Files ──

		async open(): Promise<Opening | Problem | undefined> {
			return openAfterSaving(await ask.whichFile(), false);
		},

		/** What is at a path that the person has dropped on the window. */
		openAt: (path: string, isWanted?: () => boolean) => openAfterSaving(path, false, isWanted),

		/** What is in the file of a document now, whatever the author has made of it. */
		openFileOf: (id: string) => openAfterSaving(documents.get(id)?.path, true),

		/**
		 * If `isSlow`, it is not done yet, and goes on.
		 * Save a document as it is now, with `source` if the page has a newer text for it.
		 */
		save(
			id: string,
			source: string | undefined,
			isElsewhere: boolean
		): Promise<{ name: string; isSlow?: boolean } | Problem | undefined> {
			// The author can go on typing while this waits for something.
			const text = texts.get(id) ?? begun(id, source ?? '');
			if (source !== undefined && source !== text.text)
				Object.assign(text, { text: source, savedAt: Date.now() });
			keep(id, text);
			const saved = text.text;
			return requested(async () => {
				await inTurn(() => settle(id));
				const known = documents.get(id);
				const own = isElsewhere ? undefined : known?.path;
				const path = own ?? (await ask.whereToSave(nameOf(id) ?? fileNameOf(titleOf(saved))));
				if (path === undefined) return undefined;
				const now = writtenAs({ text: saved, form: text.form });
				const expected = path === known?.path ? known.content : written.get(path);
				failures.delete(id);
				const outcome = await writeOrAsk(id, path, now, expected, () => {
					const { crlf, details } = readText(now);
					if (isTrusted(documents.get(id)?.origin)) put(trusted, digest(now), true);
					// It can have been deleted from the list, and then opened again as a new one.
					if (texts.get(id) !== text) return;
					text.form = { crlf, details };
					text.shownFrom = text.other = undefined;
					text.closed.clear();
					keep(id, text);
					watchOpen();
				});
				if (outcome === undefined || (outcome !== 'slow' && 'problem' in outcome)) {
					await look();
					return outcome;
				}
				await inTurn(async () => say());
				return { name: basename(path), ...(outcome === 'slow' && { isSlow: true }) };
			});
		},

		export: (name: string, text: string) =>
			requested(async (): Promise<{ name: string } | Problem | undefined> => {
				const path = await ask.whereToSave(basename(name));
				if (path === undefined) return undefined;
				failures.delete(path);
				const outcome = await writeOrAsk(undefined, path, text, written.get(path));
				if (outcome === undefined || (outcome !== 'slow' && 'problem' in outcome)) return outcome;
				return { name: basename(path) };
			})
	};
}
export type Documents = ReturnType<typeof createDocuments>;
