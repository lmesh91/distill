import { withoutComments } from '../document/comments.ts';
/**
 * What the author has written, kept in the browser until it is saved to a file.
 *
 * Every document that is edited has a draft of its own, and opening another one does not touch it. The tab
 * remembers which draft it has open, so a reload goes on with it. Drafts belong to an account, and only the
 * author deletes them: if there is no room for another one, the author has to know.
 *
 * Two tabs can have the same draft open and write at the same moment, and the browser has no way to read and
 * write in one go. So a version is never written over. Each has a place of its own, says which version it comes
 * after, and only when it is there is that one deleted. Whatever two tabs do, both of their versions are there,
 * and one of them becomes a draft of its own.
 */
export interface Draft {
	id: string;
	/** The name of this version. Every write gives a new one. */
	revision: string;
	/** What the author sees in the list. */
	title: string;
	source: string;
	/** The file that it was opened from. */
	fileName?: string;
	/** How the file ends its lines, if not with a line feed. */
	crlf?: boolean;
	details?: FileDetails;
	savedAt: number;
	/** The version that this one was made from. */
	after?: string;
	/** The draft that this one was a version of, before two tabs changed it. */
	versionOf?: string;
}

/** What a file has that the editor does not show, so that it is still there when the file is saved. */
export interface FileDetails {
	/** It begins with a byte order mark. */
	mark?: boolean;
	/** The file as it was, if its lines do not all end in the same way. */
	original?: string;
}

type Store = Pick<Storage, 'getItem' | 'setItem' | 'removeItem' | 'key' | 'length'>;

/** `full` can be helped by deleting drafts, and `unavailable` cannot. */
export type SaveResult =
	| { kind: 'saved'; draft: Draft }
	| { kind: 'conflict'; other: Draft }
	| { kind: 'full' }
	| { kind: 'unavailable' };

function readDraft(text: string | null): Draft | undefined {
	if (text === null) return undefined;
	try {
		const draft = JSON.parse(text) as Draft | null;
		const isDraft =
			typeof draft?.id === 'string' &&
			typeof draft.revision === 'string' &&
			typeof draft.source === 'string' &&
			typeof draft.title === 'string' &&
			typeof draft.savedAt === 'number';
		return isDraft ? draft : undefined;
	} catch {
		return undefined;
	}
}

const isFull = (e: unknown) =>
	/QuotaExceeded|NS_ERROR_DOM_QUOTA/.test(e instanceof Error ? `${e.name} ${e.message}` : '');

/** `lasting` is shared by all tabs, and `tab` belongs to this one. Each can be missing. */
export function createDrafts(
	lasting: () => Store,
	tab: () => Pick<Store, 'getItem' | 'setItem' | 'removeItem'>,
	owner: string,
	newRevision: () => string = () => crypto.randomUUID()
) {
	const prefix = `distill:draft:${encodeURIComponent(owner)}:`;
	const openKey = `distill:open-draft:${encodeURIComponent(owner)}`;
	const attempt = <T>(what: () => T, otherwise: T): T => {
		try {
			return what();
		} catch {
			return otherwise;
		}
	};
	const placeOf = (d: Pick<Draft, 'id' | 'revision'>) => `${prefix}${d.id}@${d.revision}`;
	/** Everything that is kept, with its place. A version that another one comes after is out of date. */
	const kept = (): { place: string; draft: Draft }[] => {
		const store = lasting();
		const places = Array.from({ length: store.length }, (_, i) => store.key(i));
		const found = places
			.filter((k): k is string => k !== null && k.startsWith(prefix))
			.flatMap((place) => {
				const draft = readDraft(store.getItem(place));
				return draft ? [{ place, draft }] : [];
			});
		const replaced = new Set(found.map(({ draft }) => draft.after));
		return found.filter(({ draft }) => !replaced.has(draft.revision));
	};
	/** The versions of a draft: one, unless two tabs went on from the same one. Every tab has the same order. */
	const versions = (id: string) =>
		kept()
			.filter(({ draft }) => draft.id === id)
			.sort((a, b) => (a.draft.revision < b.draft.revision ? -1 : 1));
	const get = (id: string, revision?: string): Draft | undefined =>
		attempt(() => {
			const found = versions(id).map(({ draft }) => draft);
			return found.find((d) => d.revision === revision) ?? found[0];
		}, undefined);
	const open = (id: string, revision = ''): void =>
		attempt(() => tab().setItem(openKey, JSON.stringify([id, revision])), undefined);
	const write = (draft: Draft): 'full' | 'unavailable' | undefined => {
		try {
			lasting().setItem(placeOf(draft), JSON.stringify(draft));
			return undefined;
		} catch (e) {
			return isFull(e) ? 'full' : 'unavailable';
		}
	};
	const remove = (id: string, known?: string): void =>
		attempt(() => {
			const store = lasting();
			const places = Array.from({ length: store.length }, (_, i) => store.key(i));
			for (const place of places) {
				if (!place?.startsWith(prefix)) continue;
				const draft = readDraft(store.getItem(place));
				if (draft?.id === id && (known === undefined || draft.revision === known))
					store.removeItem(place);
			}
		}, undefined);

	return {
		/** The newest first. */
		all: (): Draft[] =>
			attempt(() => kept().map(({ draft }) => draft), []).sort((a, b) => b.savedAt - a.savedAt),
		get,
		/** The draft that another tab has just written, from a `storage` event. */
		written(event: Pick<StorageEvent, 'key' | 'newValue'>): Draft | undefined {
			return event.key?.startsWith(prefix) ? readDraft(event.newValue) : undefined;
		},
		/** The draft that this tab had open before it was loaded again. */
		reopened(): Draft | undefined {
			const text = attempt(() => tab().getItem(openKey), null);
			if (!text) return undefined;
			const [id, revision] = attempt(() => JSON.parse(text) as string[], [text]);
			return get(id, revision);
		},
		/** A reload of this tab goes on with this draft. */
		open,
		/** This tab has something open that is no draft. The drafts stay. */
		close: (): void => attempt(() => tab().removeItem(openKey), undefined),
		/**
		 * Write a new version after `known`, unless another tab has gone on from there. If both did so at the same
		 * moment, both versions are there, and the one that comes later in the order that both know has to go.
		 */
		save(draft: Omit<Draft, 'revision' | 'after'>, known?: string): SaveResult {
			const others = attempt(() => versions(draft.id), []).map((v) => v.draft);
			const isKept = others.some((d) => d.revision === known);
			const other = others.find((d) => d.revision !== known);
			if (other && (!isKept || other.revision < known!)) return { kind: 'conflict', other };
			const next: Draft = { ...draft, revision: newRevision(), after: known };
			const problem = write(next);
			if (problem) return { kind: problem };
			if (known !== undefined) remove(draft.id, known);
			open(draft.id, next.revision);
			return { kind: 'saved', draft: next };
		},
		/** Whether another tab has a version of this draft that did not come from `known`, which has to go. */
		hasToGo(id: string, known: string): boolean {
			const found = attempt(() => versions(id), []);
			return found.some((v) => v.draft.revision === known) && found[0].draft.revision !== known;
		},
		/** Delete a draft, or only the version `known` of it. */
		remove
	};
}
export type Drafts = ReturnType<typeof createDrafts>;

/** A document that is open in this tab, and what the tab knows of its draft. */
export interface OpenDocument {
	draftId: string;
	fileName?: string;
	crlf?: boolean;
	details?: FileDetails;
	/** Its text began here, and not in a file or an older draft. */
	isOwn?: boolean;
	/** The text that the author did not write, or that is in a file already. */
	saved: string;
	/** The author saved it to a file. That can be lost, so its draft stays. */
	isDownloaded?: boolean;
	/** The version of the draft that this tab read or wrote last. */
	known?: Pick<Draft, 'revision' | 'source' | 'fileName'>;
	versionOf?: string;
}

export interface Kept {
	document: OpenDocument;
	problem?: 'full' | 'unavailable';
	/** Another tab changed the draft as well. That version stays, and this one has a draft of its own. */
	other?: Draft;
}

/**
 * Keep `source`, which is what the author has in `document` now.
 *
 * Text that is as it was opened needs no draft, and one that was made in between is out of date. A tab where
 * nothing has changed since its last version writes nothing, because another tab can be further.
 */
export function keepDraft(
	drafts: Drafts,
	document: OpenDocument,
	source: string,
	{
		isSample = false,
		now = Date.now(),
		newId = () => crypto.randomUUID() as string
	}: { isSample?: boolean; now?: number; newId?: () => string } = {}
): Kept {
	const { draftId, fileName, crlf, details, known, versionOf } = document;
	const isOriginal = isSample || (source === document.saved && !document.isDownloaded);
	if (isOriginal || (!known && source.trim() === '')) {
		if (known) drafts.remove(draftId, known.revision);
		drafts.close();
		return { document: { ...document, known: undefined } };
	}
	const isWritten = known?.source === source && known.fileName === fileName;
	if (isWritten && !drafts.hasToGo(draftId, known.revision)) {
		drafts.open(draftId, known.revision);
		return { document };
	}
	const draft = { title: titleOf(source), source, fileName, crlf, details, savedAt: now };
	const written = (id: string, from: string | undefined, result: SaveResult): Kept =>
		result.kind === 'saved'
			? { document: { ...document, draftId: id, known: result.draft, versionOf: from } }
			: { document, problem: result.kind === 'full' ? 'full' : 'unavailable' };
	const result = drafts.save({ ...draft, id: draftId, versionOf }, known?.revision);
	if (result.kind !== 'conflict') return written(draftId, versionOf, result);
	const id = newId();
	const separate = drafts.save({ ...draft, id, versionOf: draftId });
	if (separate.kind === 'saved' && known) drafts.remove(draftId, known.revision);
	return { ...written(id, draftId, separate), other: result.other };
}

const isLetter = (c: string) => /[\p{L}\p{N}]/u.test(c);

/** How the paragraphs in the text of a blank document begin. They are no name for what somebody makes of it. */
export const BLANK_HINTS = ['Type `/` on an empty line', 'Everything else is text in Markdown'];

/** What to call a document: the first theorem, or else its first heading, or its first words. */
export function titleOf(source: string): string {
	const lines = source.split('\n');
	for (const line of withoutComments(lines)) {
		const named = /^(?:distill\s+)?(?:theorem|lemma|def|structure|inductive)\s+(\S.*)$/.exec(
			line.trim()
		)?.[1];
		if (named)
			return named
				.split(/[({:[]/)[0]
				.trim()
				.slice(0, 60);
	}
	// Text between proofs is a comment for Lean, and can be a heading. What is in a block of code there is an example.
	let isExample = false;
	const prose = lines
		.map((l) => {
			const text = l.trim().replace(/^(?:\/-[!-]?|--)\s*/, '');
			return text.endsWith('-/') ? text.slice(0, -2).trimEnd() : text;
		})
		.filter((l) => {
			if (l.startsWith('```')) isExample = !isExample;
			return !isExample && !l.startsWith('```');
		});
	const isName = (l: string) =>
		l !== '' &&
		isLetter(l[0]) &&
		!/^(?:import|open)\b/.test(l) &&
		!BLANK_HINTS.some((hint) => l.startsWith(hint));
	const headings = prose.flatMap((l) => (/^#+\s/.test(l) ? [l.replace(/^#+\s*/, '')] : []));
	const words = headings.find(isName) ?? prose.find(isName);
	return words?.slice(0, 60) ?? 'Untitled';
}

/** A name for a file, which every system accepts. */
export function fileNameOf(title: string): string {
	const name = [...title.normalize('NFC')].map((c) => (isLetter(c) ? c : ' ')).join('');
	return `${name.trim().split(/\s+/).join('-').toLowerCase() || 'document'}.lean`;
}

/** The text of a file, with the line ends of the editor. `crlf` and `details` say how to write it back. */
export function readText(text: string): { source: string; crlf: boolean; details?: FileDetails } {
	const mark = text.startsWith('\ufeff');
	const withoutMark = mark ? text.slice(1) : text;
	const all = withoutMark.split('\n').length - 1;
	const windows = withoutMark.split('\r\n').length - 1;
	const isMixed = windows > 0 && windows < all;
	return {
		source: withoutMark.replaceAll('\r\n', '\n'),
		crlf: windows > 0,
		...((mark || isMixed) && {
			details: { ...(mark && { mark }), ...(isMixed && { original: withoutMark }) }
		})
	};
}

/** For each line of `lines`, the line of `original` that it is, if any. The order is kept. */
function matchLines(original: string[], lines: string[]): (number | undefined)[] {
	const found: (number | undefined)[] = lines.map(() => undefined);
	let start = 0;
	while (start < original.length && start < lines.length && original[start] === lines[start])
		found[start] = start++;
	let [a, b] = [original.length, lines.length];
	while (a > start && b > start && original[a - 1] === lines[b - 1]) found[--b] = --a;
	// The longest common part of what is between. An edit there is small, unless the author replaced everything.
	const [rows, columns] = [a - start, b - start];
	if (rows * columns === 0 || rows * columns > 4_000_000) return found;
	const width = columns + 1;
	const longest = new Uint32Array((rows + 1) * width);
	for (let i = rows - 1; i >= 0; i--)
		for (let j = columns - 1; j >= 0; j--)
			longest[i * width + j] =
				original[start + i] === lines[start + j]
					? longest[(i + 1) * width + j + 1] + 1
					: Math.max(longest[(i + 1) * width + j], longest[i * width + j + 1]);
	for (let i = 0, j = 0; i < rows && j < columns;) {
		if (original[start + i] === lines[start + j]) found[start + j++] = start + i++;
		else if (longest[(i + 1) * width + j] >= longest[i * width + j + 1]) i++;
		else j++;
	}
	return found;
}

/** The text for the file. What the author has not touched is as it was in there. */
export function writeText(
	source: string,
	crlf = false,
	{ mark, original }: FileDetails = {}
): string {
	const start = mark ? '\ufeff' : '';
	if (original === undefined) return start + (crlf ? source.replaceAll('\n', '\r\n') : source);
	const ends = [...original.matchAll(/\r?\n/g)].map(([end]) => end);
	const lines = source.split('\n');
	const from = matchLines(original.split(/\r?\n/), lines);
	// A new line ends like the one before it.
	let end = ends[0];
	return (
		start +
		lines
			.map((line, i) => {
				if (i === lines.length - 1) return line;
				end = ends[from[i] ?? -1] ?? end;
				return line + end;
			})
			.join('')
	);
}
