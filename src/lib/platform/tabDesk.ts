import {
	createDrafts,
	fileNameOf,
	keepDraft,
	readText,
	titleOf,
	writeText,
	type Draft,
	type Drafts,
	type OpenDocument
} from '../editor/drafts.ts';
import { createSteady } from '../editor/steady.ts';
import type { Desk, DeskNotice, DeskState, DraftEntry, DraftProblem, Opening } from './platform.ts';

/** A file that the person has chosen, and that is not read yet. */
export interface ChosenFile {
	/** Fails with words for the author. */
	read(): Promise<{ name: string; text: string }>;
}

export interface TabFiles {
	choose(): Promise<ChosenFile | undefined>;
	download(name: string, text: string): void;
}

/** What the author should know of a document until they close it. */
interface Notes {
	restored?: Draft;
	/** What another tab made of it. `isSeparate`: this tab has gone on, so there are two. */
	elsewhere?: { draft: Draft; isSeparate: boolean };
}

const entryOf = ({ id, revision, title, fileName, savedAt, versionOf }: Draft): DraftEntry => ({
	id,
	revision,
	title,
	fileName,
	savedAt,
	isSeparate: versionOf !== undefined
});

type Listening = Pick<EventTarget, 'addEventListener' | 'removeEventListener'>;

/** The tab. It hears when it is hidden or closed, and what the other tabs write. */
export interface Tab {
	window: Listening & Pick<Window, 'localStorage' | 'sessionStorage'>;
	document: Listening;
}

/** A text that could not be written, and which document has it. */
interface Unkept {
	source: string;
	isSample: boolean;
	problem: DraftProblem;
}

/**
 * The desk of a tab in a browser. All tabs have the same drafts, and each has its own open document.
 *
 * The server makes one, too, when it renders the page, and has no `browser`.
 */
export function createTabDesk(
	owner: () => string,
	files: TabFiles,
	browser: () => Tab = () => ({ window, document })
): Desk {
	/** What was opened in this tab, by the name that the page has for it. */
	const opened = new Map<string, OpenDocument>();
	/** Where the drafts of each of them are. Who is signed in can change, and what is open still belongs to who began it. */
	const homes = new Map<string, Drafts>();
	const homeOf = (id: string) => homes.get(id) ?? kept();
	const place = (id: string, document: OpenDocument) => {
		opened.set(id, document);
		homes.set(id, kept());
	};
	const notes = new Map<string, Notes>();
	/** What the page shows. */
	let open = { id: '', source: '', isSample: false };
	/** Without room, a text is only here. It is tried again whenever something is written or deleted. */
	const unkept = new Map<string, Unkept>();
	/** What the author can click on, by its revision. Another tab can delete it or write a newer one before that. */
	const offered = new Map<string | undefined, Draft>();
	function offer(draft: Draft): DraftEntry {
		offered.delete(draft.revision);
		offered.set(draft.revision, draft);
		for (const oldest of offered.keys()) {
			if (offered.size <= 200) break;
			offered.delete(oldest);
		}
		return entryOf(draft);
	}
	const listeners = new Set<(state: DeskState) => void>();

	let drafts: Drafts | undefined;
	let draftsOwner = '';
	function kept(): Drafts {
		if (!drafts || draftsOwner !== owner())
			drafts = createDrafts(
				() => browser().window.localStorage,
				() => browser().window.sessionStorage,
				(draftsOwner = owner())
			);
		return drafts;
	}

	function state(): DeskState {
		const { restored, elsewhere } = notes.get(open.id) ?? {};
		const notices: DeskNotice[] = [];
		const own = unkept.get(open.id);
		const { problem } = own ?? [...unkept.values()].at(-1) ?? {};
		if (problem) notices.push({ kind: 'problem', problem, isOther: !own });
		if (elsewhere)
			notices.push({
				kind: 'tab',
				entry: offer(elsewhere.draft),
				isSeparate: elsewhere.isSeparate
			});
		if (restored) notices.push({ kind: 'draft', savedAt: restored.savedAt, isInstead: false });
		return { id: open.id, fileName: opened.get(open.id)?.fileName, notices };
	}
	const say = () => listeners.forEach((run) => run(state()));

	/** Keep a text, or forget the draft of a document that is as it was opened. */
	function keep(id: string, source: string, isSample: boolean) {
		const document = opened.get(id);
		if (!document) return;
		const result = keepDraft(homeOf(id), document, source, { isSample });
		if (result.problem) unkept.set(id, { source, isSample, problem: result.problem });
		else unkept.delete(id);
		opened.set(id, result.document);
		if (result.other)
			notes.set(id, {
				...notes.get(id),
				elsewhere: { draft: result.other, isSeparate: true }
			});
	}
	let again: ReturnType<typeof setTimeout> | undefined;
	function save() {
		clearTimeout(again);
		for (const [id, { source, isSample }] of [...unkept])
			if (id !== open.id) keep(id, source, isSample);
		// This one is written last, so a reload goes on with it.
		keep(open.id, open.source, open.isSample);
		// Another tab can have made room.
		if (unkept.size > 0) again = setTimeout(save, 5000);
		say();
	}
	const steady = createSteady(save, { quiet: 400, most: 1000 });

	/** Another tab wrote a newer version of what is open here. */
	function hear(event: StorageEvent) {
		const document = opened.get(open.id);
		const home = homeOf(open.id);
		const draft = home.written(event);
		if (!document || draft?.id !== document.draftId || draft.revision === document.known?.revision)
			return;
		// Both tabs wrote at the same moment, and this version is the one that gets a draft of its own.
		if (document.known && home.hasToGo(document.draftId, document.known.revision)) return save();
		notes.set(open.id, { ...notes.get(open.id), elsewhere: { draft, isSeparate: false } });
		say();
	}

	/** `isThere`: it is still among the drafts, and not only known here. */
	function openingOf(draft: Draft, note: Notes, isThere = true): Opening {
		// A draft that was open before is the same document for undo, unless that has a text that is nowhere else.
		const before = [...opened].find(
			([id, document]) => document.draftId === draft.id && !unkept.has(id)
		)?.[0];
		const id = before ?? crypto.randomUUID();
		const { fileName, crlf, details, versionOf } = draft;
		place(id, {
			draftId: draft.id,
			fileName,
			crlf,
			details,
			// A draft is in no file yet, so it stays one.
			saved: '',
			known: isThere ? draft : undefined,
			versionOf
		});
		notes.set(id, note);
		return { id, source: draft.source };
	}

	let latestFile = 0;

	return {
		hasFiles: false,
		keeper: { name: 'This browser', where: 'in this browser' },
		subscribe(run) {
			listeners.add(run);
			run(state());
			const tab = browser();
			const written = (event: Event) => hear(event as StorageEvent);
			tab.window.addEventListener('pagehide', steady.now);
			tab.window.addEventListener('storage', written);
			tab.document.addEventListener('visibilitychange', steady.now);
			return () => {
				listeners.delete(run);
				steady.now();
				clearTimeout(again);
				tab.window.removeEventListener('pagehide', steady.now);
				tab.window.removeEventListener('storage', written);
				tab.document.removeEventListener('visibilitychange', steady.now);
			};
		},

		start() {
			const last = kept().reopened();
			if (!last) return undefined;
			const other = last.versionOf ? kept().get(last.versionOf) : undefined;
			return openingOf(last, {
				restored: last,
				elsewhere: other && { draft: other, isSeparate: true }
			});
		},
		begin(source) {
			const id = crypto.randomUUID();
			place(id, { draftId: crypto.randomUUID(), saved: source, isOwn: true });
			return { id, source, isOwn: true };
		},
		put(id, source, isSample) {
			const isAnother = id !== open.id;
			if (isAnother && steady.isWaiting()) steady.now();
			open = { id, source, isSample };
			// A reload right after this shows it again.
			if (isAnother) steady.now();
			else steady.later();
		},
		keep: steady.now,

		list() {
			const document = opened.get(open.id);
			const others = kept()
				.all()
				.filter(
					({ id, revision }) =>
						id !== document?.draftId ||
						(document.known !== undefined && revision !== document.known.revision)
				);
			const waiting = [...unkept]
				.filter(([id]) => id !== open.id)
				.map(([id, { source }]) => ({
					id,
					revision: `unkept ${id}`,
					title: titleOf(source),
					fileName: opened.get(id)?.fileName,
					savedAt: Date.now()
				}));
			// The older version of such a text is not what the author would look for.
			const isOlder = (draft: Draft) =>
				waiting.some(({ id }) => opened.get(id)?.draftId === draft.id);
			return [...waiting, ...others.filter((draft) => !isOlder(draft)).map(offer)];
		},
		openDraft({ id, revision }) {
			if (revision === `unkept ${id}`) {
				// There can be room for it since it was listed.
				const source = unkept.get(id)?.source ?? opened.get(id)?.known?.source;
				return source === undefined ? undefined : { id, source };
			}
			const there = kept().get(id, revision);
			// Another tab can have deleted it. Who asks for it here wants to have it again.
			const draft = there ?? offered.get(revision);
			return draft && openingOf(draft, {}, there !== undefined);
		},
		remove({ id, revision }) {
			if (revision === `unkept ${id}`) {
				unkept.delete(id);
				const document = opened.get(id);
				if (document?.known) homeOf(id).remove(document.draftId, document.known.revision);
			} else kept().remove(id, revision);
			const note = notes.get(open.id);
			if (note?.elsewhere?.draft.id === id) notes.set(open.id, { restored: note.restored });
			save();
		},

		async open() {
			const chosen = await files.choose();
			if (!chosen) return undefined;
			const number = ++latestFile;
			try {
				const { name, text } = await chosen.read();
				// Another file was chosen since.
				if (number !== latestFile) return undefined;
				const { source, crlf, details } = readText(text);
				const id = crypto.randomUUID();
				place(id, {
					draftId: crypto.randomUUID(),
					fileName: name,
					crlf,
					details,
					saved: source
				});
				return { id, source };
			} catch (e) {
				if (number === latestFile) throw e;
				return undefined;
			}
		},
		async save(id, source) {
			const document = opened.get(id);
			if (!document) return;
			const name = document.fileName ?? fileNameOf(titleOf(source));
			files.download(name, writeText(source, document.crlf, document.details));
			// The file can be lost, so the draft stays as well.
			opened.set(id, { ...document, fileName: name, saved: source, isDownloaded: true });
			if (id === open.id) save();
		},
		async export(name, text) {
			files.download(name, text);
			return true;
		},

		dismiss(notice) {
			const { restored, elsewhere } = notes.get(open.id) ?? {};
			if (notice.kind === 'tab') notes.set(open.id, { restored });
			if (notice.kind === 'draft') notes.set(open.id, { elsewhere });
			say();
		}
	};
}
