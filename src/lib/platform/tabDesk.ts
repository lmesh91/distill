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
import type { Desk, DeskNotice, DeskState, DraftEntry, Opening } from './platform.ts';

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

/** The desk of a tab in a browser. All tabs have the same drafts, and each has its own open document. */
export function createTabDesk(owner: () => string, files: TabFiles): Desk {
	/** What was opened in this tab, by the name that the page has for it. */
	const opened = new Map<string, OpenDocument>();
	const notes = new Map<string, Notes>();
	/** What the page shows. */
	let open = { id: '', source: '', isSample: false };
	let problem: 'full' | 'unavailable' | undefined;
	/** The drafts in the list. One can be deleted in another tab before it is opened here. */
	let listed: Draft[] = [];
	const listeners = new Set<(state: DeskState) => void>();

	let drafts: Drafts | undefined;
	let draftsOwner = '';
	function kept(): Drafts {
		if (!drafts || draftsOwner !== owner())
			drafts = createDrafts(
				() => localStorage,
				() => sessionStorage,
				(draftsOwner = owner())
			);
		return drafts;
	}

	function state(): DeskState {
		const { restored, elsewhere } = notes.get(open.id) ?? {};
		const notices: DeskNotice[] = [];
		if (problem) notices.push({ kind: 'problem', problem, isOther: false });
		if (elsewhere)
			notices.push({
				kind: 'tab',
				entry: entryOf(elsewhere.draft),
				isSeparate: elsewhere.isSeparate
			});
		if (restored) notices.push({ kind: 'draft', savedAt: restored.savedAt, isInstead: false });
		return { id: open.id, fileName: opened.get(open.id)?.fileName, notices };
	}
	const say = () => listeners.forEach((run) => run(state()));

	/** Keep what the author has now, or forget the draft of a document that is as it was opened. */
	function save() {
		const document = opened.get(open.id);
		if (!document) return;
		const result = keepDraft(kept(), document, open.source, { isSample: open.isSample });
		problem = result.problem;
		opened.set(open.id, result.document);
		if (result.other)
			notes.set(open.id, {
				...notes.get(open.id),
				elsewhere: { draft: result.other, isSeparate: true }
			});
		say();
	}
	const steady = createSteady(save, { quiet: 400, most: 1000 });

	/** Another tab wrote a newer version of what is open here. */
	function hear(event: StorageEvent) {
		const document = opened.get(open.id);
		const draft = kept().written(event);
		if (!document || draft?.id !== document.draftId || draft.revision === document.known?.revision)
			return;
		// Both tabs wrote at the same moment, and this version is the one that gets a draft of its own.
		if (document.known && kept().hasToGo(document.draftId, document.known.revision)) return save();
		notes.set(open.id, { ...notes.get(open.id), elsewhere: { draft, isSeparate: false } });
		say();
	}

	function openingOf(draft: Draft, note: Notes): Opening {
		// A draft that was open before is the same document for undo.
		const before = [...opened].find(([, document]) => document.draftId === draft.id)?.[0];
		const id = before ?? crypto.randomUUID();
		const { fileName, crlf, details, versionOf } = draft;
		opened.set(id, {
			draftId: draft.id,
			fileName,
			crlf,
			details,
			// A draft is in no file yet, so it stays one.
			saved: '',
			known: draft,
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
			const keep = () => steady.now();
			window.addEventListener('pagehide', keep);
			window.addEventListener('storage', hear);
			document.addEventListener('visibilitychange', keep);
			return () => {
				listeners.delete(run);
				steady.now();
				window.removeEventListener('pagehide', keep);
				window.removeEventListener('storage', hear);
				document.removeEventListener('visibilitychange', keep);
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
			opened.set(id, { draftId: crypto.randomUUID(), saved: source, isOwn: true });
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
			listed = kept()
				.all()
				.filter(
					({ id, revision }) =>
						id !== document?.draftId ||
						(document.known !== undefined && revision !== document.known.revision)
				);
			return listed.map(entryOf);
		},
		openDraft({ id, revision }) {
			// What is open here can be another version of it.
			const draft = kept().get(id, revision) ?? listed.find((d) => d.revision === revision);
			return draft && openingOf(draft, {});
		},
		remove({ id, revision }) {
			kept().remove(id, revision);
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
				opened.set(id, {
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
		},

		dismiss(notice) {
			const { restored, elsewhere } = notes.get(open.id) ?? {};
			if (notice.kind === 'tab') notes.set(open.id, { restored });
			if (notice.kind === 'draft') notes.set(open.id, { elsewhere });
			say();
		}
	};
}
