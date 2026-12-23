/**
 * What the author has written, kept in the browser until it is saved to a file.
 *
 * Every document that is edited has a draft of its own, and opening another one does not touch it. The tab
 * remembers which draft it has open, so a reload goes on with it. Storage can be full or not allowed, and
 * then the author has to know.
 */
export interface Draft {
	id: string;
	/** What the author sees in the list. */
	title: string;
	source: string;
	/** The file that it was opened from. */
	fileName?: string;
	/** How the file ends its lines, if not with a line feed. */
	crlf?: boolean;
	savedAt: number;
}

type Store = Pick<Storage, 'getItem' | 'setItem' | 'removeItem'>;

const draftsKey = 'distill:drafts';
const openKey = 'distill:open-draft';
const maxDrafts = 30;

function isDraft(d: unknown): d is Draft {
	const draft = d as Draft | null;
	return (
		typeof draft?.id === 'string' &&
		typeof draft.source === 'string' &&
		typeof draft.title === 'string' &&
		typeof draft.savedAt === 'number'
	);
}

/** `lasting` is shared by all tabs, and `tab` belongs to this one. Each can be missing. */
export function createDrafts(lasting: () => Store, tab: () => Store) {
	const attempt = <T>(what: () => T, otherwise: T): T => {
		try {
			return what();
		} catch {
			return otherwise;
		}
	};
	const all = (): Draft[] =>
		attempt(() => {
			const found: unknown = JSON.parse(lasting().getItem(draftsKey) ?? '[]');
			return Array.isArray(found) ? found.filter(isDraft) : [];
		}, []).sort((a, b) => b.savedAt - a.savedAt);

	return {
		/** The newest first. */
		all,
		/** The draft that this tab had open before it was loaded again. */
		reopened(): Draft | undefined {
			const id = attempt(() => tab().getItem(openKey), null);
			return id ? all().find((d) => d.id === id) : undefined;
		},
		/** Whether the draft is safe now. If there is no room, the oldest ones go, but never without need. */
		save(draft: Draft): boolean {
			let others = all()
				.filter((d) => d.id !== draft.id)
				.slice(0, maxDrafts - 1);
			for (;;) {
				const kept = [draft, ...others];
				const isSaved = attempt(() => {
					lasting().setItem(draftsKey, JSON.stringify(kept));
					return true;
				}, false);
				if (isSaved) {
					attempt(() => tab().setItem(openKey, draft.id), undefined);
					return true;
				}
				if (others.length === 0) return false;
				others = others.slice(0, -1);
			}
		},
		/** This tab has something open that is no draft. The drafts stay. */
		close(): void {
			attempt(() => tab().removeItem(openKey), undefined);
		},
		remove(id: string): void {
			attempt(() => {
				lasting().setItem(draftsKey, JSON.stringify(all().filter((d) => d.id !== id)));
			}, undefined);
		}
	};
}

const isLetter = (c: string) => /[\p{L}\p{N}]/u.test(c);

/** What to call a document: the first theorem, or else its first words. */
export function titleOf(source: string): string {
	const lines = source.split('\n').map((l) => l.trim());
	for (const line of lines) {
		const named = /^(?:distill\s+)?(?:theorem|lemma|def|structure|inductive)\s+(.+)$/.exec(
			line
		)?.[1];
		if (named)
			return named
				.split(/\s*(?:[({:[]|:=)/)[0]
				.trim()
				.slice(0, 60);
	}
	const words = lines.find((l) => l && isLetter(l[0]) && !/^(?:import|open)\b/.test(l));
	return words?.slice(0, 60) ?? 'Untitled';
}

/** A name for a file, which every system accepts. */
export function fileNameOf(title: string): string {
	const name = [...title.normalize('NFC')].map((c) => (isLetter(c) ? c : ' ')).join('');
	return `${name.trim().split(/\s+/).join('-').toLowerCase() || 'document'}.lean`;
}

/** The text of a file, with the line ends of the editor. `crlf` says how to write it back. */
export function readText(text: string): { source: string; crlf: boolean } {
	const crlf = text.includes('\r\n');
	const withoutMark = text.startsWith('\ufeff') ? text.slice(1) : text;
	return { source: crlf ? withoutMark.replaceAll('\r\n', '\n') : withoutMark, crlf };
}

export const writeText = (source: string, crlf = false): string =>
	crlf ? source.replaceAll('\n', '\r\n') : source;
