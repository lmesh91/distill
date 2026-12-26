/** What the desk knows about the file and the drafts of a document, in words for its author */
import type { DeskNotice, DraftEntry } from './platform.ts';

export interface Notice {
	text: string;
	isProblem?: boolean;
	action?: { label: string; run: () => void };
	/** Something else that the author can do, after that. */
	other?: { label: string; run: () => void };
	close?: () => void;
}

/** The document that a notice is about */
export interface NoticedDocument {
	/** Who keeps the drafts: "This browser" */
	keeperName: string;
	fileName?: string;
	/** Whether documents are in files here. */
	isKept: boolean;
}

export interface NoticeActions {
	dismiss: (notice: DeskNotice) => void;
	saveElsewhere: () => void;
	openFileAsItIs: () => void;
	openDraft: (draft: DraftEntry) => void;
	showDamaged?: () => void;
}

/** What can wait until there is nothing about Lean. */
export const isCalm = ({ kind }: DeskNotice) => ['version', 'tab', 'draft'].includes(kind);

/** What the desk knows, in words. */
export function wordsOf(notice: DeskNotice, document: NoticedDocument, can: NoticeActions): Notice {
	const { keeperName: name, fileName, isKept } = document;
	const close = () => can.dismiss(notice);
	switch (notice.kind) {
		case 'problem': {
			const isFull = notice.problem === 'full';
			const saveIt = isKept && !notice.isOther;
			return {
				text: `${name} ${isFull ? 'has no more room for drafts' : 'cannot keep a draft'}, so ${
					notice.isOther
						? 'the last changes to another document are not kept. You find it in the File menu.'
						: 'your last changes are not kept.'
				} ${isFull ? 'Delete drafts that you do not need in the File menu, or save' : 'Save'} the document to a file.`,
				isProblem: true,
				action: saveIt ? { label: 'Save as…', run: can.saveElsewhere } : undefined
			};
		}
		case 'changed':
			return {
				text: `${fileName} ${
					notice.isKnown
						? 'was changed by another program.'
						: 'has changed since you had it open here.'
				}${notice.isEdited ? ' Your own version stays a draft.' : ''}`,
				action: { label: 'Open the new version', run: can.openFileAsItIs },
				close
			};
		case 'missing':
			return {
				text: `${fileName} is not where it was. It was moved or deleted. “Save” puts it back there.`,
				action: { label: 'Save as…', run: can.saveElsewhere },
				close
			};
		case 'saving':
			return {
				text: `${notice.name} is still being saved. Its drive is slow, or does not answer.${notice.isKept ? ' Your text is kept as a draft.' : ''}`,
				action: { label: 'Save as…', run: can.saveElsewhere },
				close
			};
		case 'failed':
			return { text: notice.problem, isProblem: true, close };
		case 'unreachable':
			return {
				text: notice.isKept
					? `${fileName} cannot be read now. Your text is kept as a draft.`
					: `${fileName} cannot be read now, and your last changes are in no draft yet.`,
				action: { label: 'Save as…', run: can.saveElsewhere },
				close
			};
		case 'record':
			return {
				text: `Distill cannot write down that this document is in ${fileName}. When it is opened the next time, it may not know that any more.`,
				isProblem: true
			};
		case 'version':
			return {
				text: `You also have a draft of ${fileName} that is not the same as the file.`,
				action: { label: 'Show the draft', run: () => can.openDraft(notice.entry) },
				close
			};
		case 'tab':
			return {
				text: notice.isSeparate
					? 'This document was changed in another tab, too. Both versions are kept, and this one is a draft of its own.'
					: 'There is a newer version of this document from another tab.',
				action: { label: 'Show the other version', run: () => can.openDraft(notice.entry) },
				close
			};
		case 'draft':
			return {
				text: `This is your draft from ${new Date(notice.savedAt).toLocaleString()}${
					fileName && isKept ? `, with changes that are not in ${fileName}` : ''
				}.`,
				action:
					fileName && isKept
						? { label: 'Open the file as it is', run: can.openFileAsItIs }
						: undefined,
				close
			};
		case 'damaged':
			return {
				text:
					notice.count === 1
						? 'Distill cannot read one of your drafts. It is damaged, or from a newer Distill. Its file is still there, and nothing is written over it.'
						: `Distill cannot read ${notice.count} of your drafts. They are damaged, or from a newer Distill. Their files are still there, and nothing is written over them.`,
				isProblem: true,
				action: can.showDamaged && { label: 'Show where', run: can.showDamaged },
				close
			};
		case 'forgotten':
			return {
				text: 'Distill could not read which file each of your documents is in. The texts are all in the File menu, as drafts. Open a file again to go on with it.',
				isProblem: true,
				close
			};
	}
}
