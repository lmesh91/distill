import type { Label } from '../../src/lib/platform/platform.ts';

/**
 * What is known of one document: the text on the page, in its draft and in its file. Whatever the app says about a
 * document, and whatever it does when it closes and opens, is worked out from this and from nothing else.
 */
export interface Document {
	/** What is on the page, or was on it last. */
	text: string;
	/** The text is one of Distill's own examples. */
	isSample: boolean;
	/** What its draft on the disk has. */
	draft?: string;
	file?: {
		/** What was in there, by its digest, when Distill last read this document from it or saved it there. */
		content?: string;
		/** What is in there now. Nothing if nobody has been able to look. */
		now?: Now;
	};
}

/** `source` is the text as the editor has it, and `content` the digest of the file with its line ends and marks. */
export type Now = 'missing' | 'unreachable' | { content: string; source: string };

const has = (now: Now | undefined): Exclude<Now, string> | undefined =>
	typeof now === 'object' ? now : undefined;

/** The text on the page is what is in the file at this moment. */
export const isInFile = ({ text, file }: Document) => has(file?.now)?.source === text;

/** Something else was written to the file since Distill last knew it, and this text is not that. */
export function isFileChanged(document: Document): boolean {
	const now = has(document.file?.now);
	return !!now && now.content !== document.file?.content && !isInFile(document);
}

export const isFileMissing = ({ file }: Document) => file?.now === 'missing';
/** It is there, or was, and cannot be read: a drive that does not answer, or no permission. */
export const isFileUnreachable = ({ file }: Document) => file?.now === 'unreachable';

/** Whether there is something in it that would be missed. */
const isWorthADraft = ({ text, isSample, file, draft }: Document) =>
	file !== undefined || (!isSample && (text.trim() !== '' || draft !== undefined));

/** Whether its text has to be written down as a draft. One that is in its file is too, since the file can be lost. */
export const needsDraft = isWorthADraft;

/** Whether nothing is lost if the app ends now. */
export const isSafe = (document: Document) =>
	!isWorthADraft(document) || document.draft === document.text || isInFile(document);

/** What the bar says about the document. Nothing if it is an example, or if nobody knows. */
export function labelOf(document: Document, cannotKeep: boolean): Label | undefined {
	const { file, isSample } = document;
	if (!file) {
		if (isSample) return undefined;
		return cannotKeep && !isSafe(document) ? 'Not saved' : 'Draft';
	}
	if (file.now === undefined) return undefined;
	if (isInFile(document)) return 'Saved';
	if (isFileMissing(document)) return 'Not saved';
	if (isFileUnreachable(document)) return 'File not reachable';
	return isFileChanged(document) ? 'File changed' : 'Edited';
}

/**
 * What to show when a document is opened again. `file`: the author has changed nothing in it since it was in its file,
 * and the file has something newer.
 */
export const toShow = (document: Document, isAsItWasInFile: boolean): 'text' | 'file' =>
	isFileChanged(document) && isAsItWasInFile ? 'file' : 'text';
