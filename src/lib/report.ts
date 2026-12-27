import { withoutComments } from './document/comments.ts';
import { computeBlockLineSpans } from './document/serialize.ts';
import type { BlockDocument } from './document/types.ts';

// A report about a sentence or a proof, for the form at `.github/ISSUE_TEMPLATE/sentence.yml`. Nothing is sent from here: the person sees the text,
// can change it, and opens the form with it.

/** Where a report goes. The desktop app opens addresses that begin with this without a question. */
export const NEW_ISSUE = 'https://github.com/lmesh91/distill/issues/new';
/** GitHub does not open much longer addresses. */
const LONGEST = 7000;

/** What a report can be about, as in the form */
export const KINDS = [
	'A sentence is not read',
	'A step that is fine is not accepted',
	'Something wrong is accepted',
	'A message does not help, or something looks wrong'
] as const;
export type Kind = (typeof KINDS)[number];

export interface Report {
	/** What the person wrote: the theorem that it is about, and nothing else of the document */
	text: string;
	/** What Distill said */
	said: string;
	kind: Kind;
}

/** The lines `[start, end)` of something in the document, counted from 0 */
export interface Lines {
	start: number;
	end: number;
}

/**
 * The theorems and definitions of a document that Lean has read. Only Lean knows where they end: a line that is moved in can be a command of its own,
 * and a comment can have others in it.
 */
export const declarationsOf = (doc: BlockDocument): Lines[] =>
	doc.structuredFromLean
		? computeBlockLineSpans(doc).filter((_, i) => doc.blocks[i].kind === 'declaration')
		: [];

/** Words that begin a command of its own, wherever they stand in the line */
const BEGINS =
	/^\s*(?:distill \w|@\[|#\w|\/--|(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec|public|meta|open|end|namespace|section|variable|universe|set_option|import|export|include|omit|theorem|lemma|def|abbrev|axiom|example|structure|inductive|class|instance|opaque|notation|infix\w*|prefix|postfix|macro\w*|syntax|elab\w*|attribute|initialize|run_cmd|mutual|alias|deriving)\b)/;
/** Of these, what a declaration can have in it: `open Nat in` in a proof, a private field of a structure, and the end of `mutual` */
const CAN_BE_INSIDE =
	/^\s*(?:(?:private|protected|end)\b(?!.*\b(?:theorem|lemma|def|instance)\b)|.*\bin\s*$)/;
/** What belongs to the lines above it although it stands at the margin */
const GOES_ON = /^(?:proof\b|where\b|\||termination_by\b|decreasing_by\b|by\b|:=|[)\]}⟩])/;
/** What is around theorems, and nothing that a report could be about */
const SETS_UP =
	/^\s*(?:import|open|section|namespace|end|variable|universe|set_option|module|public)\b/;
const isRemark = (line: string) => /^\s*--/.test(line);
const isAttribute = (line: string) => /^\s*@\[[^\]]*\]\s*$/.test(line);

/** The lines of a document, with what kind each of them is */
function read(source: string) {
	const lines = source.split('\n');
	const code = withoutComments(lines);
	const isCode = lines.map(
		(line, i) => code[i].trim() !== '' && code[i] === line && !isRemark(line)
	);
	const isEmpty = lines.map((line) => line.trim() === '');
	return { lines, isCode, isEmpty };
}

/**
 * The theorem that line `at` is in. It begins where Lean says, or else at the word that begins it. It ends at the first thing that is not a part of
 * it. What Lean has read as one is only the most that this can be: with an indented command below a theorem, that has both of them.
 */
function pieceAt(
	{ lines, isCode, isEmpty }: ReturnType<typeof read>,
	at: number,
	declarations: Lines[]
): Lines {
	const known = declarations.find(({ start, end }) => start <= at && at < end);
	let start = known?.start ?? at;
	// What an author writes above a theorem can be about anything, so it stays out.
	while (known && start < known.end - 1) {
		if (/^\s*\/--/.test(lines[start])) {
			while (!lines[start].includes('-/') && start < known.end - 1) start++;
			if (/-\/\s*\S/.test(lines[start])) break;
		} else if (isCode[start]) break;
		start++;
	}
	if (known && at < start) at = start;
	if (!known) {
		if (!isCode[at]) return { start: at, end: at };
		while (!BEGINS.test(lines[start]) && start > 0 && (isCode[start - 1] || isEmpty[start - 1]))
			start--;
		// There is nothing that it could be a part of.
		if (!BEGINS.test(lines[start])) start = at;
		while (start > 0 && isCode[start - 1] && isAttribute(lines[start - 1])) start--;
	}
	const endOf = (start: number): number => {
		let head = start;
		while (isAttribute(lines[head]) && head < lines.length - 1) head++;
		const isInWords = /^\s*distill /.test(lines[head]);
		let isIndented = false;
		for (let i = head + 1; i < (known?.end ?? lines.length); i++) {
			const line = lines[i];
			if (isEmpty[i]) {
				if (!known && i > at) return i;
				continue;
			}
			if (BEGINS.test(line) && !(known && CAN_BE_INSIDE.test(line))) return i;
			if (known) continue;
			if (!isCode[i]) return i;
			if (/^\s/.test(line)) isIndented = true;
			else if ((isIndented || !isInWords) && !GOES_ON.test(line)) return i;
		}
		return known?.end ?? lines.length;
	};
	for (;;) {
		const end = endOf(start);
		if (at < end || end <= start) return { start, end };
		start = end;
	}
}

/** The text of what line `at` is in, without the empty lines and the comments at its end, which can be about something else */
function textAt(document: ReturnType<typeof read>, at: number, declarations: Lines[]): string {
	const { start, end: below } = pieceAt(document, at, declarations);
	let end = below;
	while (end > start && !document.isCode[end - 1]) end--;
	return document.lines.slice(start, end).join('\n').trimEnd();
}

/** The theorem or definition that `line` is in, or the one above it, without the rest of the document */
export function declarationAt(source: string, line: number, declarations: Lines[]): string {
	const document = read(source);
	let at = Math.min(Math.max(line, 0), document.lines.length - 1);
	while (at > 0 && !document.isCode[at]) at--;
	return textAt(document, at, declarations);
}

/** The theorem at `line`. If there is none, it is the next one, or else the last one. */
function theoremNear(source: string, line: number, declarations: Lines[]): string {
	const document = read(source);
	const { lines, isCode } = document;
	const isIn = declarations.some(({ start, end }) => start <= line && line < end);
	const isAbout = (i: number) => isCode[i] && !SETS_UP.test(lines[i]);
	// Something that Lean has not read yet is still what the person looks at.
	if (isIn || isAbout(line)) return textAt(document, line, declarations);
	const all = lines.map((_, i) => i).filter(isAbout);
	const near = all.find((i) => i > line) ?? all.at(-1);
	return near === undefined ? '' : textAt(document, near, declarations);
}

/**
 * What a report begins with: the theorem with the first problem, or the one at `cursor` if there is none. `status` is what the bar says, since
 * nothing is wrong with a document that Lean has not checked either.
 */
export function reportAbout(
	source: string,
	problems: { severity: number; message: string; range: { start: { line: number } } }[],
	cursor: number,
	status: string,
	declarations: Lines[]
): Report {
	const [first] = problems
		// What an `#eval` prints is no problem.
		.filter(({ severity }) => severity <= 2)
		.toSorted((a, b) => a.severity - b.severity || a.range.start.line - b.range.start.line);
	if (!first)
		return {
			text: theoremNear(source, cursor, declarations),
			said: status,
			kind: status === 'Verified' ? 'Something wrong is accepted' : KINDS[3]
		};
	const { line } = first.range.start;
	const text = declarationAt(source, line, declarations);
	// Of a theorem in words, everything above "proof" only has to be read.
	const above = source.split('\n').slice(0, line + 1);
	const isStatement =
		text.startsWith('distill ') &&
		above.findLastIndex((l) => /^\s*distill /.test(l)) >
			above.findLastIndex((l) => /^\s*proof\b/.test(l));
	const isUnread =
		isStatement || /cannot be read|is not known here|is not a kind of object/.test(first.message);
	return {
		text,
		said: first.message.trim(),
		kind: isUnread ? 'A sentence is not read' : 'A step that is fine is not accepted'
	};
}

/** The form with this report in it, or `null` if it is too long for an address. */
export function formFor(report: Report, version: string): string | null {
	const url = new URL(NEW_ISSUE);
	const lines = report.text.split('\n');
	const title = (lines.find((line) => !isAttribute(line)) ?? '').replace(
		/^distill (theorem|lemma) /,
		''
	);
	url.search = new URLSearchParams({
		template: 'sentence.yml',
		title: `Sentence: ${[...title].slice(0, 80).join('')}`,
		text: report.text,
		kind: report.kind,
		said: report.said,
		version
	}).toString();
	return url.href.length > LONGEST ? null : url.href;
}

/** The form with nothing in it, for a report that is copied */
export const EMPTY_FORM = `${NEW_ISSUE}?template=sentence.yml`;

/** The same as text */
export const asText = (report: Report, version: string) =>
	`${report.kind}\n\n${report.text}\n\nDistill said: ${report.said}\n\n${version}`;
