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
	/** What the person wrote. It begins with what is certain to belong to the theorem that this is about. */
	text: string;
	/** What Distill said */
	said: string;
	kind: Kind;
	/** The lines of the document around it, which the person can add one by one */
	above?: string[];
	below?: string[];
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

/** Words that begin a command. In Lean they are reserved, and an English sentence only has one at the start of a line if the line above goes on in it. */
const COMMAND =
	/^\s*(?:distill \w|@\[|#\w|(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec|public|meta|open|end|namespace|section|variable|universe|set_option|import|export|include|omit|theorem|lemma|def|abbrev|axiom|example|structure|inductive|coinductive|class|instance|opaque|notation|infix\w*|prefix|postfix|macro\w*|syntax|elab\w*|attribute|initialize|simproc|run_\w+|mutual|alias|deriving instance)\b)/;
/** Of these, what can be a part of something else: `open Nat in …` in a proof, and a private field of a structure */
const PART =
	/^\s*(?:(?:open|set_option)\b.*\bin\b(?!\s+(?:theorem|lemma|def|example|instance|abbrev)\b)|(?:private|protected)\s+(?!.*\b(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\b))/;
/** What is around theorems, and nothing that a report could be about */
const SETS_UP =
	/^\s*(?:import|open|export|section|namespace|end|variable|universe|set_option|module|public section)\b/;
const isAttribute = (line: string) => /^\s*@\[[^\]]*\]\s*$/.test(line);
const indentOf = (line: string) => /^\s*/.exec(line)![0].length;

/** The lines of a document, with what kind each of them is */
interface Read {
	lines: string[];
	/** Not empty, and no comment */
	isCode: boolean[];
	isEmpty: boolean[];
	begins: (i: number) => boolean;
}

function read(source: string): Read {
	const lines = source.split('\n');
	const code = withoutComments(lines);
	const isEmpty = lines.map((line) => line.trim() === '');
	const isCode = lines.map(
		(line, i) => code[i].trim() !== '' && code[i] === line && !/^\s*--/.test(line)
	);
	// `/-- … -/` says something about what comes below it, and only a field or a constructor makes it a part of what is above.
	const isAbove = lines.map(() => false);
	for (let i = 0; i < lines.length; i++) {
		if (!isCode[i] || !/^\s*\/--/.test(lines[i])) continue;
		let end = i;
		while (end < lines.length - 1 && !lines[end].includes('-/')) end++;
		// A theorem can begin on the line where it ends.
		const isAlone = /-\/\s*$/.test(lines[end]);
		const isOfPart =
			isAlone && /^\s+(?:\||(?!(?:instance|example)\b)[\w']+\s*:)/.test(lines[end + 1] ?? '');
		const below = isAlone ? end + 1 : end;
		isAbove.fill(true, i, below);
		if (!isOfPart) isCode.fill(false, i, below);
		i = end;
	}
	const begins = (i: number) => {
		const line = lines[i].replace(/^.*-\/\s*/, '');
		return isCode[i] && !isAbove[i] && COMMAND.test(line) && !PART.test(line);
	};
	return { lines, isCode, isEmpty, begins };
}

/**
 * The lines that a report about line `at` begins with. What belongs to a theorem cannot always be told: anybody can add commands to Lean, Lean takes
 * an indented one below a theorem for a part of it, and what is not finished is not read at all. So these are only the lines that are certain, which
 * are the ones around `at` without an empty line, a comment at the margin or another command between them. The person adds others.
 */
function linesAbout(
	{ lines, isCode, isEmpty, begins }: Read,
	at: number,
	declarations: Lines[]
): Lines {
	const known = declarations.find(({ start, end }) => start <= at && at < end);
	const isInside = (i: number) =>
		!isEmpty[i] && (isCode[i] || (known !== undefined && /^\s/.test(lines[i])));
	/** In a sentence that Lean has read, a line can begin with "open sets". Below, one that looks like a command is one. */
	const isSentence = (i: number) =>
		known !== undefined &&
		/^\s*distill /.test(lines[known.start]) &&
		!/^\s*(?:distill|#|@\[)|\b\S+\s*:(?!\s*$)|:=/.test(lines[i]);
	const isOther = (i: number) => begins(i) && !isSentence(i);
	const isTop = (i: number) => i === 0 || !isInside(i - 1) || (known && i === known.start);
	// `@[simp]` is about the line below it.
	while (isAttribute(lines[at]) && at < lines.length - 1 && isInside(at + 1)) at++;
	let start = at;
	while (!isOther(start) && !isTop(start)) start--;
	// Without a word that begins something, it is what stands at the margin of these lines.
	if (!known && !begins(start)) {
		const top = start;
		for (start = at; start > top && indentOf(lines[start]) > indentOf(lines[top]);) start--;
	}
	while (start > 0 && !isTop(start) && isAttribute(lines[start - 1])) start--;
	let head = start;
	while (isAttribute(lines[head]) && head < at) head++;
	const isInWords = /^\s*distill /.test(lines[head]);
	let end = head + 1;
	while (end < (known?.end ?? lines.length) && isInside(end) && !isOther(end)) {
		if (!known && !isInWords && indentOf(lines[end]) <= indentOf(lines[head]) && end > at) break;
		end++;
	}
	return trimmed(isCode, { start, end });
}

/** Without the comments at both ends, which can be about something else */
function trimmed(isCode: boolean[], { start, end }: Lines): Lines {
	while (end > start && !isCode[end - 1]) end--;
	while (start < end && !isCode[start]) start++;
	return { start, end };
}

/** The line of code that a problem at `line` is about. What is above a theorem is about it, and what is at the end of a document is about its end. */
function codeFor({ lines, isCode, isEmpty }: Read, line: number): number {
	const at = Math.min(Math.max(line, 0), lines.length - 1);
	if (isCode[at]) return at;
	// A comment is about what is directly below it, and `/-- … -/` is so with an empty line between, too.
	let isDoc = false;
	for (let i = at; i >= 0 && !isCode[i] && !isEmpty[i]; i--) isDoc ||= /^\s*\/--/.test(lines[i]);
	let down = at;
	while (down < lines.length && !isCode[down] && (isDoc || !isEmpty[down])) down++;
	const up = isCode.lastIndexOf(true, at);
	return isCode[down] || up < 0 ? Math.min(down, lines.length - 1) : up;
}

/** The theorem at `line`. If there is none, it is the next one, or else the last one. */
function theoremNear(document: Read, line: number, declarations: Lines[]): Lines {
	const { lines, isCode, isEmpty, begins } = document;
	const isAbout = (i: number) => isCode[i] && !(begins(i) && SETS_UP.test(lines[i]));
	// Something that Lean has not read yet is still what the person looks at.
	const isIn = declarations.some(({ start, end }) => start <= line && line < end);
	const at = isIn || !isEmpty[line] || isCode[line - 1] ? codeFor(document, line) : line;
	if (isAbout(at)) return linesAbout(document, at, declarations);
	const all = lines.map((_, i) => i).filter(isAbout);
	const near = all.find((i) => i > line) ?? all.at(-1);
	return near === undefined ? { start: 0, end: 0 } : linesAbout(document, near, declarations);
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
	const document = read(source);
	const report = ({ start, end }: Lines, said: string, kind: Kind): Report => ({
		text: document.lines.slice(start, end).join('\n').trimEnd(),
		said,
		kind,
		above: document.lines.slice(0, start),
		below: document.lines.slice(end)
	});
	const [first] = problems
		// What an `#eval` prints is no problem.
		.filter(({ severity }) => severity <= 2)
		.toSorted((a, b) => a.severity - b.severity || a.range.start.line - b.range.start.line);
	if (!first)
		return report(
			theoremNear(document, cursor, declarations),
			status,
			status === 'Verified' ? 'Something wrong is accepted' : KINDS[3]
		);
	const { line } = first.range.start;
	const at = codeFor(document, line);
	const found = linesAbout(document, at, declarations);
	// Of a theorem in words, everything above "proof" only has to be read.
	const above = document.lines.slice(found.start, at + 1);
	const isStatement = /^\s*distill /.test(above[0]) && !above.some((l) => /^\s*proof\b/.test(l));
	const isUnread =
		isStatement || /cannot be read|is not known here|is not a kind of object/.test(first.message);
	return report(
		found,
		first.message.trim(),
		isUnread ? 'A sentence is not read' : 'A step that is fine is not accepted'
	);
}

/** The report with the next line that is not empty, from above or from below it */
export function withMore(report: Report, side: 'above' | 'below'): Report {
	const { text, above = [], below = [] } = report;
	if (side === 'above') {
		const at = above.findLastIndex((line) => line.trim() !== '');
		if (at < 0) return report;
		return { ...report, text: [...above.slice(at), text].join('\n'), above: above.slice(0, at) };
	}
	const at = below.findIndex((line) => line.trim() !== '');
	if (at < 0) return report;
	return {
		...report,
		text: [text, ...below.slice(0, at + 1)].join('\n'),
		below: below.slice(at + 1)
	};
}

/** The form with this report in it, or `null` if it is too long for an address. */
export function formFor(report: Report, version: string): string | null {
	const url = new URL(NEW_ISSUE);
	const lines = report.text.split('\n');
	const title = (
		lines.find((line) => line.trim() && !isAttribute(line) && !SETS_UP.test(line)) ?? ''
	).replace(/^distill (theorem|lemma) /, '');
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
