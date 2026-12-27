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

/** Words that can begin something else, wherever they stand in the line */
const BEGINS =
	/^\s*(?:distill \w|@\[|#\w|(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec|public|meta|open|end|namespace|section|variable|universe|set_option|import|theorem|lemma|def|abbrev|axiom|example|structure|inductive|class|instance|opaque|notation|infix\w*|prefix|postfix|macro\w*|syntax|elab\w*|attribute|initialize|run_cmd|mutual|alias)\b)/;
const isRemark = (line: string) => /^\s*--/.test(line);
const isAttribute = (line: string) => /^\s*@\[[^\]]*\]\s*$/.test(line);

/**
 * What stands around a line that Lean has not read as a part of anything. This takes too little rather than too much: it ends at an empty line, a
 * comment, and everything that could begin something else.
 */
function piecesAround(lines: string[], line: number): Lines {
	const code = withoutComments(lines);
	const isCode = (i: number) =>
		(code[i] ?? '').trim() !== '' && code[i] === lines[i] && !isRemark(lines[i]);
	if (!isCode(line)) return { start: line, end: line };
	let start = line;
	while (!BEGINS.test(lines[start]) && isCode(start - 1)) start--;
	while (isCode(start - 1) && isAttribute(lines[start - 1])) start--;
	let end = line + 1;
	while (
		isCode(end) &&
		(!BEGINS.test(lines[end]) || (end <= line + 1 && isAttribute(lines[end - 1])))
	)
		end++;
	return { start, end };
}

/** The text of some lines, without the empty lines and the comments below it, which can be about something else */
function textOf(lines: string[], { start, end }: Lines): string {
	const own = lines.slice(start, end);
	const code = withoutComments(own);
	return own
		.slice(0, code.findLastIndex((line) => line.trim() !== '' && !isRemark(line)) + 1)
		.join('\n')
		.trimEnd();
}

/** The theorem or definition that `line` is in, or what stands around it if Lean has not read it, without the rest of the document. */
export function declarationAt(source: string, line: number, declarations: Lines[]): string {
	const lines = source.split('\n');
	const at = Math.min(Math.max(line, 0), lines.length - 1);
	return textOf(
		lines,
		declarations.find(({ start, end }) => start <= at && at < end) ?? piecesAround(lines, at)
	);
}

/** The theorem at `line`, or the next one, or else the last one */
function theoremNear(source: string, line: number, declarations: Lines[]): string {
	const near = declarations.find(({ end }) => line < end) ?? declarations.at(-1);
	return near ? textOf(source.split('\n'), near) : '';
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
	const isUnread = /cannot be read|is not known here|is not a kind of object/.test(first.message);
	return {
		text: declarationAt(source, first.range.start.line, declarations),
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
