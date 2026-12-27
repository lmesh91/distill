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

const MODIFIERS = String.raw`(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec|public|meta)\s+)*`;
const DECLARES =
	'theorem|lemma|def|abbrev|axiom|structure|inductive|coinductive|class|opaque|notation|infix[lr]?|prefix|postfix|macro(?:_rules)?|syntax|elab(?:_rules)?|alias|initialize|simproc|irreducible_def';
/**
 * A line that begins a command of its own. A sentence can begin with "open sets" or "example", and a field of a structure can be private, so the word
 * alone does not say it.
 */
const COMMAND = new RegExp(
	String.raw`^\s*(?:` +
		[
			String.raw`distill \w|@\[|#\w`,
			String.raw`${MODIFIERS}(?:${DECLARES})\s+(?:\S+\s*$|.*(?::|=>|\bwhere\b|\bby\b|[({[]))`,
			String.raw`${MODIFIERS}(?:instance|example)\s*(?:$|[:({[]|\S+\s*[:({[])`,
			String.raw`(?:open|export|import|namespace)\s+(?:scoped\s+)?[A-Z(]`,
			String.raw`(?:public\s+)?(?:section|end|mutual)(?:\s+[\w'.]*\w)?\s*$`,
			String.raw`variable\s*[({[]|attribute\s*\[|set_option\s+\S+\.\S|deriving\s+instance\b|run_cmd\b`,
			String.raw`(?:universe|include|omit)\s+[\w ]+$`
		].join('|') +
		')'
);
/** At the margin, a word that declares something is enough, since the rest of the line can be wrong. */
const AT_MARGIN = new RegExp(`^${MODIFIERS}(?:${DECLARES}|instance|example)\\b`);
/** What belongs to the lines above it although it stands at the margin */
const GOES_ON =
	/^(?:proof\b|where\b|\||termination_by\b|decreasing_by\b|deriving\b|by\b|:=|[)\]}⟩]|[-·•*]\s|\d+\.\s)/;
/** What is around theorems, and nothing that a report could be about */
const SETS_UP =
	/^\s*(?:import|open|export|section|namespace|end|variable|universe|set_option|module|public section)\b/;
const isRemark = (line: string) => /^\s*--/.test(line);
const isAttribute = (line: string) => /^\s*@\[[^\]]*\]\s*$/.test(line);

/** The lines of a document, with what kind each of them is */
interface Read {
	lines: string[];
	/** Not empty, and no comment */
	isCode: boolean[];
	isEmpty: boolean[];
	/** A line of `/-- … -/`, which says something about what comes below it */
	isAbove: boolean[];
	begins: (i: number) => boolean;
}

function read(source: string): Read {
	const lines = source.split('\n');
	const code = withoutComments(lines);
	const isCode = lines.map(
		(line, i) => code[i].trim() !== '' && code[i] === line && !isRemark(line)
	);
	const isEmpty = lines.map((line) => line.trim() === '');
	const isAbove = lines.map(() => false);
	for (let i = 0; i < lines.length; i++) {
		if (!isCode[i] || !/^\s*\/--/.test(lines[i])) continue;
		let end = i;
		while (end < lines.length - 1 && !lines[end].includes('-/')) end++;
		const isAlone = !/-\/\s*\S/.test(lines[end]);
		isAbove.fill(true, i, isAlone ? end + 1 : end);
		i = end;
	}
	const begins = (i: number): boolean => {
		const line = lines[i];
		if (isAbove[i]) {
			if (isAbove[i - 1] && !/^\s*\/--/.test(line)) return false;
			let below = i;
			while (below < lines.length && (isAbove[below] || isEmpty[below])) below++;
			// Above a field, it is a part of the structure.
			return below === lines.length || begins(below);
		}
		if (!isCode[i]) return false;
		if (!/^\s/.test(line)) return COMMAND.test(line) || AT_MARGIN.test(line);
		// `open Nat in`, in a proof
		return COMMAND.test(line) && !/\bin\s*$/.test(line);
	};
	return { lines, isCode, isEmpty, isAbove, begins };
}

/**
 * The theorem that line `at` is in. It begins where Lean says, or else at the word that begins it. It ends at the first thing that is not a part of
 * it. What Lean has read as one is only the most that this can be: with an indented command below a theorem, that has both of them.
 */
function pieceAt(document: Read, at: number, declarations: Lines[]): Lines {
	const { lines, isCode, isEmpty, isAbove, begins } = document;
	/** A comment in a proof is indented as the proof is. */
	const isInside = (i: number) => isEmpty[i] || isCode[i] || /^\s+--/.test(lines[i]);
	const known = declarations.find(({ start, end }) => start <= at && at < end);
	let start = known?.start ?? at;
	// What an author writes above a theorem can be about anything, so it stays out.
	const below = (i: number, end: number) => {
		while (i < end - 1 && (isAbove[i] || !isCode[i])) i++;
		return i;
	};
	if (known) {
		start = below(start, known.end);
		at = Math.max(at, start);
	} else {
		if (!isCode[at]) return { start: at, end: at };
		while (!begins(start) && start > 0 && isInside(start - 1)) start--;
		// There is nothing that it could be a part of.
		if (!begins(start)) start = at;
		start = below(start, lines.length);
		at = Math.max(at, start);
		while (start > 0 && isCode[start - 1] && isAttribute(lines[start - 1])) start--;
	}
	const endOf = (start: number): number => {
		let head = start;
		while (isAttribute(lines[head]) && head < lines.length - 1) head++;
		const isInWords = /^\s*distill /.test(lines[head]);
		let isIndented = false;
		for (let i = head + 1; i < (known?.end ?? lines.length); i++) {
			if (begins(i)) return i;
			if (known) continue;
			if ((isEmpty[i] && i > at) || !isInside(i)) return i;
			if (isEmpty[i]) continue;
			if (/^\s/.test(lines[i])) isIndented = true;
			else if ((isIndented || !isInWords) && !GOES_ON.test(lines[i])) return i;
		}
		return known?.end ?? lines.length;
	};
	for (;;) {
		const end = endOf(start);
		if (at < end || end <= start) return { start, end };
		start = below(end, lines.length);
		at = Math.max(at, start);
	}
}

/** The text of what line `at` is in, without the empty lines and the comments at its end, which can be about something else */
function textAt(document: Read, at: number, declarations: Lines[]): string {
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
	const { lines, isCode, begins } = document;
	const isIn = declarations.some(({ start, end }) => start <= line && line < end);
	const isAbout = (i: number) => isCode[i] && !(begins(i) && SETS_UP.test(lines[i]));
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
