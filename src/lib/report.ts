import { withoutComments } from './document/comments.ts';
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

/** What is stated or defined, and can be reported as a whole */
const DECLARES =
	/^(distill (theorem|lemma|def|example|structure|inductive|definition|instance)|(\w+ )*(theorem|lemma|def|axiom|example|structure|inductive|class|instance|abbrev))\b/;
/** Any command of Lean. The sentences of a proof can stand at the margin as well, and begin with a capital letter. */
const COMMAND =
	/^(distill \w|@\[|#\w|(private|protected|noncomputable|partial|unsafe|scoped|local|nonrec|open|end|namespace|section|variable|universe|set_option|import|theorem|lemma|def|abbrev|axiom|example|structure|inductive|class|instance|notation|infix\w*|prefix|postfix|macro\w*|syntax|elab\w*|attribute|deriving instance|initialize|run_cmd|mutual|alias)\b)/;
const isAttribute = (line: string) => /^@\[[^\]]*\]\s*$/.test(line);

/** The commands of a document, as the lines from `start` to before `end`, without the comments between them. */
function commandsOf(lines: string[]): { start: number; end: number }[] {
	const found: { start: number; end: number }[] = [];
	withoutComments(lines).forEach((line, i) => {
		if (!COMMAND.test(line)) return;
		const last = found.at(-1);
		// An attribute belongs to what comes after it.
		if (last && isAttribute(lines[i - 1] ?? '') && last.start <= i - 1) return;
		found.push({ start: i, end: lines.length });
		if (last) last.end = i;
	});
	for (const each of found)
		// Comments at the end can be about something else, or have a name in them.
		while (each.end > each.start + 1) {
			const last = lines[each.end - 1];
			if (last.trim() === '' || /^\s*--/.test(last)) each.end--;
			else if (/-\/\s*$/.test(last)) {
				let start = each.end - 1;
				while (start > each.start && !lines[start].includes('/-')) start--;
				if (!/^\s*\/-/.test(lines[start])) break;
				each.end = start;
			} else break;
		}
	return found;
}

/** The theorem, definition or other command that `line` is in, without the rest of the document. Lines count from 0. */
export function declarationAt(source: string, line: number): string {
	const lines = source.split('\n');
	const at = Math.min(Math.max(line, 0), lines.length - 1);
	const command = commandsOf(lines).find(({ start, end }) => start <= at && at < end);
	return command ? lines.slice(command.start, command.end).join('\n').trimEnd() : lines[at].trim();
}

/** The theorem at `line`, or the next one, or else the last one */
function theoremNear(source: string, line: number): string {
	const lines = source.split('\n');
	const declarations = commandsOf(lines).filter(({ start, end }) =>
		lines.slice(start, end).some((each) => DECLARES.test(each))
	);
	const near = declarations.find(({ end }) => line < end) ?? declarations.at(-1);
	return near ? declarationAt(source, near.start) : '';
}

/**
 * What a report begins with: the theorem with the first problem, or the one at `cursor` if there is none. `status` is what the bar says, since
 * nothing is wrong with a document that Lean has not checked either.
 */
export function reportAbout(
	source: string,
	problems: { severity: number; message: string; range: { start: { line: number } } }[],
	cursor: number,
	status: string
): Report {
	const [first] = problems
		// What an `#eval` prints is no problem.
		.filter(({ severity }) => severity <= 2)
		.toSorted((a, b) => a.severity - b.severity || a.range.start.line - b.range.start.line);
	if (!first)
		return {
			text: theoremNear(source, cursor),
			said: status,
			kind: status === 'Verified' ? 'Something wrong is accepted' : KINDS[3]
		};
	const isUnread = /cannot be read|is not known here|is not a kind of object/.test(first.message);
	return {
		text: declarationAt(source, first.range.start.line),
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
