// A report about a sentence or a proof, for the form at `.github/ISSUE_TEMPLATE/sentence.yml`. Nothing is sent from here: the person sees the text,
// can change it, and opens the form with it.

/** Where a report goes. The desktop app opens addresses that begin with this, and no others. */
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

const BEGINS =
	/^(distill (theorem|lemma|def|example|structure|inductive|definition|instance)|theorem|lemma|def|example|structure|inductive|class|instance|abbrev|private|protected|noncomputable|@\[)/;

/** The theorem or definition that `line` is in, without the rest of the document. Lines count from 0. */
export function declarationAt(source: string, line: number): string {
	const lines = source.split('\n');
	let start = Math.min(Math.max(line, 0), lines.length - 1);
	while (start > 0 && !BEGINS.test(lines[start])) start--;
	if (!BEGINS.test(lines[start]))
		return lines[Math.min(Math.max(line, 0), lines.length - 1)].trim();
	let end = start + 1;
	// What stands at the margin after it is another declaration, a comment or a heading.
	while (end < lines.length && /^(\s|$|proof\b|where\b|by\b|deriving\b|\|)/.test(lines[end])) end++;
	return lines.slice(start, end).join('\n').trimEnd();
}

/** What a report begins with: the theorem with the first problem, or the one at `cursor` if there is none. */
export function reportAbout(
	source: string,
	problems: { severity: number; message: string; range: { start: { line: number } } }[],
	cursor: number
): Report {
	const errors = problems.filter((p) => p.severity === 1);
	const first = (errors.length > 0 ? errors : problems).toSorted(
		(a, b) => a.range.start.line - b.range.start.line
	)[0];
	const lines = source.split('\n');
	// Before the first theorem, there is nothing to report: the person means the one that comes next.
	const here = lines.slice(0, cursor + 1).some((line) => BEGINS.test(line))
		? cursor
		: lines.findIndex((line) => BEGINS.test(line));
	const text = first
		? declarationAt(source, first.range.start.line)
		: here < 0
			? ''
			: declarationAt(source, here);
	if (!first) return { text, said: 'Verified', kind: 'Something wrong is accepted' };
	const isUnread = /cannot be read|is not known here|is not a kind of object/.test(first.message);
	return {
		text,
		said: first.message.trim(),
		kind: isUnread ? 'A sentence is not read' : 'A step that is fine is not accepted'
	};
}

/** The form with this report in it, or `null` if it is too long for an address. */
export function formFor(report: Report, version: string): string | null {
	const url = new URL(NEW_ISSUE);
	const title = report.text.split('\n')[0].replace(/^distill (theorem|lemma) /, '');
	url.search = new URLSearchParams({
		template: 'sentence.yml',
		title: `Sentence: ${title.slice(0, 80)}`,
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
