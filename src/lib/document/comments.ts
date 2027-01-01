/**
 * Comments between the declarations. In Document view they are text in Markdown, without the signs around them, and in the source they are
 * comments of Lean: `-- …` line by line, or `/- … -/`. What an author wrote keeps its form, and new text gets the one that fits it.
 * Nothing else knows how a comment is written.
 */

/** The lines from `start` to `end` are one comment. */
interface CommentRange {
	form: 'line' | 'block';
	end: number;
}

/**
 * The comment that starts on line `start`, if there is nothing else on its lines. `/-- … -/` belongs to the declaration below it, so it is none.
 * Comments of Lean can be inside each other.
 */
export function commentAt(lines: string[], start: number): CommentRange | null {
	if (lines[start].startsWith('--')) {
		let end = start + 1;
		while (end < lines.length && lines[end].startsWith('--')) end++;
		return { form: 'line', end };
	}
	if (!/^\s*\/-(?!-)/.test(lines[start])) return null;
	let depth = 0;
	for (let i = start; i < lines.length; i++) {
		for (const { 0: sign, index } of lines[i].matchAll(/\/-|-\//g)) {
			depth += sign === '/-' ? 1 : -1;
			if (depth === 0)
				return lines[i].slice(index + 2).trim() ? null : { form: 'block', end: i + 1 };
		}
	}
	return null;
}

/** A sign of a comment in its own text gets one more backslash, which Markdown does not show: `-\/`. */
export const escapeComment = (s: string): string =>
	s.replace(/-(\\*)\//g, '-\\$1/').replace(/\/(\\*)-/g, '/\\$1-');

export const unescapeComment = (s: string): string =>
	s.replace(/-\\(\\*)\//g, '-$1/').replace(/\/\\(\\*)-/g, '/$1-');

/** A line of a comment, with what stands around its text in the source */
export interface CommentLine {
	before: string;
	text: string;
	after: string;
}

/** Each line of a comment that is written as `raw` */
export function linesOfComment(raw: string[]): CommentLine[] {
	if (raw[0].startsWith('--'))
		return raw.map((line) => {
			const before = /^-- ?/.exec(line)?.[0] ?? '';
			return { before, text: line.slice(before.length), after: '' };
		});
	return raw.map((line, i) => {
		let [before, text, after] = ['', line, ''];
		if (i === 0) {
			before = /^\s*\/-!? ?/.exec(text)?.[0] ?? '';
			text = text.slice(before.length);
		}
		if (i === raw.length - 1) {
			after = / ?-\/\s*$/.exec(text)?.[0] ?? '';
			text = text.slice(0, text.length - after.length);
		}
		return { before, text, after };
	});
}

/** A line with nothing but the start or the end of a comment is no line of its text. In `-- …`, every line is one. */
const isShown = ({ before, text, after }: CommentLine): boolean =>
	text !== '' || before.startsWith('--') || (before === '' && after === '');

/** The text of a comment. `null` if this is none, or has no words. */
export function textOfComment(raw: string[]): string[] | null {
	if (raw.length === 0 || commentAt(raw, 0)?.end !== raw.length) return null;
	const isLineByLine = raw[0].startsWith('--');
	const text = linesOfComment(raw)
		.filter(isShown)
		.map((l) => (isLineByLine ? l.text : unescapeComment(l.text)));
	return text.some((l) => l.trim()) ? text : null;
}

/** The row of the comment that each line of its text is on */
export const rowsOfText = (raw: string[]): number[] =>
	linesOfComment(raw).flatMap((line, row) => (isShown(line) ? [row] : []));

/** What makes a line more than a line of plain text: a heading, a list, a quotation, code, a formula of its own, or a table */
const STARTS_BLOCK =
	/^\s*(?:#{1,6}(?:\s|$)|[-*+](?:\s|$)|\d+[.)](?:\s|$)|>|```|~~~|\$\$|-{3,}\s*$|\|.*\|\s*$)/;

/**
 * New text as a comment: plain text is `-- …`, line by line, and everything else `/- … -/`. Both are only space for Lean, so they can stand anywhere,
 * above the imports or below an attribute. `/-! … -/` is a command, and cannot.
 */
export function writeComment(lines: string[]): string[] {
	if (lines.every((line) => line.trim() !== '' && !STARTS_BLOCK.test(line)))
		return lines.map((line) => `-- ${line}`);
	if (lines.length === 1) return [lines[0] ? `/- ${escapeComment(lines[0])} -/` : '--'];
	return ['/-', ...lines.map(escapeComment), '-/'];
}

const areEqual = (a: string[], b: string[]) =>
	a.length === b.length && a.every((l, i) => l === b[i]);

/**
 * The comment that is written as `raw`, with `lines` for its text. Lines that stay the same, and the way that the comment opens and closes,
 * stay as they are written.
 */
export function editComment(raw: string[], lines: string[]): string[] {
	const edited = editInPlace(raw, lines);
	return edited &&
		commentAt(edited, 0)?.end === edited.length &&
		areEqual(textOfComment(edited) ?? [], lines)
		? edited
		: writeComment(lines);
}

function editInPlace(raw: string[], lines: string[]): string[] | null {
	const old = linesOfComment(raw);
	const slots = old.filter(isShown);
	const shown = textOfComment(raw);
	if (!shown || lines.length === 0) return null;
	let top = 0;
	while (top < lines.length && top < shown.length && lines[top] === shown[top]) top++;
	let bottom = 0;
	while (
		bottom < Math.min(lines.length, shown.length) - top &&
		lines[lines.length - 1 - bottom] === shown[shown.length - 1 - bottom]
	)
		bottom++;
	/** The line as it was written, if it has not changed */
	const keptAt = (i: number): CommentLine | undefined =>
		i < top
			? slots[i]
			: i >= lines.length - bottom
				? slots[slots.length - (lines.length - i)]
				: undefined;
	if (raw[0].startsWith('--')) {
		return lines.map((line, i) => {
			const kept = keptAt(i);
			return kept ? kept.before + kept.text : line ? `-- ${line}` : '--';
		});
	}
	const edited = lines.map((line, i) => keptAt(i)?.text ?? escapeComment(line));
	const { before } = slots[0];
	const { after } = slots[slots.length - 1];
	// An empty line next to a sign of the comment would not be a line of its text.
	const isEmpty = (line: string) => line.trim() === '';
	if (after && isEmpty(edited[edited.length - 1])) edited.push(after.trim());
	else edited[edited.length - 1] += after;
	if (before && isEmpty(edited[0])) edited.unshift(before.trim());
	else edited[0] = before + edited[0];
	return [
		...raw.slice(0, old.indexOf(slots[0])),
		...edited,
		...raw.slice(old.indexOf(slots[slots.length - 1]) + 1)
	];
}

/** Whether each line is inside of a block of code or of a formula of its own, where every line is text. The lines that open one are not. */
export function linesInsideBlocks(lines: string[]): boolean[] {
	let isEnd: ((line: string) => boolean) | null = null;
	return lines.map((line) => {
		if (isEnd) {
			if (isEnd(line)) isEnd = null;
			return true;
		}
		const fence = /^ {0,3}(`{3,}|~{3,})([^`]*)$/.exec(line)?.[1];
		if (fence) {
			isEnd = (l) => {
				const closing = /^ {0,3}(`{3,}|~{3,})$/.exec(l.trimEnd())?.[1];
				return closing !== undefined && closing[0] === fence[0] && closing.length >= fence.length;
			};
		} else if (opensFormula(line)) isEnd = closesFormula;
		return false;
	});
}

/** The source with empty lines for its comments, for whoever looks for commands in it. What belongs to a declaration, `/-- … -/`, stays. */
export function withoutComments(lines: string[]): string[] {
	const out = [...lines];
	for (let i = 0; i < lines.length;) {
		const isComment = lines[i].startsWith('--') || /^\s*\/-(?!-)/.test(lines[i]);
		if (!isComment) {
			i++;
			continue;
		}
		const end = commentAt(lines, i)?.end ?? endOfOpenComment(lines, i);
		// A command can start on the line where a comment ends.
		const last = lines[end - 1];
		out.fill('', i, end);
		if (!commentAt(lines, i))
			out[end - 1] = last.includes('-/') ? last.slice(last.lastIndexOf('-/') + 2) : '';
		i = end;
	}
	return out;
}

/** Below the line where a comment ends that has something else on its last line, or the end of the text if nobody closes it */
export function endOfOpenComment(lines: string[], start: number): number {
	let depth = 0;
	for (let i = start; i < lines.length; i++)
		for (const [sign] of lines[i].matchAll(/\/-|-\//g)) {
			depth += sign === '/-' ? 1 : -1;
			if (depth === 0) return i + 1;
		}
	return lines.length;
}

/** `$$` at the start of a line, and not a second time on it */
export const opensFormula = (line: string): boolean => /^ {0,3}\$\$(?!.*\$\$)/.test(line);
export const closesFormula = (line: string): boolean => /\$\$\s*$/.test(line);
