/**
 * Where a line of an English proof begins. `Case 2:` stands where `Case 1:` does, however deep the steps of the first case are, and `proof` stands
 * where its theorem does. Someone who types on does not have to take the line out by hand, and does not write the second case into the first one
 * without noticing.
 */

const indentOf = (line: string) => line.length - line.trimStart().length;

/** Steps under these belong to them. */
const OPENS_STEPS =
	/^\s*(?:proof|distill\s+(?:theorem|lemma|def|example)\b.*|(?:In\s+)?Case\b.*|We\s+show\s+both\s+inclusions\.|We\s+consider\s+two\s+cases\.|We\s+prove\s+both\b.*|(?:First|Next|Now|Finally),?\s+we\s+(?:show|prove|claim)\s+that\b.*|We\s+(?:first|next|now)\s+(?:show|prove|claim)\s+that\b.*|We\s+claim\s+that\b.*|(?:Claim|Subclaim)\b\s*:.*|To\s+prove\b.*)$/i;

/** The words that a step begins with. A comment can begin with them too, but not right under a step. */
const STEP_WORDS =
	/^(?:Then|Thus|Hence|So|Therefore|Since|Because|Suppose|Assume|Let|We|By|This|But|Now|Case|First|Next|Finally|It|If|For|There|Also|Otherwise|Choose|Consider) $/;

/** A paragraph right below a proof can begin with these, and a step that does is rare. */
const IS_TEXT = /^(?:This|We|It|There|For|Now) $/;

const DECLARES = /^\s*distill\s+(?:theorem|lemma|def|example)\b/;

/** The spaces that a new line starts with, after `before` on the line above. `after` is what goes into the new line. */
export function indentAfter(before: string, after = ''): number {
	const own = indentOf(before);
	const text = before.trim();
	// Enter on an empty line ends what it is in. In front of a step, it makes room above it.
	if (!text) return after.trim() ? own : Math.max(0, own - 2);
	return OPENS_STEPS.test(before) || text.endsWith(':') ? own + 2 : own;
}

/** Lines that no step of a proof goes over: another command, or a block of code in the text */
const ENDS_PROOF = /^(?:```|(?!proof\s*$)\S)/;

/** The line that `above` ends with and that `isIt` accepts, if `indent` is still inside of what it opens. */
function opener(
	above: string[],
	indent: number,
	isIt: (line: string) => boolean
): string | undefined {
	let inside = indent;
	for (let i = above.length - 1; i >= 0; i--) {
		const line = above[i];
		if (!line.trim()) continue;
		if (indentOf(line) <= inside && isIt(line)) return line;
		inside = Math.min(inside, indentOf(line));
	}
}

/** How far in the statement is that has no proof yet, if `above` ends in one. */
function statementAbove(above: string[], indent: number): number | undefined {
	const last = opener(above, indent, (l) => DECLARES.test(l) || /^\s*proof\s*$/.test(l));
	return last !== undefined && DECLARES.test(last) ? indentOf(last) : undefined;
}

/**
 * What Distill calls a whole line that somebody has written, as the page and other programs show it: `proof` for "Proof.", and `distill def` for
 * "distill definition". Otherwise `null`. It is asked at the end of the line: "Proof. Let n be …" is no such line.
 */
export function keywordFor(above: string[], line: string): string | null {
	const name = /^\s*distill definition(\s+\S.*[^.\s])\s*$/.exec(line)?.[1];
	if (
		name &&
		!/^\s+(?:is|are|was|has|can|does|means|and|or)\b/.test(name) &&
		name.trim().split(/\s+/).length <= 6
	)
		return `distill def${name}`;
	const isProof = /^\s*(?:Proof[.:]?|proof[.:])\s*$/.test(line);
	return isProof && statementAbove(above, Math.max(indentOf(line), 2)) !== undefined
		? 'proof'
		: null;
}

/**
 * How far in `line` belongs, which someone is typing under the lines `above`, or `null` if that is where it is, or if nobody knows. It is asked when
 * a word is complete, so that a line only moves once.
 */
export function settledIndent(above: string[], line: string): number | null {
	const own = indentOf(line);
	const text = line.trimStart();
	const to = (indent: number | undefined) =>
		indent === undefined || indent === own ? null : indent;

	const number = /^Case (\d+)(?::|\.| ?\()$/.exec(text)?.[1];
	if (number && own > 0) {
		const before = new RegExp(`^\\s*(?:In )?Case ${Number(number) - 1}\\b`);
		const last = opener(above, own, (l) => before.test(l));
		return last === undefined ? null : to(indentOf(last));
	}
	if (own > 0 && /^distill (?:theorem|lemma|def|example)$/.test(text)) {
		const last = opener(above, own, (l) => DECLARES.test(l));
		return last === undefined ? null : to(indentOf(last));
	}
	if (own > 0 && text === 'proof') return to(statementAbove(above, own));
	// Right under a step, a line without its spaces would be a comment, which nobody checks.
	const last = above.at(-1) ?? '';
	// Right under "Proof.", a sentence begins the proof, and a command such as `distill lemma` does not. Only the first letter asks: a line that was there
	// before, or that the author has taken out again, stays.
	const isFirstLetter = text.length === 1 && text !== text.toLowerCase();
	if (isFirstLetter && last.trim() === 'proof' && own <= indentOf(last)) {
		const isProof = statementAbove(above.slice(0, -1), Math.max(indentOf(last), 2)) !== undefined;
		return isProof ? indentOf(last) + 2 : null;
	}
	if (own === 0 && STEP_WORDS.test(text) && last.trim() && indentOf(last) > 0) {
		const begin = opener(above, indentOf(last), (l) => ENDS_PROOF.test(l) || l.trim() === 'proof');
		return begin?.trim() === 'proof' && !IS_TEXT.test(text) ? indentOf(last) : null;
	}
	return null;
}
