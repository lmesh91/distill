import lists from '../../lean/programs.json' with { type: 'json' };

/**
 * Whether checking a text could run a program, for text that was pasted from outside.
 *
 * Lean runs code of a document only through a few words of its language, such as `#eval` or `macro`, and through some
 * attributes. They are all here, and so are the names of the types that programs with effects have. English and plain
 * theorems need none of them. The text is not parsed: a word in a comment counts, too, since a mistake in that
 * direction costs a question, and in the other one it runs a program. So this must not use `src/lib/lean/tokens.ts`, or
 * anything else that says where a comment or a string ends: being wrong about that would hide all that comes after it.
 *
 * The lists are for the version of Lean in `lean/lean-toolchain`. `e2e/words.ts` fails if there is another one, or if
 * Distill has a new command or attribute, until somebody has looked at what is new and changed `reviewed`.
 */

export const reviewed = {
	lean: '4.36.0',
	/** Distill's own commands. Some take a text and read it as Lean once more, and are noticed below. */
	commands: [
		'commandTactic_internals_',
		'conceptCmd',
		'factCmd',
		// It names theorems, and only their types are looked at. Nothing of the document is run or read as Lean once more.
		'inFullCmd',
		'latexCmd',
		'latexPatternCmd',
		'leanFormCmd',
		'obviousCmd',
		'preferLeanCmd',
		'proofMethodCmd',
		'wordingCmd'
	],
	/**
	 * The ones that a document gets with `open Distill.English`. They make a theorem or a definition from sentences, and run nothing
	 * of it. The Lean and the attributes that can be written in them are noticed by their own words. `distillWordsCmd` makes new words,
	 * and counts.
	 */
	scopedCommands: [
		'distillDefCmd',
		'distillExampleCmd',
		'distillInductiveCmd',
		'distillInstanceCmd',
		'distillLemmaCmd',
		'distillModified',
		'distillStructureCmd',
		'distillTextbook',
		'distillTheoremCmd',
		'distillWordsCmd'
	],
	/** Distill's attributes that register a function, which then runs. */
	runningAttributes: [
		'distill_clause',
		'distill_indented_section',
		'distill_reduction',
		'distill_section_extract',
		'distill_step_render',
		'distill_trace'
	],
	/** The ones that only name things. In a document they are written as `distill_name` and so on. */
	namingAttributes: [
		'distillAdjectiveAttr',
		'distillExtAttr',
		'distillFactAttr',
		'distillLatexAttr',
		'distillNameAttr',
		'distillNotationAttr',
		'distillNounAttr',
		'distillOperationAttr',
		'distillPhraseAttr',
		'distillUnfoldAttr'
	]
};

/**
 * The words that decide, which `distill verify` uses, too (`lean/Distill/Translation/Programs.lean`):
 *
 * - `showing`: commands that begin with `#` and only show something. Every other one counts.
 * - `describing`: attributes that only say how a theorem or a definition is used. Every other one counts.
 * - `describingOptions`: settings that are about proofs and how they are shown. Others can write files.
 * - `running`: everything that runs code of the document, and the names of the types that programs with effects have.
 * - `newWords`: Distill's commands that make words, which can be put together from pieces.
 */
const showing = new Set(lists.showing);
const describing = new Set(lists.describing);
const running = new Set(lists.running);
const startsWithOneOf = (word: string, starts: string[]) => starts.some((s) => word.startsWith(s));
const isDescribingOption = (option: string) =>
	lists.describingOptions.includes(option) ||
	startsWithOneOf(option, lists.describingOptionPrefixes);

/** All words that count are in these letters. Any other sign can end the word before it: `sᶜrun_cmd` is `sᶜ` and `run_cmd`. */
const words = /[A-Za-z_][\w!?']*/g;
const newWord = new RegExp(String.raw`distill\s*(?:/-|--|(?:${lists.newWords.join('|')})\b)`);

export function canRunPrograms(text: string): boolean {
	try {
		return hasProgram(text);
	} catch {
		// It is too long for a regular expression.
		return true;
	}
}

function hasProgram(text: string): boolean {
	for (const [word] of text.matchAll(words))
		if (running.has(word) || startsWithOneOf(word, lists.runningPrefixes)) return true;
	// New words of Distill can be put together from pieces, and a string can hide what is in it.
	if (newWord.test(text)) return true;
	if (/\\(x[\da-f]{2}|u[\da-f]{4}|\r?\n)/i.test(text)) return true;
	for (const [, command] of text.matchAll(/#\s*([a-z][\w!?]*)/g))
		if (!showing.has(command)) return true;
	for (const [, option, next] of text.matchAll(/set_option(?:\s+|(?=\/-|--|«))([\w.]*)(.?)/gsu))
		if (!isDescribingOption(option) || !/^\s?$/.test(next)) return true;
	if (hasBracketInSign(text)) return true;
	for (const { 0: start, index } of text.matchAll(/@\s*\[|attribute\s*(?:\[|\/-|--)/g))
		if (!start.endsWith('[') || !onlyDescribes(text.slice(index + start.length))) return true;
	return false;
}

/** What Lean takes for a letter besides a to z (`isLetterLike`), and the small signs that can stand in a name */
const LETTERS = 'α-κμ-ωΑ-ΟΡΤ-Ωϊ-ϻ\\u1f00-\\u1ffe\\u2100-\\u214f\\u{1d49c}-\\u{1d59f}À-ÖØ-öø-ſ';
const SMALL = '₀-₉ₐ-ₜᵢ-ᵪⱼ';

/**
 * One attribute with what it is given, up to the comma or the bracket after it: words, numbers, arrows, and these in brackets, a text, and since when
 * something is deprecated. Nothing else is here, since Lean has many ways to write where something ends: `'"'`, `r"\"`, `s! "{"]"}"`, `throwError "{"]"}"`.
 */
const attribute = (() => {
	// Only the space that Lean knows. Whole words, so that there is only one way to read them
	const word = String.raw`[A-Za-z_${LETTERS}][\w'${LETTERS}${SMALL}]*(?![\w'${LETTERS}${SMALL}])`;
	const plain = String.raw`${word}|\d+(?![\d'])|[ \t\r\n.:=>←→↓↑↔]|-(?!-)`;
	const string = String.raw`"(?:[^"\\]|\\[\\nt])*"`;
	const since = String.raw`\([ \t\r\n]*since[ \t\r\n]*:=[ \t\r\n]*${string}[ \t\r\n]*\)`;
	const inBrackets = String.raw`\[(?:${plain})*\]|\((?![ \t\r\n]*attr\b)(?:${plain})*\)`;
	const argument = String.raw`(?:${plain}|(?<=[ \t\r\n])${string}|«[^«»]*»|${since}|${inBrackets})*`;
	return new RegExp(
		String.raw`[ \t\r\n←-]*(?:(?:local|scoped)[ \t\r\n]+)?([\w.]+)(!?)(?![\p{L}\p{N}_.!?'])(${argument})([,\]])`,
		'suy'
	);
})();

/** Whether a sign of a notation has a bracket in it, as in `"b)]"`. A list does not end where it seems to then. */
const hasBracketInSign = (text: string): boolean =>
	/notation|infix|prefix|postfix/.test(text) &&
	text.split('"').some((piece) => /^[^ \t\r\n]{2,}$/.test(piece.trim()) && /[\])]/.test(piece));

/**
 * Whether the list of attributes that `rest` begins with has nothing in it but attributes from `describing`: `simp, ext high]`. Whatever is not
 * as simple as that counts as something else, such as a comment, a list that nobody closes, or `(attr := …)`, which
 * gives attributes to something else.
 */
function onlyDescribes(rest: string): boolean {
	attribute.lastIndex = 0;
	for (;;) {
		const found = attribute.exec(rest);
		if (!found) return false;
		const [, name, mark, given, end] = found;
		if (!describing.has(name)) return false;
		// These can be given any term, and there `throwError "{"` is one.
		if (given.includes('"') && (mark || name === 'distill_signature')) return false;
		if (end === ']') return true;
	}
}

/** A line that begins something: neither empty nor indented. */
const begins = (line: string | undefined) => line !== undefined && /^\S/.test(line);

/**
 * What an edit has to do with: the lines that it changed, the command that they stand in, and what is right before that
 * without an empty line, since a command can go on in the next line.
 */
export function surroundings(before: string, after: string): string {
	const [old, now] = [before.split('\n'), after.split('\n')];
	let first = 0;
	while (first < old.length && first < now.length && old[first] === now[first]) first++;
	let same = 0;
	while (
		same < Math.min(old.length, now.length) - first &&
		old[old.length - 1 - same] === now[now.length - 1 - same]
	)
		same++;
	let last = now.length - same;
	while (first > 0 && !begins(now[first])) first--;
	while (first > 0 && now[first - 1].trim() !== '') first--;
	while (last < now.length && !begins(now[last])) last++;
	return now.slice(Math.max(first, 0), last).join('\n');
}
