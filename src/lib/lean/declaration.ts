/**
 * Where code of Lean begins in a text that can also have sentences. Many words that begin a command begin a line of a sentence, too: "class of all
 * groups", "open sets". So a word is not enough where text is expected, and there has to be something that only Lean has. This is the one place
 * that says what that is, for what comes from the clipboard and for the document.
 */

/** Attributes and modifiers in front of a declaration: `@[simp] private theorem` */
const BEFORE =
	/^(?:(?:@\[[^\]]*\]|(?:private|protected|public|meta|noncomputable|nonrec|partial|unsafe|scoped|local)(?=\s))\s*)*/;
const NAME = String.raw`(?:[\p{L}_][\p{L}\p{N}_.'!?₀-₉]*|«[^»]*»)(?:\.\{[^}]*\})?`;
const DECLARES = new RegExp(
	String.raw`^(?:theorem|lemma|def|abbrev|axiom|instance|example|structure|class|inductive|coinductive|opaque)(?![\p{L}\p{N}_'!?])((?:\s+(?!(?:where|extends)(?!\p{L}))${NAME}|\s*(?:\([^()]*\)|\{[^{}]*\}|\[[^[\]]*\]|⦃[^⦃⦄]*⦄))*)(\s*)(.*)$`,
	'u'
);
/** Commands that say nothing else in their line: `open Nat`, `set_option pp.all true` */
const SHORT =
	/^(?:(?:open|namespace|import|export|section|end) [\p{Lu}][^\s$\\]*$|set_option \S+\.\S+ |attribute \[)/u;
/** Signs that no sentence has: `x := 1`, `fun x => x`, `(n : ℕ)` */
const SIGNS = /:=|=>|(?<![\p{L}\p{N}_])sorry(?![\p{L}\p{N}_])|[({⦃][\p{L}_][\p{L}\p{N}_'₀-₉ ]* : /u;

/** Whether this line begins code, whatever comes after it. `below` is the next line. */
export function beginsLean(line: string, below = ''): boolean {
	const text = line.trim();
	if (text.startsWith('@[') || SHORT.test(text)) return true;
	const start = text.slice(BEFORE.exec(text)![0].length);
	if (
		/^distill\s+(?:theorem|lemma|def|example|structure|inductive|instance|phrase)(?!\p{L})/u.test(
			start
		)
	)
		return true;
	const [, given = '', space, rest] = DECLARES.exec(start) ?? [];
	if (rest === undefined) return false;
	const names = given.replace(/\([^()]*\)|\{[^{}]*\}|\[[^[\]]*\]|⦃[^⦃⦄]*⦄/g, ' ').trim();
	// A sentence can have more words here: "class of groups where", "theorem says the following: …"
	const isOneName = !/\s/.test(names);
	const next = rest === '' ? below.trim() : rest;
	if (/^:(?!:)/.test(next)) return isOneName || rest === '' || (space !== '' && /^:\s/.test(rest));
	if (/^\|/.test(next)) return /^inductive/.test(start) || (rest === '' && isOneName);
	if (rest === 'where')
		return isOneName || /^\s+[\p{L}_][^\s:]*\s.*:|^\s+[\p{L}_][^\s:]*:/u.test(below);
	return /^extends\s+[\p{Lu}]/u.test(rest);
}

/**
 * For each line, whether code begins there: `beginsLean`, or a word that begins a command (`isCommand`) with a sign of Lean behind it. The signs
 * count up to a line that `isEnd`.
 */
export function startsOfLean(
	lines: string[],
	isCommand: (line: string) => boolean,
	isEnd: (line: string) => boolean
): boolean[] {
	const starts = lines.map(() => false);
	const code = lines.map((l) => l.replace(/\/-.*?-\//g, ' ').replace(/(^|\s)--.*$/, ''));
	let hasSign = false;
	for (let i = lines.length - 1; i >= 0; i--) {
		if (i + 1 < lines.length && isEnd(lines[i + 1])) hasSign = false;
		hasSign ||= SIGNS.test(code[i]);
		if (lines[i].trim() === '') continue;
		starts[i] = beginsLean(code[i], code[i + 1]) || (hasSign && isCommand(lines[i].trimStart()));
	}
	return starts;
}
