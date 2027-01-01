/**
 * Whether a line that begins with a word of Lean is a sentence: "class of all groups", "open sets are …". Whoever takes a line for a sentence makes a
 * comment of it, and then Lean never hears of it. So nothing here looks for signs of Lean, which could be missing. A line is code, whatever it looks
 * like, unless something shows that Lean could not mean it. A sentence that stays code is seen by the author, and a command that is gone is not.
 */

const word = String.raw`[\p{L}_][\p{L}\p{N}_.'!?₀-₉-]*`;
/** Words that only join others. Lean has a few more, such as "for", "with" and "in", and names such as "a". */
const JOINS =
	/^(?:of|is|are|was|were|the|an|that|which|we|and|has|have|says|there|this|these|every|each|if|then|let|to)$/;
const MODIFIES =
	/^(?:private|protected|public|meta|noncomputable|nonrec|partial|unsafe|scoped|local)$/;
const DECLARES =
	/^(?:theorem|lemma|def|abbrev|axiom|instance|example|structure|class|inductive|coinductive|opaque)$/;
/** Any words can be names here: `include hs is js`. */
const TAKES_NAMES = /^(?:include|omit|open|export|universe)$/;
const PLAIN = new RegExp(String.raw`^${word}(?:,? ${word})*$`, 'u');
/** Those of them that nobody gives to a list of names */
const VERBS = /^(?:is|are|was|were|that|which|has|have|says)$/;
/** What only Lean has, or could have: a type, a value, a name in quotes, a comment, an attribute, a list of variables. `[2]` is a source. */
const HAS_SIGN =
	/:=|=>|(?:^|\s):|\([^()]*:|[{⦃]|\[(?!\d+\])|^\s*\||--|\/-|["«»@#`_→↦∀∃λ]|(?<!\p{L})(?:sorry|extends|hiding|renaming)(?!\p{L})|(?<!\p{L})(?:where|in)\s*$/u;

/** What `distill` declares. "distill the idea" is a sentence. */
const isKind = (word: string) => DECLARES.test(word) || word === 'phrase';

/** One formula of LaTeX, for those who have taken them out */
export const FORMULA = '$$';

/**
 * Whether the line at `at` is a sentence, for a line that begins with a word that `isCommand`. Any line up to the next command can belong to it, so
 * `axiom foo` is one with `: False` three lines below.
 */
export function isSentence(
	lines: string[],
	at: number,
	isCommand: (line: string) => boolean
): boolean {
	const line = lines[at].trim();
	const words = line.split(/\s+/);
	const [first, second = ''] = words;
	// Its title has any words: `distill theorem Sum is even`.
	if (first === 'distill' && isKind(second)) return false;
	const next = second.replace(/[.,;:]+$/, '');
	// `theorem foo where` has fields only behind a type or a value, and `class where` has no name.
	const canHaveFields = !/^(?:theorem|lemma|axiom|example)$/.test(first) && next !== 'where';
	const cited = /^(?:theorem|lemma|def|axiom)$/.test(first)
		? line.replace(/ \[[^\]]*\]/, '')
		: line;
	const own = canHaveFields ? cited : cited.replace(/ where$/, '');
	const joins = new Set(
		words.slice(1).filter((w, i) => JOINS.test(w) && (i > 0 || words.length > 2))
	);
	const isDeclaration = DECLARES.test(first);
	const isJoined = isDeclaration
		? joins.size > 0
		: !TAKES_NAMES.test(first) &&
			words.length > 3 &&
			(joins.size > 1 || [...joins].some((w) => VERBS.test(w)));
	const shows =
		// Lean needs a declaration behind `private`, and `local` is not for each of them.
		(MODIFIES.test(first) && PLAIN.test(next) && !isCommand(second)) ||
		(/^(?:local|scoped)$/.test(first) && DECLARES.test(second) && second !== 'instance') ||
		// It needs a name behind `theorem`, which is no word of its own.
		(isDeclaration &&
			(/^\d/.test(second) ||
				second === 'where' ||
				(DECLARES.test(second) && second !== 'inductive'))) ||
		(/^(?:theorem|lemma|def|axiom)$/.test(first) && /^[[(]?\d*[\])]$|^\[/.test(second)) ||
		isJoined ||
		// These are no names: "open if it is …"
		(TAKES_NAMES.test(first) && /^(?:if|then|let|have|at|with|from|for|else|by)$/.test(second)) ||
		line.includes(FORMULA) ||
		(line.endsWith('.') && PLAIN.test(line.slice(0, -1)) && words.length > 2);
	if (!shows) return false;
	// `axiom foo an a: a = an`
	if (
		isDeclaration &&
		/[^\s:]:(?:\s|$)/.test(line) &&
		!/^\d/.test(second) &&
		!line.includes(FORMULA)
	)
		return false;
	for (let i = at; i < lines.length; i++) {
		if (i > at && isCommand(lines[i].trimStart())) break;
		if (HAS_SIGN.test(i === at ? own : lines[i])) return false;
	}
	return true;
}

/** Whether a line has a sign of Lean, or one of those that go on with it, up to an empty line or the margin */
export function hasLeanSign(lines: string[], at: number): boolean {
	for (let i = at; i < lines.length && (i === at || /^\s+\S/.test(lines[i])); i++)
		if (HAS_SIGN.test(lines[i])) return true;
	return false;
}

/** Commands that no line of a paper looks like */
const IS_COMMAND =
	/^(?:#\p{L}|@\[|`|set_option\s\S+\s\S+$|(?:open|import|namespace)\s(?:scoped\s)?\p{Lu}[\p{L}\p{N}_.]*(?:\s\p{Lu}[\p{L}\p{N}_.]*)*(?:\sin)?$|deriving\sinstance\s|run_cmd\s|(?:notation|infix[lr]?|prefix|postfix)[:\w]*\s"|mutual$|universe(?:\s\p{L})+$|variable\s*[({[]|attribute\s*\[|(?:private|protected|noncomputable|unsafe|public|meta|nonrec)\s(?:section|theorem|lemma|def|axiom|abbrev|instance|structure|inductive|class|opaque)(?!\p{L}))/u;
const IS_CODE =
	/:=|=>|\.\{|(?:^|\s):(?:\s|$)|^\s*\||(?<!\p{L})sorry(?!\p{L})|\sextends\s\p{Lu}|^\s*(?:structure|class|instance|inductive)\s[\p{L}_][^\s,]*\swhere$/u;
/** `axiom foo (n : ℕ): n = 1`, and not "theorem says the following: a set" */
const hasType = (line: string): boolean => {
	const bare = line.replace(/\([^()]*\)|\{[^{}]*\}|\[[^[\]]*\]|⦃[^⦃⦄]*⦄/g, '()');
	const colon = bare.search(/[^\s:]:(?:\s|$)/);
	if (colon < 0) return false;
	const given = bare.slice(0, colon + 1).replace(/^\S+\s*/, '');
	const type = bare.slice(colon + 2).trim();
	return /^[^\s\d]\S*$|\)$/.test(given) || (type !== '' && !PLAIN.test(type.replace(/[.,;]$/, '')));
};

/**
 * Whether the line at `at` is code in a text that is surely LaTeX, since it has `\\begin{…}` where Lean has code. In a paper, any word can begin a line,
 * and one of them must not keep the whole paper from being read. So here code has to look like it.
 */
export function isCodeInPaper(
	lines: string[],
	at: number,
	isCommand: (line: string) => boolean
): boolean {
	const line = lines[at].trim().replace(/\s--(?:\s.*)?$/, '');
	if (IS_COMMAND.test(line) || /^distill\s/.test(line)) return true;
	if (DECLARES.test(line.split(/\s/)[0]) && !/^\S+\s+\d/.test(line) && hasType(line)) return true;
	if (isSentence(lines, at, isCommand)) return false;
	// `open foo -- c`, and another command below it
	if (/\s--(?:\s|$)/.test(lines[at]) && isCommand((lines[at + 1] ?? '').trimStart())) return true;
	for (let i = at; i < lines.length; i++) {
		if (i > at && isCommand(lines[i].trimStart())) break;
		if (IS_CODE.test(lines[i])) return true;
		// The type can come below an empty line.
		if (lines[i].trim() === '' && !/^\s*(?::|$)/.test(lines[i + 1] ?? 'a')) break;
	}
	return false;
}
