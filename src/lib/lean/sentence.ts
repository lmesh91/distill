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
const PLAIN = new RegExp(String.raw`^${word}(?:,? ${word})*$`, 'u');
/** Those of them that nobody gives to a list of names */
const VERBS = /^(?:is|are|was|were|that|which|has|have|says)$/;
/** What only Lean has, or could have: a type, a value, a name in quotes, a comment, an attribute, a list of variables. `[2]` is a source. */
const HAS_SIGN =
	/:=|=>|(?:^|\s):|\([^()]*:|[{⦃]|\[(?!\d+\])|^\s*\||--|\/-|["«»@#`_→↦∀∃λ]|(?<!\p{L})(?:sorry|extends|hiding|renaming)(?!\p{L})|(?<!\p{L})(?:where|in)\s*$/u;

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
		: words.length > 3 && (joins.size > 1 || [...joins].some((w) => VERBS.test(w)));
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
		line.includes(FORMULA) ||
		(line.endsWith('.') && PLAIN.test(line.slice(0, -1)) && words.length > 2);
	if (!shows) return false;
	// `axiom foo an a: a = an`, but not "theorem says the following: a set"
	const [, , behind] = /^([^:]*[^\s:]):(.*)$/.exec(line) ?? [];
	const isAnnounced = joins.size > 1 && PLAIN.test((behind ?? '').trim().replace(/\.$/, ''));
	if (
		behind?.trim() &&
		isDeclaration &&
		!/^\d/.test(second) &&
		!isAnnounced &&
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
