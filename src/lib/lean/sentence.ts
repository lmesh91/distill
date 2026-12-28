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
/** What only Lean has, or could have: a type, a value, a name in quotes, a comment, an attribute */
const HAS_SIGN =
	/:=|=>|(?:^|\s):|[({[⦃][^(){}[\]⦃⦄]*:|^\s*\||--|\/-|["«»@#`_→↦∀∃λ]|(?<!\p{L})(?:sorry|where|extends)(?!\p{L})/u;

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
	const own = canHaveFields ? line : line.replace(/ where$/, '');
	const shows =
		// Lean needs a declaration behind `private`, and `local` is not for each of them.
		(MODIFIES.test(first) && PLAIN.test(next) && !isCommand(second)) ||
		(/^(?:local|scoped)$/.test(first) && DECLARES.test(second) && second !== 'instance') ||
		// It needs a name behind `theorem`, which is no word of its own.
		(DECLARES.test(first) &&
			(/^\d/.test(second) ||
				second === 'where' ||
				(DECLARES.test(second) && second !== 'inductive'))) ||
		(/^(?:theorem|lemma|def|axiom)$/.test(first) && /^[[(]?\d*[\])]$|^\[/.test(second)) ||
		words.slice(1).some((w, i) => JOINS.test(w) && (i > 0 || words.length > 2)) ||
		line.includes(FORMULA) ||
		(/[.,;]$/.test(line) && PLAIN.test(line.slice(0, -1)) && words.length > 2);
	if (!shows) return false;
	for (let i = at; i < lines.length; i++) {
		if (i > at && isCommand(lines[i].trimStart())) break;
		if (HAS_SIGN.test(i === at ? own : lines[i])) return false;
	}
	return true;
}
