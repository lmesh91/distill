/** Attributes and modifiers in front of a declaration: `@[simp] private theorem` */
const BEFORE =
	/^(?:(?:@\[[^\]]*\]|(?:private|protected|public|meta|noncomputable|nonrec|partial|unsafe|scoped|local)(?=\s))\s*)*/;
const WORD =
	/^(?:distill\s+)?(?:theorem|lemma|def|abbrev|axiom|instance|example|structure|class(?:\s+inductive)?|inductive|coinductive|opaque)(?![\p{L}\p{N}_'!?])/u;
/** Names, as in `foo.bar n`, and what Lean has behind them. "lemma 3: x" and "open sets of $G$" have something else. */
const SIGNATURE =
	/^(?:\s+(?:[\p{L}_][\p{L}\p{N}_.'!?]*|«[^»]*»)(?:\.\{[^}]*\})?)*\s*(?::|\||where(?!\p{L})|extends(?!\p{L})|\[|[({⦃][^)}⦄]*(?::|$))/u;

/**
 * Whether a declaration of Lean begins at this line, wherever it is moved to, and not a sentence with the same word: "example of a set", "class of
 * all groups". It can go on in the lines below.
 */
export function declaresAt(lines: string[], at: number): boolean {
	const line = lines[at].trim();
	const [before] = BEFORE.exec(line)!;
	const start = line.slice(before.length);
	// `@[simp]` on a line of its own
	if (start === '' && before !== '') return true;
	const [word] = WORD.exec(start) ?? [];
	if (word === undefined) return false;
	if (before !== '' || word.startsWith('distill')) return true;
	const below = lines.slice(at + 1, at + 4).join(' ');
	return (
		SIGNATURE.test(start.slice(word.length)) ||
		// The type is on the next line.
		(/^(?:\s+[^\s$\\]+)?$/.test(start.slice(word.length)) &&
			SIGNATURE.test(` ${below.trim()}`.replace(/^ (?=\p{L})/u, '\n')))
	);
}
