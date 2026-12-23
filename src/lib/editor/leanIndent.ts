import { indentService } from '@codemirror/language';

/** What a Lean line ends with when the next line belongs inside it. */
const OPENS_BLOCK = /(?:\bby|\bdo|\bwhere|\bfrom|\bfun|:=|=>|←)$/;

/** The spaces a new line starts with, after the text `before` it on the line above. */
export function leanIndentAfter(before: string): number {
	const code = before.replace(/\s--.*$/, '').trimEnd();
	const own = before.length - before.trimStart().length;
	// `· tac` continues under `tac`.
	const bullet = /^\s*[·.] /.test(before) ? 2 : 0;
	return own + bullet + (OPENS_BLOCK.test(code) ? 2 : 0);
}

/** Enter in the Lean editor: two more spaces after `by`, `:=`, `=>` and the like, otherwise as above. */
export const leanIndent = indentService.of((context, pos) => {
	const line = context.state.doc.lineAt(pos);
	// While Enter is handled, `pos` is where the new line starts, so the text before it is on this line.
	return leanIndentAfter(line.text.slice(0, pos - line.from));
});
