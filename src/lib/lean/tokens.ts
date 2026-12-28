/**
 * The pieces that Lean cuts a text into. Whoever asks what is code, a comment, a string or a word asks here, for a line of the document, its
 * header, or a paste that could run something. Each place that looked at the text itself had missed another form: `#guard/- why -/`, a setting
 * inside of a comment, and `r#"]"#`.
 *
 * This knows no words of Lean, only its signs for comments, strings and names. What it cannot be sure of is a `sign`, one character long.
 */

export interface Token {
	/** A `comment` is any of `-- …`, `/- … -/` and `/-! … -/`. A `doc` is `/-- … -/`, which belongs to the code below it. */
	kind: 'space' | 'comment' | 'doc' | 'string' | 'char' | 'name' | 'number' | 'sign';
	text: string;
	from: number;
	/** The end of this comment or string is not in the text. */
	isOpen?: boolean;
}

/** What a text stops in, so that the next line can go on with it */
export interface Inside {
	/** How many comments are open, one in another */
	comments: number;
	isDoc: boolean;
	/** How the string that is open began: `"`, `r"##` for `r##"`, where a backslash is only a sign, or `s"` for `s!"`, which can have code in braces */
	string: string;
	/** The braces in strings that are open, one in another, and how many other braces are open in each */
	holes: readonly number[];
}
export const OUTSIDE: Inside = { comments: 0, isDoc: false, string: '', holes: [] };

const NAME =
	/(?:«[^»\n]*»|[\p{L}_][\p{L}\p{N}_!?'₀-₉]*)(?:\.(?:«[^»\n]*»|[\p{L}_][\p{L}\p{N}_!?'₀-₉]*))*/uy;
const NUMBER = /\d[\p{L}\p{N}_]*(?:\.\d+)?/uy;
const CHAR = /'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^\\'\n])'/uy;
const RAW = /r(#*)"/y;
const SPACE = /\s+/y;

const matchAt = (pattern: RegExp, text: string, at: number): RegExpExecArray | null => {
	pattern.lastIndex = at;
	return pattern.exec(text);
};

/** Where the comment ends that is open at `at`, and how many are open there */
function endOfComment(text: string, at: number, depth: number): { end: number; depth: number } {
	const sign = /\/-|-\//g;
	sign.lastIndex = at;
	for (let found = sign.exec(text); found; found = sign.exec(text)) {
		depth += found[0] === '/-' ? 1 : -1;
		if (depth === 0) return { end: sign.lastIndex, depth };
	}
	return { end: text.length, depth };
}

/** Where the string ends that is open at `at`, or a brace begins code in it, or -1 */
function endOfString(text: string, at: number, closing: string): number {
	if (closing.startsWith('r')) {
		const found = text.indexOf(closing.slice(1), at);
		return found < 0 ? -1 : found + closing.length - 1;
	}
	for (let i = at; i < text.length; i++) {
		if (text[i] === '\\') i++;
		else if (text[i] === '"' || (closing === 's"' && text[i] === '{')) return i + 1;
	}
	return -1;
}

/** Whether a string that comes after these can have code in braces: `s!"…"`, `throwError "…"`, `throwErrorAt x "…"` */
function canHaveCode(before: Token[]): boolean {
	const code = before.slice(-200).filter(isCode);
	const isNameAt = (i: number, names: RegExp) =>
		code[i]?.kind === 'name' && names.test(code[i].text);
	/** Where the thing begins that ends at `i`: a name, or what stands in brackets */
	const startOf = (i: number) => {
		let depth = 0;
		for (; i > 0; i--) {
			if (')]'.includes(code[i].text)) depth++;
			if ('(['.includes(code[i].text)) depth--;
			if (depth <= 0) break;
		}
		return i;
	};
	const last = code.length - 1;
	if (isNameAt(last, /^(?:[sfm]|e?println)!$/)) return true;
	if (isNameAt(last, /^(?:throwError|logInfo|logWarning|logError|dbg_trace)$/)) return true;
	if (last < 0) return false;
	let place = startOf(last);
	while (code[place].text === '[') {
		if (isNameAt(place - 1, /^trace$/)) return true;
		if (place === 0) return false;
		// `x[0]`
		place = startOf(place - 1);
	}
	// These have the place first.
	return isNameAt(place - 1, /^(?:throwError|logInfo|logWarning|logError)At$/);
}

/** Cut `text` into pieces. All of them together are the text. `inside` is what it begins in. */
export function tokensOf(
	text: string,
	inside: Inside = OUTSIDE
): { tokens: Token[]; inside: Inside } {
	const tokens: Token[] = [];
	let at = 0;
	const push = (kind: Token['kind'], end: number, isOpen = false) => {
		tokens.push({ kind, text: text.slice(at, end), from: at, ...(isOpen && { isOpen }) });
		at = end;
	};
	let { comments, isDoc, string } = inside;
	const holes = [...inside.holes];
	const comment = (start: number) => {
		const found = endOfComment(text, start, comments);
		comments = found.depth;
		push(isDoc ? 'doc' : 'comment', found.end, comments > 0);
	};
	const readString = (start: number) => {
		const end = endOfString(text, start, string);
		push('string', end < 0 ? text.length : end, end < 0);
		if (end < 0) return;
		if (string === 's"' && text[end - 1] === '{') holes.push(0);
		string = '';
	};
	if (comments > 0) comment(0);
	else if (string) readString(0);
	while (at < text.length) {
		const space = matchAt(SPACE, text, at);
		if (space) {
			push('space', SPACE.lastIndex);
			continue;
		}
		if (text.startsWith('--', at)) {
			const end = text.indexOf('\n', at);
			push('comment', end < 0 ? text.length : end);
			continue;
		}
		if (text.startsWith('/-', at)) {
			// In `/--/`, Lean does not see the end of a comment.
			isDoc = text.startsWith('/--', at);
			comments = 1;
			comment(at + (isDoc || text.startsWith('/-!', at) ? 3 : 2));
			continue;
		}
		const raw = matchAt(RAW, text, at);
		if (raw || text[at] === '"') {
			string = raw ? `r"${raw[1]}` : canHaveCode(tokens) ? 's"' : '"';
			readString(at + (raw?.[0].length ?? 1));
			continue;
		}
		if (matchAt(CHAR, text, at)) push('char', CHAR.lastIndex);
		else if (matchAt(NAME, text, at)) push('name', NAME.lastIndex);
		else if (matchAt(NUMBER, text, at)) push('number', NUMBER.lastIndex);
		// `//` and `\\/` are one sign, so `{x // -1 < x}` has no comment in it without the space either.
		else if (/^(?:\/|\\)\//.test(text.slice(at, at + 2))) push('sign', at + 2);
		else {
			const sign = String.fromCodePoint(text.codePointAt(at)!);
			if (sign === '}' && holes.at(-1) === 0) {
				// The string goes on.
				holes.pop();
				string = 's"';
				readString(at + 1);
				continue;
			}
			if (holes.length > 0 && '{}'.includes(sign)) holes[holes.length - 1] += sign === '{' ? 1 : -1;
			push('sign', at + sign.length);
		}
	}
	return { tokens, inside: { comments, isDoc: comments > 0 && isDoc, string, holes } };
}

/** What is neither space nor a comment */
export const isCode = ({ kind }: Token): boolean =>
	kind !== 'space' && kind !== 'comment' && kind !== 'doc';

/** What a string without escapes says */
export const textInString = ({ text }: Token): string =>
	text.slice(text.indexOf('"') + 1, text.lastIndexOf('"'));
