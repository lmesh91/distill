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
	/** How the string that is open began: `"`, or `r"##` for `r##"`, where a backslash is only a sign */
	string: string;
}
export const OUTSIDE: Inside = { comments: 0, isDoc: false, string: '' };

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

/** Where the string ends that is open at `at`, or -1 */
function endOfString(text: string, at: number, closing: string): number {
	if (closing !== '"') {
		const found = text.indexOf(closing.slice(1), at);
		return found < 0 ? -1 : found + closing.length - 1;
	}
	for (let i = at; i < text.length; i++) {
		if (text[i] === '\\') i++;
		else if (text[i] === '"') return i + 1;
	}
	return -1;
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
	const comment = (start: number, depth: number, isDoc: boolean): Inside => {
		const found = endOfComment(text, start, depth);
		push(isDoc ? 'doc' : 'comment', found.end, found.depth > 0);
		return found.depth > 0 ? { ...OUTSIDE, comments: found.depth, isDoc } : OUTSIDE;
	};
	const string = (start: number, closing: string): Inside => {
		const end = endOfString(text, start, closing);
		push('string', end < 0 ? text.length : end, end < 0);
		return end < 0 ? { ...OUTSIDE, string: closing } : OUTSIDE;
	};
	let now = inside;
	if (now.comments > 0) now = comment(0, now.comments, now.isDoc);
	else if (now.string) now = string(0, now.string);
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
			const isDoc = text.startsWith('/--', at);
			now = comment(at + (isDoc || text.startsWith('/-!', at) ? 3 : 2), 1, isDoc);
			continue;
		}
		const raw = matchAt(RAW, text, at);
		if (raw) {
			now = string(at + raw[0].length, `r"${raw[1]}`);
			continue;
		}
		if (text[at] === '"') {
			now = string(at + 1, '"');
			continue;
		}
		if (matchAt(CHAR, text, at)) push('char', CHAR.lastIndex);
		else if (matchAt(NAME, text, at)) push('name', NAME.lastIndex);
		else if (matchAt(NUMBER, text, at)) push('number', NUMBER.lastIndex);
		else push('sign', at + String.fromCodePoint(text.codePointAt(at)!).length);
	}
	return { tokens, inside: now };
}

/** What is neither space nor a comment */
export const isCode = ({ kind }: Token): boolean =>
	kind !== 'space' && kind !== 'comment' && kind !== 'doc';

/** What a string without escapes says */
export const textInString = ({ text }: Token): string =>
	text.slice(text.indexOf('"') + 1, text.lastIndexOf('"'));
