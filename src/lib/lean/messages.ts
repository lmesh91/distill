import type { Segment } from '../richText/parse.ts';
import { unicodeToLatex } from '../math/notationRegistry.ts';

/** Code that a message quotes: in backticks, or in quotation marks that are not apostrophes. */
const QUOTED = /`[^`\n]+`|(?<![\p{L}\p{N}])'[^'\n]+'+(?![\p{L}\p{N}])/gu;

const code = (text: string): Segment => ({ kind: 'code', code: text, lang: 'lean4', block: false });

/**
 * What a message quotes: words stay in quotation marks, a formula such as `x ∈ B` is typeset, and anything
 * else is code.
 */
const quoted = (text: string, mark: string): Segment => {
	if (mark === "'" && /^\p{L}[\p{L}-]+(?: [\p{L}-]+)*$/u.test(text))
		return { kind: 'text', text: `“${text}”` };
	return /[=≠<>≤≥∈∉⊆⊂∪∩∣↔∧∨¬+*∅]/u.test(text) && !/\p{L}{2}|:=|=>|[⟨⟩@↦]/u.test(text)
		? { kind: 'math', tex: unicodeToLatex(text), display: false }
		: code(text);
};

/**
 * A message of Lean or Distill as sentences and code. Lean puts an expression on an indented line, and
 * a goal in a paragraph that has a line with `⊢`.
 */
export function messageSegments(message: string): Segment[] {
	const out: Segment[] = [];
	const say = (text: string) => {
		const last = out.at(-1);
		if (last?.kind === 'text') last.text += text;
		else if (text) out.push({ kind: 'text', text });
	};
	const paragraphs = message.split(/\n[ \t]*\n/);
	paragraphs.forEach((paragraph, p) => {
		if (p > 0) say('\n\n');
		const isGoal = /^⊢/m.test(paragraph);
		paragraph.split('\n').forEach((line, i) => {
			if (i > 0) say('\n');
			const isLead = p === 0 && i === 0;
			if (line.trim() && (/^\s/.test(line) || (isGoal && !isLead))) {
				out.push(code(line));
				return;
			}
			let at = 0;
			for (const m of line.matchAll(QUOTED)) {
				say(line.slice(at, m.index));
				const said = quoted(m[0].slice(1, -1), m[0][0]);
				if (said.kind === 'text') say(said.text);
				else out.push(said);
				at = m.index + m[0].length;
			}
			say(line.slice(at));
		});
	});
	return out;
}

/** Whether a message only says that a proof goes on. What is there is right, as far as it goes. */
export const isUnfinished = (message: string): boolean =>
	/^\s*This (?:proof|part|case) is not finished/.test(message);

/**
 * A number at the beginning of a product, which is known by what is in front of it. Anywhere else, leaving out the sign says something else: `n / 2 * k` is
 * not `n / 2k`, and `f 2 * k` is not `f 2k`. `2e` and `0x` begin a number for Lean.
 */
const NUMBER_FIRST =
	/(?<=^|[([{|,]\s?|(?<![\p{L}\p{N}_'])'|[=≠<>≤≥+∣∈∧∨→↔¬]\s?|\s-\s|(?<![\p{L}\p{N}_])(?:that|and|or|if|then|since|so|by|to|modulo|is)\s)(?!\d+ \* [eE](?![\p{L}\p{N}_'])|0 \* )(\d+) \* (?=\(|\p{L}(?![\p{L}\p{N}_']))/giu;

/**
 * `text` with its formulas as `source` has them: `2k` and `n^2` for somebody who writes that, and otherwise `2 * k` and `n ^ 2`, which is how
 * Distill writes. It reads both. Lean does not, so code stays as it is.
 */
export function inStyleOf(source: string, text: string): string {
	const isShort =
		/(?<![\p{L}\p{N}_.])\d+(?:\p{L}(?![\p{L}\p{N}])|\()/u.test(source) && !source.includes('*');
	const isTight = /\S\^\S/.test(source) && !source.includes(' ^ ');
	const styled = (part: string) => {
		const out = isShort ? part.replace(NUMBER_FIRST, '$1') : part;
		return isTight ? out.replaceAll(' ^ ', '^') : out;
	};
	// A goal is a paragraph with a line `⊢`.
	return text
		.split(/(\n[ \t]*\n)/)
		.map((paragraph) =>
			/⊢|:=/.test(paragraph)
				? paragraph
				: paragraph
						.split(/(`[^`]*`)/)
						.map((part, i) => (i % 2 ? part : styled(part)))
						.join('')
		)
		.join('');
}
