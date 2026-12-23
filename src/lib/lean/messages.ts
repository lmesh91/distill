import type { Segment } from '../richText/parse.ts';
import { unicodeToLatex } from '../math/notationRegistry.ts';

/** Code that a message quotes: in backticks, or in quotation marks that are not apostrophes. */
const QUOTED = /`[^`\n]+`|(?<![\p{L}\p{N}])'[^'\n]+'+(?![\p{L}\p{N}])/gu;

const code = (text: string): Segment => ({ kind: 'code', code: text, lang: 'lean4', block: false });

/** What a message quotes: a formula if it has symbols and no words, such as `x ∈ B`, and code otherwise. */
const quoted = (text: string): Segment =>
	/[=≠<>≤≥∈∉⊆⊂∪∩∣↔∧∨¬+*∅]/u.test(text) && !/\p{L}{2}|:=|=>|[⟨⟩@↦]/u.test(text)
		? { kind: 'math', tex: unicodeToLatex(text), display: false }
		: code(text);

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
				out.push(quoted(m[0].slice(1, -1)));
				at = m.index + m[0].length;
			}
			say(line.slice(at));
		});
	});
	return out;
}
