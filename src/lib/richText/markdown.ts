/**
 * Markdown with formulas, as in comments between the declarations. This says what each part of a text is, and `editor/comments.ts` shows it
 * in an editor: the text itself stays, so that it can be edited in place.
 */
import { GFM, parser as commonMark, type MarkdownConfig } from '@lezer/markdown';
import { closesFormula, linesInsideBlocks, opensFormula } from '../document/comments.ts';

/** What stands at `[from, to)` of a text. `near` is where the cursor has to be to show it as it is written. */
export type Mark =
	/** The whole line that starts at `from` */
	| { kind: 'line'; from: number; look: Look; depth?: number }
	| { kind: 'words'; from: number; to: number; look: Look; href?: string }
	| { kind: 'sign'; from: number; to: number; near: [number, number]; shown?: string }
	| { kind: 'formula'; from: number; to: number; tex: string; isDisplay: boolean }
	| { kind: 'code'; from: number; to: number; lang: string };

export type Look =
	| 'h1' | 'h2' | 'h3' | 'h4' | 'h5' | 'h6'
	| 'bold' | 'italic' | 'strike' | 'code' | 'link'
	| 'code-line' | 'fence' | 'quote' | 'list' | 'table' | 'rule'; // prettier-ignore

const DOLLAR = 36;
const isSpace = (char: string) => char === '' || /\s/.test(char);

/** `$x$`, `$$x$$`, and `$$` with the formula on lines of its own. "It costs $5 or $6" has none. */
const formulas: MarkdownConfig = {
	defineNodes: [
		{ name: 'Formula' },
		{ name: 'DisplayFormula' },
		{ name: 'FormulaBlock', block: true }
	],
	parseBlock: [
		{
			name: 'FormulaBlock',
			before: 'FencedCode',
			parse(cx, line) {
				if (!opensFormula(line.text)) return false;
				const from = cx.lineStart + line.pos;
				let to = cx.lineStart + line.text.length;
				while (cx.nextLine()) {
					to = cx.lineStart + line.text.length;
					if (closesFormula(line.text)) {
						cx.nextLine();
						break;
					}
				}
				cx.addElement(cx.elt('FormulaBlock', from, to));
				return true;
			},
			endLeaf: (_, line) => opensFormula(line.text)
		}
	],
	parseInline: [
		{
			name: 'Formula',
			before: 'Escape',
			parse(cx, next, pos) {
				if (next !== DOLLAR) return -1;
				const isDisplay = cx.char(pos + 1) === DOLLAR;
				const start = pos + (isDisplay ? 2 : 1);
				if (!isDisplay && isSpace(cx.slice(start, Math.min(start + 1, cx.end)))) return -1;
				for (let end = start; end < cx.end; end++) {
					const char = cx.char(end);
					if (char === 92) end++;
					else if (char === 10 && !isDisplay) return -1;
					else if (char === DOLLAR && end > start) {
						if (isDisplay && cx.char(end + 1) !== DOLLAR) continue;
						const after = end + (isDisplay ? 2 : 1);
						if (!isDisplay) {
							const isPrice = after < cx.end && /\d/.test(cx.slice(after, after + 1));
							if (isPrice || isSpace(cx.slice(end - 1, end))) return -1;
						}
						return cx.addElement(cx.elt(isDisplay ? 'DisplayFormula' : 'Formula', pos, after));
					}
				}
				return -1;
			}
		}
	]
};

const parser = commonMark.configure([GFM, formulas]);

const LOOKS: Record<string, Look> = {
	StrongEmphasis: 'bold',
	Emphasis: 'italic',
	Strikethrough: 'strike',
	InlineCode: 'code',
	Link: 'link',
	Image: 'link',
	Autolink: 'link'
};

/** Only addresses that lead to a page or a person */
const safeAddress = (url: string): string | undefined =>
	/^(?:https?:\/\/|mailto:)/i.test(url) ? url : /^www\./i.test(url) ? `https://${url}` : undefined;

const cache = new Map<string, Mark[]>();

export function marksOf(text: string): Mark[] {
	const known = cache.get(text);
	if (known) return known;
	const marks = readMarks(text);
	if (cache.size > 500) cache.clear();
	cache.set(text, marks);
	return marks;
}

function readMarks(text: string): Mark[] {
	const marks: Mark[] = [];
	const lineStart = (at: number) => text.lastIndexOf('\n', at - 1) + 1;
	const lineEnd = (at: number) => {
		const end = text.indexOf('\n', at);
		return end < 0 ? text.length : end;
	};
	const lineAt = (at: number): [number, number] => [lineStart(at), lineEnd(at)];
	const linesIn = (from: number, to: number, look: Look, depth?: number) => {
		for (let at = lineStart(from); at <= to; at = lineEnd(at) + 1) {
			marks.push({ kind: 'line', from: at, look, depth });
			if (lineEnd(at) >= text.length) break;
		}
	};
	const isOneLine = (from: number, to: number) => !text.slice(from, to).includes('\n');
	let depth = 0;
	parser.parse(text).iterate({
		enter(node) {
			const { name, from, to } = node;
			const parent = node.node.parent;
			const parentName = parent?.name ?? '';
			const near = (is: { from: number; to: number } | null = parent): [number, number] =>
				is ? [is.from, is.to] : [from, to];
			const sign = (at: [number, number], shown?: string, end = to) => {
				if (end > from && isOneLine(from, end))
					marks.push({ kind: 'sign', from, to: end, near: at, shown });
			};
			const heading = /^(?:ATX|Setext)Heading(\d)$/.exec(name);
			if (heading) linesIn(from, to, `h${heading[1]}` as Look);
			else if (LOOKS[name]) {
				const url = name === 'InlineCode' ? null : node.node.getChild('URL');
				const href = url ? safeAddress(text.slice(url.from, url.to)) : undefined;
				marks.push({ kind: 'words', from, to, look: LOOKS[name], href });
			} else
				switch (name) {
					case 'HeaderMark': {
						const isBefore = parentName.startsWith('ATX') && from === parent!.from;
						// The spaces after `#` belong to it.
						const spaces = isBefore ? /^[^\S\n]*/.exec(text.slice(to))![0].length : 0;
						sign(near(), undefined, to + spaces);
						break;
					}
					case 'EmphasisMark':
					case 'StrikethroughMark':
						sign(near());
						break;
					case 'CodeMark':
						if (parentName === 'InlineCode') sign(near());
						break;
					case 'LinkMark':
						// `](` and all after it is one sign, with the address in it.
						if (text[from] === ']' || (parentName === 'Autolink' && from > parent!.from)) {
							if (parentName === 'Autolink') sign(near());
							else if (
								marks.at(-1)?.kind !== 'sign' ||
								(marks.at(-1) as { to: number }).to < parent!.to
							)
								sign(near(), undefined, parent!.to);
						} else if (text[from] === '[' || text.startsWith('![', from) || text[from] === '<')
							sign(near());
						break;
					case 'URL':
						if (!['Link', 'Image', 'Autolink', 'LinkReference'].includes(parentName))
							marks.push({
								kind: 'words',
								from,
								to,
								look: 'link',
								href: safeAddress(text.slice(from, to))
							});
						break;
					case 'Escape':
						marks.push({ kind: 'sign', from, to: from + 1, near: [from, to] });
						break;
					case 'Formula':
					case 'DisplayFormula':
					case 'FormulaBlock': {
						const written = text.slice(from, to);
						const isDisplay = name !== 'Formula';
						const tex = written.replace(isDisplay ? /^\$\$|\$\$\s*$/g : /^\$|\$$/g, '').trim();
						// While it is not closed, or empty, it is text.
						if (tex && (name !== 'FormulaBlock' || closesFormula(written.slice(2))))
							marks.push({ kind: 'formula', from, to, tex, isDisplay });
						else if (name === 'FormulaBlock') linesIn(from, to, 'code-line');
						return false;
					}
					case 'FencedCode': {
						linesIn(from, to, 'code-line');
						const info = node.node.getChild('CodeInfo');
						const code = node.node.getChildren('CodeText');
						const lang = info ? text.slice(info.from, info.to).trim() : '';
						const ends = node.node.getChildren('CodeMark');
						for (const { from: at } of ends) {
							const line = lineAt(at);
							marks.push({ kind: 'line', from: line[0], look: 'fence' });
							marks.push({ kind: 'sign', from: at, to: line[1], near: [from, to] });
						}
						if (code.length > 0)
							marks.push({ kind: 'code', from: code[0].from, to: code.at(-1)!.to, lang });
						return false;
					}
					case 'CodeBlock':
						linesIn(from, to, 'code-line');
						marks.push({ kind: 'code', from, to, lang: '' });
						return false;
					case 'Blockquote':
						linesIn(from, to, 'quote');
						break;
					case 'QuoteMark':
						sign(lineAt(from), undefined, to + (text[to] === ' ' ? 1 : 0));
						break;
					case 'BulletList':
					case 'OrderedList':
						depth++;
						break;
					case 'ListItem':
						linesIn(from, from, 'list', depth);
						break;
					case 'ListMark':
						if (parent?.parent?.name === 'BulletList') sign(lineAt(from), '•');
						break;
					case 'TaskMarker':
						sign(lineAt(from), text.slice(from, to).includes(' ') ? '☐' : '☑');
						break;
					case 'HorizontalRule':
						marks.push({ kind: 'line', from: lineStart(from), look: 'rule' });
						sign(lineAt(from));
						break;
					case 'Table':
						linesIn(from, to, 'table');
						break;
				}
		},
		leave({ name }) {
			if (name === 'BulletList' || name === 'OrderedList') depth--;
		}
	});
	return marks;
}

/**
 * What Enter puts at `column` of the last of these lines. A list goes on with its next item, and a table with its next row. If there is nothing in the
 * last one, an empty line takes its place, since Markdown takes text right under an item for a part of it.
 */
export function nextLine(
	lines: string[],
	column: number
): { insert: string; replacesLine?: boolean } {
	const line = lines[lines.length - 1];
	const [indent] = /^\s*/.exec(line)!;
	// Whether what comes below is in a block of code
	if (linesInsideBlocks([...lines, '']).at(-1)) return { insert: `\n${indent}` };
	const isAtEnd = column === line.length;
	if (/^\|.*\|$/.test(line) && isAtEnd)
		return /^[|\s]*$/.test(line) ? { insert: '\n', replacesLine: true } : { insert: '\n| ' };
	const item = /^(\s*)([-*+]|\d+[.)])( +)(\[[ xX]\] )?/.exec(line);
	if (!item || column < item[0].length) return { insert: `\n${indent}` };
	if (isAtEnd && item[0].length === line.length) return { insert: '\n', replacesLine: true };
	const number = /\d+/.exec(item[2]);
	const sign = number ? item[2].replace(number[0], String(Number(number[0]) + 1)) : item[2];
	return { insert: `\n${item[1]}${sign}${item[3]}${item[4] ? '[ ] ' : ''}` };
}
