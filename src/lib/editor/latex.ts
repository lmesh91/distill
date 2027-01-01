import { COMMAND_WORDS } from '../lean/commandWords.ts';
import { isCode, tokensOf } from '../lean/tokens.ts';
import { FORMULA, isCodeInPaper, isSentence } from '../lean/sentence.ts';
import {
	endOf,
	environmentAt,
	formula,
	FORMULAS,
	LOOKS,
	Reader,
	Reading,
	UNSEEN,
	withNames
} from './latexFormula.ts';

/**
 * Text that was copied from a LaTeX file, as Distill reads it. Markup goes away and commands become signs, and what is left says
 * the same as the page. Text and formulas are read apart, since the same characters mean something else in them.
 */

const THEOREMS = new Set(
	(
		'theorem lemma proposition corollary claim fact exercise problem question thm lem prop cor ex prob ' +
		'statement example'
	).split(' ')
);
const DEFINITIONS = new Set(['definition', 'defn', 'defi', 'dfn']);
/** Commands that say how the text in their braces looks. */
const STYLES = new Set(
	'emph textit textbf textsl textrm textsf text mbox underline textsc'.split(' ')
);
/** Environments that are only a place for text. */
const PLACES = new Set(['center', 'flushleft']);
const LISTS = new Set(['itemize', 'enumerate', 'description']);

const COMMANDS: ReadonlySet<string> = new Set(COMMAND_WORDS);
/** Whether a line begins with a word that begins a command. A sentence goes on with the first ones, too. */
const isCommand = (line: string): boolean => {
	const [word] = /^[\p{L}_]+/u.exec(line) ?? [''];
	return (
		!/^(?:in|where|proof)$/.test(word) && (/^(?:#\p{L}|@\[)/u.test(line) || COMMANDS.has(word))
	);
};
/** Formulas as they are written: `$x$`, and not `f $ g $ h`, which Lean has, too */
const FORMULAS_THERE =
	/\$\$[^$]*\$\$|\$(?![\s$])[^$\n]*(?<![\s\\])\$|\\\(.*?\\\)|\\\[[\s\S]{0,4000}?\\\]|\\begin\{(align|equation|gather|multline|displaymath|math|eqnarray)(\*?)\}[\s\S]{0,4000}?\\end\{\1\2\}/g;
const COMMANDS_THERE = /\\\{[^\n]*?\\\}|\\[A-Za-z]+\*?(?:\{[^{}\n]*\}|\[[^\]\n]*\])*/g;
const IS_LATEX = /\\begin\{\w+\*?\}|\\\([\s\S]*?\\\)|\\\[[\s\S]*?\\\]/;

/** Whether there is a formula between dollar signs, and not "$5 and $6" or `$HOME/$USER` */
const hasDollars = (text: string): boolean =>
	[...text.matchAll(/(?<![\\$])(\$\$?)([^$]+)\1(?!\$)/g)].some(
		([, , inner]) =>
			/\\[A-Za-z{}]/.test(inner) || !/^\s|\s$|\s[A-Za-z]{2,}|[A-Za-z]{4,}/.test(inner)
	);

/**
 * Whether text is LaTeX. Lean has `$x` and `\`, too, and LaTeX in its comments, and read as LaTeX it would lose its lines, and a declaration would
 * become a part of the comment above it. So a text is LaTeX only if it has some outside of what Lean takes for a comment or a string, and if each line
 * that could begin a command is a sentence. In doubt, the text stays as it is.
 */
export function isLatex(text: string): boolean {
	const code = tokensOf(text)
		.tokens.map((t) => (isCode(t) && t.kind !== 'string' ? t.text : ' '))
		.join('');
	if (/^\s*(?:--|\/-)/.test(text) || !(IS_LATEX.test(code) || hasDollars(code))) return false;
	const isPaper = /\\begin\{\w+\*?\}|\\documentclass/.test(code);
	const plain = text.replace(FORMULAS_THERE, () => FORMULA);
	// In a paper, braces belong to commands of LaTeX.
	const lines = (isPaper ? plain.replace(COMMANDS_THERE, '1').replaceAll('~', ' ') : plain).split(
		/\r\n?|\n/
	);
	const canBeCode = (at: number) =>
		isPaper ? isCodeInPaper(lines, at, isCommand) : !isSentence(lines, at, isCommand);
	// Nobody begins a line of LaTeX with a comment of Lean.
	if (isPaper && lines.some((l) => /^\s*(?:--(?:\s|$)|\/-)/.test(l))) return false;
	if (lines.some((l, i) => isCommand(l.trimStart()) && canBeCode(i))) return false;
	// Lean without a command: a part of a proof
	return isPaper || !/`\(|^[^\S\n]*(?:--\s|\/-|[|`])|:=/m.test(lines.join('\n'));
}

const MATH =
	/^(?:\$\$([\s\S]+?)\$\$|\\\[([\s\S]*?)\\\]|\$((?:\\[\s\S]|[^$\\])+)\$|\\\(([\s\S]*?)\\\))/;

/** A formula of an environment such as `align`, as it is written in Markdown */
const displayed = (tex: string) =>
	/&|\\\\/.test(tex) ? `$$\\begin{aligned}${tex}\\end{aligned}$$` : `$$${tex.trim()}$$`;

/** How text looks, in Markdown */
const inMarkdown = (command: string, text: string) =>
	command === 'textbf'
		? `**${text}**`
		: /^(?:emph|text(?:it|sl))$/.test(command)
			? `*${text}*`
			: text;

/** Text with formulas in it, without line structure. As a `comment`, it is Markdown, and its formulas stay LaTeX. */
function inline(source: string, reading: Reading, isComment = false): string {
	const reader = new Reader(source, reading);
	const rest = () => source.slice(reader.at);
	let out = '';
	while (!reader.isDone) {
		const start = reader.at;
		const c = reader.peek();
		const formulas = environmentAt(source, start, FORMULAS);
		const place = environmentAt(source, start, PLACES);
		const [math, ...inner] = MATH.exec(rest()) ?? [];
		if (formulas) {
			const tex = formulas.inner;
			out += ` ${isComment ? displayed(tex) : formula(tex, reading)} `;
			reader.at = formulas.to;
		} else if (place) {
			out += ` ${inline(place.inner, reading, isComment)} `;
			reader.at = place.to;
		} else if (math !== undefined) {
			const i = inner.findIndex((x) => x !== undefined);
			// The end of a proof that is written as text
			const isEnd =
				new RegExp(`^\\s*${BOX}\\s*$`).test(inner[i]) &&
				/(?:^|[.!?])\s*$/.test(out) &&
				/^\s*(?:\\\\|\\newline)?\s*$/.test(rest().slice(math.length));
			// The first two are on a line of their own.
			const sign = i < 2 ? '$$' : '$';
			const text = isComment
				? `${sign}${inner[i].trim()}${sign}`
				: isEnd
					? ''
					: formula(inner[i], reading);
			out += i < 2 ? ` ${text} ` : text;
			reader.at += math.length;
		} else if (c === '\\') {
			const name = reader.command();
			const command = name.replace(/\*$/, '');
			if (reading.kept.has(command)) out += source.slice(start, reader.skipArguments());
			else if (command === '\\') {
				reader.option();
				out += ' ';
			} else if (/^[,;:! \n]$/.test(name)) out += ' ';
			else if (/^[{}%&#_$]$/.test(name))
				out += isComment && /[#_$]/.test(name) ? `\\${name}` : name;
			else if (STYLES.has(command)) {
				const text = inline(reader.argument() ?? '', reading, isComment);
				out += isComment ? inMarkdown(command, text) : text;
			} else if (UNSEEN.has(command)) {
				reader.option();
				reader.argument();
			} else if (LOOKS.has(command)) out += ' ';
			else if (/^l?dots$/.test(command)) out += '...';
			else if (command === 'ensuremath' && /^\s*\{/.test(rest()))
				out += formula(reader.argument() ?? '', reading);
			else {
				if (/^\*\s*[{[]/.test(rest())) reader.at++;
				out += source.slice(start, reader.skipArguments());
			}
		} else if (c === '{' && reader.argument() !== undefined)
			out += inline(source.slice(start + 1, reader.at - 1), reading, isComment);
		else if (/^(``|'')/.test(rest())) {
			out += '"';
			reader.at += 2;
		} else {
			out += c === '~' ? ' ' : c;
			reader.at++;
		}
	}
	return out;
}

/** Lines of text, one for each paragraph. */
function paragraphs(source: string, reading: Reading, isComment = false): string[] {
	return source
		.split(/\n[ \t]*\n/)
		.map((part) =>
			inline(part, reading, isComment)
				.replace(/[ \t\n]+/g, ' ')
				.replace(/ ([.,;:?!])(?=\s|$)/g, '$1')
				.replace(/([([]) | (?=[)\]])/g, '$1')
				.trim()
		)
		.filter((line) => line !== '');
}

/** The body of a statement or a proof: paragraphs, and lists with a line for each item. */
function body(source: string, reading: Reading, isComment = false): string[] {
	const lines: string[] = [];
	let from = 0;
	const environment = /\\begin\{(\w+)\*?\}/g;
	for (let match = environment.exec(source); match; match = environment.exec(source)) {
		const [open, name] = match;
		const end = endOf(source, match.index + open.length, name);
		if (end === undefined) continue;
		const inner = source.slice(match.index + open.length, end.from);
		if (LISTS.has(name)) {
			lines.push(...paragraphs(source.slice(from, match.index), reading, isComment));
			const items = inner.replace(/^\s*\[[^\]]*\]/, '').split(/\\item(?![A-Za-z])/);
			for (const item of items.slice(1)) {
				const [, mark, text] = /^(?:\[([^\]]*)\])?([\s\S]*)$/.exec(item.trimStart())!;
				const [first = '', ...others] = body(text, reading, isComment);
				lines.push(
					`${mark === undefined ? '-' : inline(mark, reading)} ${first}`,
					...others.map((l) => `  ${l}`)
				);
			}
			from = environment.lastIndex = end.to;
		}
	}
	return [...lines, ...paragraphs(source.slice(from), reading, isComment)];
}

const BOX = String.raw`\\(?:Box|(?:black)?square)(?![A-Za-z])`;
/** What can come after the box at the end of a proof, and is nothing for a reader */
const REST = String.raw`(?:\s|\$|\\[)\]]|\}|\.|\\\\|\\newline|\\vspace\*?\{[^{}]*\}|\\end\{\w+\*?\})*$`;
/** A proof without the box at its end. Anywhere else, `\\Box` is a sign with a meaning, and also after another sign: `p \\to \\Box`. */
const withoutEnd = (proof: string) =>
	proof.replace(
		new RegExp(`(^|[\\s\\S])(\\s*)${BOX}(?=${REST})`),
		(box, before: string, space: string, at: number) =>
			/(?:\\(?!q?quad|hfill|qed|[,;:! ])(?:[A-Za-z]+|.)|[-+=<>,(|*^_])\s*$/.test(
				proof.slice(0, at) + before
			)
				? box
				: `${before}${space}\\qed`
	);

const indented = (lines: string[]) => lines.map((line) => `  ${line}`);

/** A title as Distill has it: words, without the signs that could end it. */
const titleOf = (option: string) =>
	inline(option, new Reading())
		.replace(/[^\p{L}\p{N}' -]/gu, ' ')
		.replace(/\s+/g, ' ')
		.trim();

/**
 * The text that LaTeX stands for. `isTaken` says which titles are in the document already, since a theorem without a name in
 * LaTeX needs one here.
 */
export function fromLatex(
	source: string,
	isTaken: (title: string) => boolean = () => false,
	isOutside = false
): string {
	// Nobody sees a comment on the page, and in Distill `%` is none. An empty line after it is one.
	const { text, own } = withNames(
		source.replace(/\r\n?/g, '\n').replace(/(?<!\\)%.*(\n(?!\s*\n))?/g, '')
	);
	// Which signs would become one is only known at the end. Then it is read once more, with some of them as they are.
	const first = new Reading(own);
	const read = converted(text, isTaken, isOutside, first);
	const kept = first.keptApart();
	return kept.size === 0
		? read
		: converted(text, isTaken, isOutside, new Reading(new Set([...own, ...kept])));
}

function converted(
	source: string,
	isTaken: (title: string) => boolean,
	isOutside: boolean,
	reading: Reading
): string {
	const text = source
		.replace(/^[\s\S]*?\\begin\{document\}/, '')
		.replace(/\\end\{document\}[\s\S]*$/, '');
	const titles = new Set<string>();
	const newTitle = (given: string | undefined, kind: string) => {
		const wanted = given === undefined ? '' : titleOf(given);
		const base = wanted || `untitled ${kind}`;
		for (let i = 1; ; i++) {
			const title = i === 1 ? base : `${base} ${i}`;
			if (titles.has(title) || isTaken(title)) continue;
			titles.add(title);
			return title;
		}
	};
	const blocks: string[] = [];
	const plain = (part: string) => {
		const heading = /\\((?:sub)*)(?:section|chapter|paragraph)\*?\s*\{([^{}]*)\}/g;
		const signOf = (subs: string) => (isOutside ? `${'#'.repeat(1 + subs.length / 3)} ` : '');
		const lines = body(
			part.replace(heading, (_, subs, title) => `\n\n${signOf(subs)}${title}\n\n`),
			reading,
			isOutside
		);
		const isItem = (line = '') => /^(?:- | )/.test(line);
		const text = lines.map((line, i) =>
			i === 0 ? line : (isOutside && !(isItem(line) && isItem(lines[i - 1])) ? '\n\n' : '\n') + line
		);
		if (lines.length > 0) blocks.push(text.join(''));
	};
	const environment = /\\begin\{(\w+)\*?\}/g;
	let from = 0;
	let hasStatement = false;
	for (let match = environment.exec(text); match; match = environment.exec(text)) {
		const [open, name] = match;
		const isStatement = THEOREMS.has(name) || DEFINITIONS.has(name);
		if (!isStatement && name !== 'proof' && name !== 'solution') continue;
		const end = endOf(text, match.index + open.length, name);
		if (end === undefined) continue;
		const between = text.slice(from, match.index);
		if (body(between, reading).length > 0) {
			plain(between);
			hasStatement = false;
		}
		const [, option, inner] = /^(?:\[([^\]]*)\])?([\s\S]*)$/.exec(
			text.slice(match.index + open.length, end.from).trimStart()
		)!;
		const lines = indented(body(isStatement ? inner : withoutEnd(inner), reading));
		if (isStatement) {
			const kind = DEFINITIONS.has(name) ? 'definition' : 'theorem';
			const keyword = kind === 'definition' ? 'distill def' : 'distill theorem';
			blocks.push([`${keyword} ${newTitle(option, kind)}`, ...lines].join('\n'));
			hasStatement = kind === 'theorem';
		} else if (hasStatement) {
			blocks.push(`${blocks.pop()}\nproof\n${lines.join('\n')}`);
			hasStatement = false;
		} else blocks.push(['proof', ...lines].join('\n'));
		from = environment.lastIndex = end.to;
	}
	plain(text.slice(from));
	return blocks.join('\n\n');
}

/**
 * Text that is pasted or dropped after `before`, the start of its line. Outside of the declarations (`isOutside`), text is Markdown, which has
 * formulas in LaTeX, too.
 */
export function pastedText(
	text: string,
	before: string,
	isTaken?: (title: string) => boolean,
	isOutside = false
): string {
	if (
		!isLatex(text) ||
		(isOutside && !/\\(?:begin|(?:sub)*section|chapter)\s*\*?\{|\\[([]/.test(text))
	)
		return text;
	const [indent] = /^\s*/.exec(before)!;
	return fromLatex(text, isTaken, isOutside).replace(/\n(?=.)/g, `\n${indent}`);
}
