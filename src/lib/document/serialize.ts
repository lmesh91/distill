import {
	commentAt,
	endOfOpenComment,
	linesInsideBlocks,
	textOfComment,
	writeComment
} from './comments.ts';
import { COMMAND_WORDS } from '../lean/commandWords.ts';
import { headerOf } from '../lean/header.ts';
import { hasLeanSign, isSentence } from '../lean/sentence.ts';
import { textInString, tokensOf } from '../lean/tokens.ts';
import { CodeEnd, codeOf } from './codeEnd.ts';
import { goesOnFrom, type Joined } from './pieces.ts';
import {
	anyAuthoredStep,
	leadingWhitespace,
	makeBlockId,
	walkAuthoredSteps,
	type BlockDocument,
	type DeclBlock,
	type DocBlock,
	type LineOrigin,
	type ProseBlock,
	type StepLanguage,
	type StepNode
} from './types.ts';

/** The source of a block of prose */
export const sourceOfProse = (block: ProseBlock): string[] =>
	block.rawLeanLines ?? writeComment(block.lines);

/** What a command can start with. A document can have more of them, which Lean says (`BlockDocument.commandWords`). */
const KNOWN_WORDS: ReadonlySet<string> = new Set(COMMAND_WORDS);
const DECL_START_WORDS = new Set([
	'distill',
	'theorem',
	'lemma',
	'example',
	'def',
	'phrase',
	'inductive',
	'structure',
	'axiom',
	'abbrev',
	'class',
	'instance',
	'opaque',
	'protected',
	'noncomputable',
	'scoped',
	'local',
	'partial',
	'unsafe'
]);

/**
 * The word that a line starts with. It ends where Lean ends it, so also before a comment, a string or a bracket: `#guard/- why -/ 1 = 1`. A hyphen
 * is a part of it, since "open-ended" is no `open`.
 */
function firstWord(line: string): string {
	let word = '';
	const { tokens } = tokensOf(line);
	for (const [i, { kind, text }] of tokens.entries()) {
		// `/-- … -/` starts a command.
		if (i === 0 && kind === 'doc') return '/--';
		if (!['name', 'number', 'sign'].includes(kind) || /^[:([{⦃⟨«|]/.test(text)) break;
		if (text === '.' && tokens[i + 1]?.text === '{') break;
		word += text;
	}
	return word;
}

/**
 * Whether the header of a definition is written like Lean (`distill def Even (n : ℤ)` with its value
 * after `:=`), and not in sentences. `binders` is what comes after the title in its first line.
 */
export function codeDefinition(header: string[]): { binders: string } | null {
	const lines = header.map((l) => l.trim());
	const isCode =
		/^(?:distill )?(?:inductive|structure)\b/.test(lines[0] ?? '') ||
		lines.some((l) => l.includes(':=') || l.startsWith('|'));
	if (!isCode) return null;
	const at = (lines[0] ?? '').search(/\s(?:[([{:]|where\b)/);
	return { binders: at < 0 ? '' : lines[0].slice(at + 1) };
}

/** The title in an English header: "upper bound" in `distill def upper bound`. */
export function writtenTitle(header: string[]): string {
	const title = /^\s*distill\s+\S+\s+(.*)$/.exec(header[0] ?? '')?.[1] ?? '';
	const binders = codeDefinition(header)?.binders ?? '';
	return title.slice(0, title.length - binders.length).trim();
}

/** `distill def ` in `distill def upper bound`. */
export const headerKeywords = (line: string): string => /^distill \S+ ?/.exec(line)?.[0] ?? '';

/** What a line of an English declaration is. */
export interface EnglishLine {
	part: 'header' | 'statement' | 'proof' | 'step';
	role: string;
	/** Where its header is. */
	start: number;
}

const ENGLISH_ROLES: Record<string, string> = {
	theorem: 'theorem',
	lemma: 'lemma',
	example: 'example',
	def: 'definition',
	phrase: 'definition',
	inductive: 'inductive',
	structure: 'structure',
	instance: 'instance'
};

/** The parts of the English declarations in `lines`, for as long as Lean cannot read them. */
export function frameEnglish(lines: string[]): (EnglishLine | null)[] {
	let open: EnglishLine | null = null;
	return lines.map((line, start) => {
		const [distill, keyword, ...rest] = line.trimEnd().split(/\s+/);
		if (!line.trim()) return null;
		if (distill === 'distill') {
			// `distill phrase "…" := …` is a command, and has no sentences.
			const role = keyword === 'phrase' && rest.length ? undefined : ENGLISH_ROLES[keyword];
			open = role ? { part: 'statement', role, start } : null;
			return open && { ...open, part: 'header' };
		}
		if (open && line.trim() === 'proof') {
			open = { ...open, part: 'step' };
			return { ...open, part: 'proof' };
		}
		if (leadingWhitespace(line).length === 0) open = null;
		return open;
	});
}

/** Whether a line starts a command. `words` are what Lean says that a command can start with. */
function startsCommand(line: string, words: ReadonlySet<string>): boolean {
	const isKnown = (word: string) => KNOWN_WORDS.has(word) || words.has(word);
	const start = line.trimStart();
	// No text looks like these, so they are commands wherever they stand. Lean needs no space after them: `#check@id`, `#eval"a"`.
	if (start.startsWith('@[')) return true;
	if (/^#\p{L}/u.test(start))
		for (let end = 2; end <= start.length && !/\s/.test(start[end - 1]); end++)
			if (isKnown(start.slice(0, end)) && !/^[\p{L}\p{N}_]/u.test(start.slice(end))) return true;
	const word = firstWord(line);
	if (KNOWN_WORDS.has(word)) return true;
	if (/^[\p{L}#]/u.test(word)) return words.has(word);
	// A sign such as `§` needs no space after it. These here mean something in text, too.
	return [...words].some((w) => !/^[\p{L}#$?/|]/u.test(w) && line.startsWith(w));
}

/** `macro "…"`, also behind `@[…]` or `open … in` */
const DEFINES_WORD =
	/^\s*(?:(?:@\[[^\]]*\]|(?:open|set_option|variable|include|omit)\s(?:(?!\sin\s).)*\sin\s)\s*)*(?:(?:scoped|local)\s+)?(?:syntax|macro|elab)(?![\p{L}\p{N}_])/u;

/** What `syntax "conjecture " …` in these lines makes a command, before Lean has said so */
function wordsDefinedIn(lines: string[]): string[] {
	return lines.flatMap((line, i) => {
		if (!DEFINES_WORD.test(line)) return [];
		// It ends where something begins at the margin below an empty line.
		const end = lines.findIndex((l, k) => k > i + 1 && lines[k - 1].trim() === '' && /^\S/.test(l));
		// Read by itself, since a quotation mark in a sentence above it would be the start of a string for Lean.
		const command = lines.slice(i, end < 0 ? undefined : end).join('\n');
		const first = tokensOf(command).tokens.find((t) => t.kind === 'string');
		const [word] = (first ? textInString(first) : '').trim().split(/\s/);
		return word ? [word] : [];
	});
}

/** What a command of this document can start with, as far as Lean has said it, and as the code that Lean has not seen yet says it */
export const commandWordsOf = (doc: BlockDocument): string[] => [
	...(doc.commandWords ?? []),
	...doc.blocks.flatMap((b) => (b.kind === 'prelude' ? wordsDefinedIn(b.rawLines) : []))
];

/** Whether a line can start a comment of Lean. `---` is a line across the page in Markdown. */
const startsComment = (line: string): boolean =>
	/^\s*\/-/.test(line) || (line.startsWith('--') && !/^-{3,}\s*$/.test(line));

/** A word that a library could have made a command: `alias`, `#find`, `run_all`. Text begins with a capital letter, or a sign. */
const COULD_BE_COMMAND = /^(?:#\p{L}|[\p{Ll}_])/u;

/** Words that start a line of a file, and no command. A sentence goes on with them, too. */
const GOES_ON_TEXT: ReadonlySet<string> = new Set(['in', 'where', 'proof']);

interface Cutting {
	/** Which lines can be new words: `true` for all of them */
	isNewWords?: boolean | boolean[];
	typedIn?: (LineOrigin | undefined)[];
	/** See `BlockDocument.commandWords`. */
	commandWords?: readonly string[];
	/** The end of the code above */
	above?: CodeEnd;
	/** See `mayHaveOtherWords`. */
	hasOtherWords?: boolean;
}

/**
 * Whether the document can have commands that nobody here knows yet: it imports a library, and Lean has not said what that brings. What is pasted
 * stays code then where it could be such a command. As text, it would be gone, and whether it is must not depend on how fast Lean answers.
 */
export const mayHaveOtherWords = (doc: BlockDocument, pasted: string[]): boolean =>
	doc.commandWords === undefined &&
	[pasted, sourceLines(doc).map((l) => l.text)].some((lines) =>
		headerOf(lines.join('\n')).imports.some((name) => !name.startsWith('Distill'))
	);

/**
 * Partition a Lean/Distill source file into top-level `DocBlock`s (theorems, prose, preamble, code).
 * `typedIn` says which view each line was typed in.
 *
 * Comments are prose, and so are words that are new in Document view. Nothing else is. What an author wrote in a file can be a command that Distill
 * does not know, and as prose it would be gone. And a line can go on with the code above it, so words can only start where that has ended: see `CodeEnd`.
 */
export function parseTopLevelBlocks(
	lines: string[],
	{
		isNewWords = false,
		typedIn = [],
		commandWords = [],
		above = new CodeEnd(),
		hasOtherWords = false
	}: Cutting = {}
): DocBlock[] {
	const blocks: DocBlock[] = [];
	let preludeBuf: string[] = [];
	// The lines before `i` that are not in a block yet are the ones in `preludeBuf`.
	const flushPrelude = () => {
		if (preludeBuf.length === 0) return;
		const views = origins.slice(i - preludeBuf.length, i);
		blocks.push({
			id: makeBlockId('pre'),
			kind: 'prelude',
			rawLines: preludeBuf,
			...(views.some(Boolean) && { typedIn: views })
		});
		preludeBuf = [];
	};
	const pushProse = (prose: Pick<ProseBlock, 'lines' | 'rawLeanLines'>) => {
		flushPrelude();
		blocks.push({ id: makeBlockId('prose'), kind: 'prose', ...prose });
	};

	const words = new Set([...commandWords, ...wordsDefinedIn(lines)]);
	const origins = [...typedIn];
	/** Whether somebody types here, and has not pasted something */
	const isTyping = Array.isArray(isNewWords)
		? isNewWords.filter(Boolean).length === 1
		: isNewWords && lines.length === 1;
	const canBeWords = (ln: number): boolean =>
		isNewWords === true ? true : Boolean(isNewWords && isNewWords[ln]);
	// What is in a block of code of new words is no code of this file.
	const newLines = isNewWords ? lines.map((l, ln) => (canBeWords(ln) ? l : '')) : [];
	const inBlock = linesInsideBlocks(newLines).map((is, ln) => is && canBeWords(ln));
	const english = frameEnglish(lines);
	const areWords = (ln: number, isBelowText = false): boolean =>
		canBeWords(ln) &&
		lines[ln].trim() !== '' &&
		!startsComment(lines[ln]) &&
		!startsCommand(lines[ln], words) &&
		!startsMovedIn(ln) &&
		(isTyping || isBelowText || !hasOtherWords || !COULD_BE_COMMAND.test(lines[ln]));
	const isCommand = (line: string) =>
		!GOES_ON_TEXT.has(firstWord(line)) && startsCommand(line, words);
	let isBelowWords = false;
	/**
	 * Lean does not mind where a command stands, so one that is moved in is code, too. A word that nobody knows yet needs more than itself, since most
	 * lines begin with one.
	 */
	const startsMovedIn = (ln: number): boolean => {
		if (!/^\s/.test(lines[ln])) return false;
		const line = lines[ln].trimStart();
		if (isCommand(line)) return !isSentence(lines, ln, isCommand);
		if (!hasOtherWords || !COULD_BE_COMMAND.test(line)) return false;
		return !isBelowWords || line.split(/\s+/).length < 3 || hasLeanSign(lines, ln);
	};
	/** Whether a line goes on with the words above it. */
	const goesOn = (ln: number): boolean => inBlock[ln] || areWords(ln, true);
	let i = 0;
	while (i < lines.length) {
		// Under text, a line that is moved in goes on with it. Anywhere else, it is a part of some code.
		const canStart = above.canBeText(lines[i]);
		// One more line of a comment that somebody writes as Lean has it
		const isBegun =
			lines[i] === '-' && origins[i - 1] === 'signs' && lines[i - 1]?.startsWith('--');
		if (canStart && areWords(i) && !isBegun) {
			let end = i + 1;
			while (end < lines.length && goesOn(end)) end++;
			pushProse({ lines: lines.slice(i, end) });
			above.passText();
			isBelowWords = true;
			i = end;
			continue;
		}
		// In a string of several lines, `--` is no comment.
		if (startsComment(lines[i]) && !above.isInside) {
			const comment = commentAt(lines, i);
			// Text that somebody is typing is no part of the comment above it, and neither is a comment that somebody writes there.
			const stateOf = (ln: number) =>
				origins[ln] === 'signs' || (isTyping && canBeWords(ln)) ? 'signs' : origins[ln] === 'words';
			const isTyped = stateOf(i) === true;
			let end = comment?.end ?? endOfOpenComment(lines, i);
			if (comment?.form === 'line')
				end = lines.findIndex((_, k) => k > i && (k === end || stateOf(k) !== stateOf(i)));
			if (end < 0) end = lines.length;
			const raw = lines.slice(i, end);
			// Nothing would be shown of a comment without words.
			const text = comment && textOfComment(raw);
			for (let k = i; isTyping && k < end; k++) if (canBeWords(k)) origins[k] = 'signs';
			isBelowWords = false;
			const isWrittenByHand = origins.slice(i, end).includes('signs');
			if (text && !isWrittenByHand) {
				pushProse(isTyped ? { lines: text } : { lines: text, rawLeanLines: raw });
				// What is pasted is code with comments in it. A heading that was here already is text.
				if (canBeWords(i)) above.passComment();
				else above.passProse(text);
			} else {
				preludeBuf.push(...raw);
				if (comment) above.passComment();
				else for (const line of raw) above.pass(line, false);
			}
			i = end;
			continue;
		}
		passLine(above, lines[i], english[i], words);
		if (lines[i].trim() !== '') isBelowWords = false;
		preludeBuf.push(lines[i]);
		i++;
	}

	flushPrelude();
	return blocks;
}

/** The end of the code in these blocks, for a line below them */
export function endOf(blocks: DocBlock[], commandWords: readonly string[] = []): CodeEnd {
	const end = new CodeEnd();
	const words = new Set(commandWords);
	// Where a declaration starts, everything above it has ended.
	const last = blocks.findLastIndex((b) => b.kind === 'declaration');
	for (const block of blocks.slice(Math.max(0, last))) {
		if (block.kind === 'prose') {
			end.passProse(block.lines);
			continue;
		}
		const lines = linesOfBlock(block).map((l) => l.text);
		const english = frameEnglish(lines);
		lines.forEach((line, i) => passLine(end, line, english[i], words));
	}
	return end;
}

const passLine = (
	end: CodeEnd,
	line: string,
	english: EnglishLine | null,
	words: ReadonlySet<string>
) =>
	english
		? end.passEnglish(['proof', 'step'].includes(english.part))
		: end.pass(line, startsCommand(line, words));

/** Return `true` if `open Distill.English` is already active in the file's top-level lines. */
export const hasActiveDistillEnglishOpen = (lines: string[]): boolean =>
	codeOf(lines).some((l) => /^open\s/.test(l) && l.split(/\s+/).includes('Distill.English'));

const ENGLISH = 'Distill.English';

/** Whether `word` is `Distill.English` with a part missing or changed, as while somebody types it. */
function isAlmostEnglish(word: string): boolean {
	if (word.length >= 'Distill.'.length && ENGLISH.startsWith(word)) return true;
	const shorter = Math.min(word.length, ENGLISH.length);
	let start = 0;
	while (start < shorter && word[start] === ENGLISH[start]) start++;
	let end = 0;
	while (end < shorter - start && word.at(-1 - end) === ENGLISH.at(-1 - end)) end++;
	return start + end >= 11;
}

/**
 * Whether the author has a line of their own for what the document opens, even if it is not right at the
 * moment. While somebody edits it, no second one is added. `open Distill.Set` is not such a line.
 */
const hasOwnOpen = (lines: string[]): boolean =>
	codeOf(lines).some((l) => {
		const words = l.split(/\s+/);
		if (words[0] === 'import') return false;
		const last = words[words.length - 1];
		const isBegun = words[0] === 'open' && words.indexOf('Distill') < words.length - 1;
		return (
			words.some(isAlmostEnglish) ||
			(isBegun && words.includes('Distill') && last.length > 0 && ENGLISH.startsWith(last))
		);
	});

/** The same for `import Distill`. */
const hasOwnImport = (lines: string[]): boolean =>
	codeOf(lines).some((t) => {
		return (
			('import Distill'.startsWith(t) && t.length > 7) ||
			(t.endsWith(' Distill') && !t.startsWith('open '))
		);
	});

/** One line of the source, with what the document knows about it. */
export interface SourceLine {
	text: string;
	/** The view that shows the line as written. */
	language?: StepLanguage;
	/** The authored step that the line belongs to, and its place in the step's own lines. */
	step?: StepNode;
	offset: number;
	/** The document adds this line. No block has it. */
	isAdded?: boolean;
	/** See `LineOrigin`. */
	origin?: LineOrigin;
	/** It goes on in the line above, if that still ends as it did. */
	joined?: Joined;
}

export function linesOfBlock(block: DocBlock): SourceLine[] {
	const lines = ownLinesOf(block);
	if (block.joined && lines[0]) lines[0].joined = block.joined;
	return lines;
}

const languageOf = (origin?: LineOrigin): StepLanguage | undefined =>
	origin === 'words' || origin === 'signs' ? 'english' : origin;

function ownLinesOf(block: DocBlock): SourceLine[] {
	if (block.kind === 'prelude')
		return block.rawLines.map((text, offset) => ({
			text,
			language: languageOf(block.typedIn?.[offset]),
			origin: block.typedIn?.[offset],
			offset
		}));
	if (block.kind === 'remark') return block.rawLines.map((text, offset) => ({ text, offset }));
	if (block.kind === 'prose')
		return sourceOfProse(block).map((text, offset) => ({
			text,
			offset,
			...(!block.rawLeanLines && { origin: 'words' as const })
		}));
	const out: SourceLine[] = [
		...(block.preface ?? []).map((text) => ({ text, language: block.headerLanguage, offset: 0 })),
		...block.rawHeaderLines.map((text, offset) => ({
			text,
			language: block.headerLanguage,
			offset
		}))
	];
	walkAuthoredSteps(block.steps, (step) => {
		step.rawLines.forEach((text, offset) =>
			out.push({
				text,
				language: step.language,
				step,
				offset,
				...(offset === 0 && step.joined && { joined: step.joined })
			})
		);
	});
	return out;
}

const generatedLines = (...texts: string[]): SourceLine[] =>
	texts.map((text) => ({ text, offset: 0, isAdded: true }));

/** Whether one of these lines starts a declaration in English, and does not stand in a string or a comment. */
function hasEnglish(lines: SourceLine[]): boolean {
	const starts = (line: string) =>
		line.trim().startsWith('distill ') &&
		DECL_START_WORDS.has(firstWord(line.trim().slice(8).trimStart()));
	if (!lines.some((l) => starts(l.text))) return false;
	const end = new CodeEnd();
	return lines.some(({ text }) => {
		if (!end.isInside && starts(text)) return true;
		end.pass(text, startsCommand(text, new Set()));
		return false;
	});
}

/** Add what a document in English starts with. Everything that is imported has to come before the first command. */
function addOpening(
	lines: SourceLine[],
	{ needsImport, needsOpen }: { needsImport: boolean; needsOpen: boolean }
): void {
	const { start, end, imports, hasRoom } = headerOf(lines.map((l) => l.text).join('\n'));
	// Lean says what is missing, and a line in the wrong place would only hide that.
	if (!hasRoom) return;
	const open = needsOpen ? ['open Distill Distill.English'] : [];
	if (imports.length > 0) {
		lines.splice(end, 0, ...generatedLines(...open));
		if (needsImport) lines.splice(start, 0, ...generatedLines('import Distill'));
	} else if (needsImport) lines.splice(start, 0, ...generatedLines('import Distill', ...open, ''));
}

/** The source of a document, line by line. */
export function sourceLines(doc: BlockDocument): SourceLine[] {
	const textOf = (ls: SourceLine[]) => ls.map((l) => l.text);
	const importsOf = (ls: SourceLine[]) => headerOf(textOf(ls).join('\n')).imports;
	const hasDistill = (ls: SourceLine[]) => importsOf(ls).some((name) => name.startsWith('Distill'));
	if (!doc.structuredFromLean) {
		const out = doc.blocks.flatMap(linesOfBlock);
		if (hasEnglish(out)) {
			const hasOpen = hasActiveDistillEnglishOpen(textOf(out)) || hasOwnOpen(textOf(out));
			addOpening(out, {
				needsImport: !hasDistill(out) && !hasOwnImport(textOf(out)),
				// Lean has not said what a library of the author's brings.
				needsOpen: !hasOpen && (hasDistill(out) || !hasOwnImport(textOf(out)))
			});
		}
		return out;
	}

	const decls = doc.blocks.filter((b): b is DeclBlock => b.kind === 'declaration');
	// Lean has not read this one yet, and cannot without the lines.
	const isNew = doc.blocks.some((b) => b.kind === 'prelude' && hasEnglish(linesOfBlock(b)));
	const needsOpen =
		isNew ||
		decls.some(
			(d) =>
				d.headerLanguage === 'english' || anyAuthoredStep(d.steps, (s) => s.language === 'english')
		);
	const firstDeclIdx = doc.blocks.findIndex((b) => b.kind === 'declaration');
	const out = (firstDeclIdx >= 0 ? doc.blocks.slice(0, firstDeclIdx) : doc.blocks).flatMap(
		linesOfBlock
	);

	if (needsOpen && !hasActiveDistillEnglishOpen(textOf(out)) && !hasOwnOpen(textOf(out))) {
		// Inside of a string or a comment, the same words are the author's text.
		const code = codeOf(textOf(out));
		const openIdx = out.findIndex(
			(l, i) => code[i] === 'open Distill' && l.text.trim() === 'open Distill'
		);
		if (openIdx >= 0)
			out[openIdx] = {
				...out[openIdx],
				text: `${leadingWhitespace(out[openIdx].text)}open Distill Distill.English`
			};
		else {
			const hasImports = importsOf(out).length > 0;
			const isEmpty = out.length === 0 && decls.length === 0;
			const needsImport = (isNew || !hasImports) && !hasDistill(out) && !hasOwnImport(textOf(out));
			if (hasImports || (!isEmpty && needsImport))
				addOpening(out, { needsImport, needsOpen: true });
		}
	}
	if (firstDeclIdx >= 0) out.push(...doc.blocks.slice(firstDeclIdx).flatMap(linesOfBlock));
	return out;
}

/** Serialize a `BlockDocument` back to canonical Lean/Distill source text without mutating stored steps. */
export const serializeBlocks = (doc: BlockDocument): string => {
	let out = '';
	sourceLines(doc).forEach((l, i, all) => {
		out += (i === 0 || goesOnFrom(l.joined, all[i - 1].text) ? '' : '\n') + l.text;
	});
	return out;
};

export interface StepLineSpan {
	start: number;
	ownEnd: number;
	end: number;
}

export interface BlockLineSpan {
	start: number;
	end: number;
	headerStart?: number;
	headerEnd?: number;
	stepSpanById?: Map<string, StepLineSpan>;
}

/**
 * The line of the source that a piece is on, by its number among the pieces of the blocks. The document can
 * add lines above them, such as `open Distill.English`, and Lean counts those too. The number after the last
 * piece gives the line below it.
 */
export function placesInSource(doc: BlockDocument): (piece: number) => number {
	const places: number[] = [];
	let line = -1;
	sourceLines(doc).forEach((l, i, all) => {
		if (i === 0 || !goesOnFrom(l.joined, all[i - 1].text)) line++;
		if (!l.isAdded) places.push(line);
	});
	return (piece) => places[piece] ?? line + 1 + (piece - places.length);
}

/** Compute 0-based `[start, end)` line spans for every block and recursive step in serialized order. */
export function computeBlockLineSpans(doc: BlockDocument): BlockLineSpan[] {
	const spans: BlockLineSpan[] = [];
	const at = placesInSource(doc);
	/** The line below the pieces `[from, to)`. */
	const below = (from: number, to: number) => (to > from ? at(to - 1) + 1 : at(from));
	let cursor = 0;
	for (const b of doc.blocks) {
		const start = cursor;
		if (b.kind !== 'declaration') {
			cursor += linesOfBlock(b).length;
			spans.push({ start: at(start), end: below(start, cursor) });
		} else {
			cursor += b.preface?.length ?? 0;
			const headerStart = cursor;
			cursor += b.rawHeaderLines.length;
			const headerEnd = cursor;
			const stepSpanById = new Map<string, StepLineSpan>();
			const walkSpan = (nodes: StepNode[]) => {
				for (const st of nodes) {
					if (st.origin !== 'authored') continue;
					const ss = cursor;
					cursor += st.rawLines.length;
					const ownEnd = cursor;
					walkSpan(st.children);
					stepSpanById.set(st.id, {
						start: at(ss),
						ownEnd: below(ss, ownEnd),
						end: below(ss, cursor)
					});
				}
			};
			walkSpan(b.steps);
			spans.push({
				start: at(start),
				end: below(start, cursor),
				headerStart: at(headerStart),
				headerEnd: below(headerStart, headerEnd),
				stepSpanById
			});
		}
	}
	return spans;
}

export interface FallbackDeclFrame {
	startLine: number;
	headerEnd: number;
	endLine: number;
	stepStartLines: number[];
}

function advanceBlockComment(lines: string[], idx: number): number {
	let depth = 0;
	let i = idx;
	while (i < lines.length) {
		const s = lines[i];
		for (let k = 0; k < s.length - 1; k++) {
			if (s[k] === '/' && s[k + 1] === '-') {
				depth++;
				k++;
			} else if (s[k] === '-' && s[k + 1] === '/') {
				depth--;
				k++;
				if (depth <= 0) return i + 1;
			}
		}
		i++;
	}
	return i;
}

/**
 * Offline/pre-inspection fallback declaration & step framer.
 * Lean `Distill.inspect` spans are authoritative once inspection arrives;
 * this fallback is wired into `parseTopLevelBlocks` and verified against Lean
 * framing across all 16 suites by `framingConformance.test.ts`.
 */
export function frameFallbackDecls(lines: string[]): FallbackDeclFrame[] {
	const out: FallbackDeclFrame[] = [];
	let i = 0;
	while (i < lines.length) {
		const raw = lines[i];
		const t = raw.trim();
		if (t.startsWith('/-!') || (t.startsWith('/-') && !t.startsWith('/--'))) {
			i = advanceBlockComment(lines, i);
			continue;
		}
		if (leadingWhitespace(raw).length > 0 || !t || t.startsWith('--')) {
			i++;
			continue;
		}
		const startLine = i;
		let j = i;
		while (j < lines.length) {
			const jt = lines[j].trim();
			if (jt.startsWith('/--')) {
				j = advanceBlockComment(lines, j);
			} else if (jt.startsWith('@[')) {
				let d = 0;
				while (j < lines.length) {
					for (const ch of lines[j]) {
						if (ch === '[') d++;
						else if (ch === ']') d--;
					}
					j++;
					if (d <= 0) break;
				}
			} else {
				break;
			}
		}
		if (j >= lines.length || !DECL_START_WORDS.has(firstWord(lines[j].trim()))) {
			i = Math.max(i + 1, j);
			continue;
		}
		const declLine = j;
		const isDistill = firstWord(lines[declLine].trim()) === 'distill';
		let endLine = declLine;
		let headerEnd = declLine;
		let inBody = false;
		let compoundIndent = -1;
		const stepStartLines: number[] = [];
		while (j < lines.length) {
			const ln = lines[j];
			const lt = ln.trim();
			const indent = leadingWhitespace(ln).length;
			const isTopNew =
				j > declLine &&
				lt.length > 0 &&
				indent === 0 &&
				!/^proof(\s|$|--)/.test(lt) &&
				!lt.startsWith('|') &&
				!lt.startsWith('where') &&
				!lt.startsWith('deriving');
			if (isTopNew) break;
			if (inBody && lt.startsWith('/-')) {
				j = advanceBlockComment(lines, j);
				continue;
			}
			if (lt.length > 0) {
				if (!lt.startsWith('--')) endLine = j;
				if (!inBody) {
					const codePart = lt.split('--')[0].trimEnd();
					if (
						(isDistill && /^proof(\s|$)/.test(codePart)) ||
						(!isDistill && /(^|\s):=\s*by(\s|$)/.test(codePart))
					) {
						headerEnd = j;
						inBody = true;
					} else {
						headerEnd = j;
					}
				} else if (!lt.startsWith('--') && lt !== '·') {
					if (!isDistill) {
						const stripped = lt.startsWith('· ') ? lt.slice(2).trimStart() : lt;
						const effIndent = lt.startsWith('· ') ? indent + 2 : indent;
						if (compoundIndent >= 0) {
							const isArm = stripped.startsWith('|') || stripped.startsWith('_');
							if (
								!lt.startsWith('· ') &&
								(effIndent > compoundIndent || (effIndent === compoundIndent && isArm))
							) {
								j++;
								continue;
							}
							compoundIndent = -1;
						}
						stepStartLines.push(j);
						const opensSubBlock =
							/^(case|show)\b/.test(stripped) || /(^|\s)by(\s|$)/.test(stripped);
						if (!opensSubBlock) compoundIndent = effIndent;
					} else {
						stepStartLines.push(j);
					}
				}
			}
			j++;
		}
		out.push({ startLine, headerEnd, endLine, stepStartLines });
		i = j;
	}
	return out;
}
