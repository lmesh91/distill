import {
	commentAt,
	isPlainText,
	linesInsideBlocks,
	textOfComment,
	writeComment
} from './comments.ts';
import { goesOnFrom, type Joined } from './pieces.ts';
import {
	anyAuthoredStep,
	leadingWhitespace,
	makeBlockId,
	walkAuthoredSteps,
	type BlockDocument,
	type DeclBlock,
	type DocBlock,
	type ProseBlock,
	type StepLanguage,
	type StepNode
} from './types.ts';

/** The source of a block of prose */
export const sourceOfProse = (block: ProseBlock): string[] =>
	block.rawLeanLines ?? writeComment(block.lines);

/** What a command can start with, for as long as Lean has not said it (`BlockDocument.commandWords`) */
const LEAN_TOP_LEVEL_WORDS = new Set([
	'import',
	'open',
	'namespace',
	'end',
	'section',
	'variable',
	'universe',
	'set_option',
	'attribute',
	'theorem',
	'lemma',
	'example',
	'def',
	'noncomputable',
	'protected',
	'abbrev',
	'inductive',
	'structure',
	'class',
	'instance',
	'axiom',
	'opaque',
	'syntax',
	'macro',
	'elab',
	'infix',
	'infixl',
	'infixr',
	'prefix',
	'postfix',
	'notation',
	'scoped',
	'local',
	'distill',
	'proof',
	'where',
	'deriving',
	'#check',
	'#eval',
	'#print',
	'#reduce'
]);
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

function firstWord(trimmed: string): string {
	let i = 0;
	while (
		i < trimmed.length &&
		trimmed[i] !== ' ' &&
		trimmed[i] !== '\t' &&
		trimmed[i] !== ':' &&
		trimmed[i] !== '(' &&
		trimmed[i] !== '{' &&
		trimmed[i] !== '['
	)
		i++;
	return trimmed.slice(0, i);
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
	return isCode ? { binders: /\s((?:[([{:]|where\b).*)$/.exec(lines[0])?.[1] ?? '' } : null;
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

/** Whether a line starts a command or goes on with one. `words` are what Lean says that a command can start with. */
function isCommandLine(line: string, words: ReadonlySet<string>): boolean {
	const t = line.trim();
	const isRowOfTable = t.length > 1 && t.endsWith('|');
	if (!t || t.startsWith('@[') || (t.startsWith('|') && !isRowOfTable)) return true;
	if (leadingWhitespace(line) !== '') return true;
	const word = firstWord(t);
	return LEAN_TOP_LEVEL_WORDS.has(word) || (/^[\p{L}#]/u.test(word) && words.has(word));
}

/** Whether a line can start a comment of Lean. `---` is a line across the page in Markdown. */
const startsComment = (line: string): boolean =>
	/^\s*\/-/.test(line) || (line.startsWith('--') && !/^-{3,}\s*$/.test(line));

/**
 * Partition a Lean/Distill source file into top-level `DocBlock`s (theorems, prose, preamble, code).
 * `typedIn` says which view each line was typed in.
 *
 * Comments are prose, and so are words that are new in Document view: `isNewWords` says which lines can be that. Nothing else is. What an
 * author wrote in a file can be a command that Distill does not know, and as prose it would be gone.
 */
export function parseTopLevelBlocks(
	lines: string[],
	isNewWords: boolean | boolean[] = false,
	typedIn: (StepLanguage | undefined)[] = [],
	commandWords: readonly string[] = []
): DocBlock[] {
	const blocks: DocBlock[] = [];
	let preludeBuf: string[] = [];
	// The lines before `i` that are not in a block yet are the ones in `preludeBuf`.
	const flushPrelude = () => {
		if (preludeBuf.length === 0) return;
		const views = typedIn.slice(i - preludeBuf.length, i);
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

	const words = new Set(commandWords);
	const canBeWords = (ln: number): boolean =>
		isNewWords === true ? true : Boolean(isNewWords && isNewWords[ln]);
	// What is in a block of code of new words is no code of this file.
	const newLines = isNewWords ? lines.map((l, ln) => (canBeWords(ln) ? l : '')) : [];
	const inBlock = linesInsideBlocks(newLines).map((is, ln) => is && canBeWords(ln));
	const declRanges = isNewWords
		? frameFallbackDecls(lines.map((l, ln) => (inBlock[ln] ? '' : l)))
		: [];
	const isInFallbackDecl = (ln: number): boolean =>
		declRanges.some((r) => ln >= r.startLine && ln <= r.endLine);
	const areWords = (ln: number): boolean =>
		canBeWords(ln) &&
		!isInFallbackDecl(ln) &&
		!startsComment(lines[ln]) &&
		!isCommandLine(lines[ln], words);
	/** Whether a line goes on with the words above it. */
	const goesOn = (ln: number): boolean =>
		inBlock[ln] ||
		areWords(ln) ||
		(canBeWords(ln) && lines[ln].trim() !== '' && /^\s/.test(lines[ln]));
	let i = 0;
	while (i < lines.length) {
		if (areWords(i)) {
			let end = i + 1;
			while (end < lines.length && goesOn(end)) end++;
			pushProse({ lines: lines.slice(i, end) });
			i = end;
			continue;
		}
		const comment = isInFallbackDecl(i) ? null : commentAt(lines, i);
		const raw = comment && lines.slice(i, comment.end);
		// Nothing would be shown of a comment without words.
		const text = raw && textOfComment(raw);
		if (text) {
			pushProse({ lines: text, rawLeanLines: raw });
			i = comment.end;
			continue;
		}
		if (/^\s*\/-/.test(lines[i]) && !comment) {
			// Nothing in it is a command, or a comment of its own.
			do preludeBuf.push(lines[i]);
			while (!lines[i++].includes('-/') && i < lines.length);
			continue;
		}
		preludeBuf.push(lines[i]);
		i++;
	}

	flushPrelude();
	return joinNewWords(blocks);
}

/** New plain text right under a comment of `-- …` goes on with it. What is written there stays as it is. */
export function joinNewWords(blocks: DocBlock[]): DocBlock[] {
	const out: DocBlock[] = [];
	for (const block of blocks) {
		const above = out.at(-1);
		const goesOn =
			above?.kind === 'prose' &&
			block.kind === 'prose' &&
			!block.rawLeanLines &&
			!block.joined &&
			sourceOfProse(above)[0].startsWith('--') &&
			isPlainText(block.lines);
		if (goesOn)
			out[out.length - 1] = {
				...above,
				lines: [...above.lines, ...block.lines],
				rawLeanLines: [...sourceOfProse(above), ...sourceOfProse(block)]
			};
		else out.push(block);
	}
	return out;
}

/** Return `true` if `open Distill.English` is already active in the file's top-level lines. */
export function hasActiveDistillEnglishOpen(lines: string[]): boolean {
	let inBlock = false;
	for (const raw of lines) {
		let line = raw;
		if (inBlock) {
			const e = line.indexOf('-/');
			if (e < 0) continue;
			line = line.slice(e + 2);
			inBlock = false;
		}
		for (let s = line.indexOf('/-'); s >= 0; s = line.indexOf('/-')) {
			const e = line.indexOf('-/', s + 2);
			if (e < 0) {
				line = line.slice(0, s);
				inBlock = true;
				break;
			}
			line = line.slice(0, s) + line.slice(e + 2);
		}
		const c = line.indexOf('--');
		if (c >= 0) line = line.slice(0, c);
		const t = line.trim();
		if (t.startsWith('open ') && t.split(/\s+/).includes('Distill.English')) return true;
	}
	return false;
}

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
	lines.some((l) => {
		const words = l.trim().split(/\s+/);
		if (words[0] === 'import' || l.trim().startsWith('--')) return false;
		const last = words[words.length - 1];
		const isBegun = words[0] === 'open' && words.indexOf('Distill') < words.length - 1;
		return (
			words.some(isAlmostEnglish) ||
			(isBegun && words.includes('Distill') && last.length > 0 && ENGLISH.startsWith(last))
		);
	});

/** The same for `import Distill`. */
const hasOwnImport = (lines: string[]): boolean =>
	lines.some((l) => {
		const t = l.trim();
		return t.startsWith('import D') || (t.endsWith(' Distill') && !t.startsWith('open '));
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
	/** It goes on in the line above, if that still ends as it did. */
	joined?: Joined;
}

export function linesOfBlock(block: DocBlock): SourceLine[] {
	const lines = ownLinesOf(block);
	if (block.joined && lines[0]) lines[0].joined = block.joined;
	return lines;
}

function ownLinesOf(block: DocBlock): SourceLine[] {
	if (block.kind === 'prelude')
		return block.rawLines.map((text, offset) => ({
			text,
			language: block.typedIn?.[offset],
			offset
		}));
	if (block.kind === 'remark') return block.rawLines.map((text, offset) => ({ text, offset }));
	if (block.kind === 'prose')
		return sourceOfProse(block).map((text, offset) => ({
			text,
			offset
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

/** The source of a document, line by line. */
export function sourceLines(doc: BlockDocument): SourceLine[] {
	const isImport = (l: SourceLine) => l.text.trim().startsWith('import Distill');
	const textOf = (ls: SourceLine[]) => ls.map((l) => l.text);
	if (!doc.structuredFromLean) {
		const out = doc.blocks.flatMap(linesOfBlock);
		const hasDistill = out.some(
			({ text }) =>
				text.trim().startsWith('distill ') &&
				DECL_START_WORDS.has(firstWord(text.trim().slice(8).trimStart()))
		);
		if (hasDistill) {
			const hasOpen = hasActiveDistillEnglishOpen(textOf(out)) || hasOwnOpen(textOf(out));
			const importIdx = out.findIndex(isImport);
			if (importIdx < 0) {
				if (!hasOwnImport(textOf(out)))
					out.unshift(
						...(hasOpen
							? generatedLines('import Distill', '')
							: generatedLines('import Distill', 'open Distill Distill.English', ''))
					);
			} else if (!hasOpen)
				out.splice(importIdx + 1, 0, ...generatedLines('open Distill Distill.English'));
		}
		return out;
	}

	const decls = doc.blocks.filter((b): b is DeclBlock => b.kind === 'declaration');
	const needsOpen = decls.some(
		(d) =>
			d.headerLanguage === 'english' || anyAuthoredStep(d.steps, (s) => s.language === 'english')
	);
	const firstDeclIdx = doc.blocks.findIndex((b) => b.kind === 'declaration');
	const out = (firstDeclIdx >= 0 ? doc.blocks.slice(0, firstDeclIdx) : doc.blocks).flatMap(
		linesOfBlock
	);

	if (needsOpen && !hasActiveDistillEnglishOpen(textOf(out)) && !hasOwnOpen(textOf(out))) {
		const openIdx = out.findIndex((l) => l.text.trim() === 'open Distill');
		if (openIdx >= 0)
			out[openIdx] = {
				...out[openIdx],
				text: `${leadingWhitespace(out[openIdx].text)}open Distill Distill.English`
			};
		else {
			const impIdx = out.findIndex((l) => l.text.trim().startsWith('import '));
			if (impIdx >= 0) out.splice(impIdx + 1, 0, ...generatedLines('open Distill Distill.English'));
			else if ((out.length > 0 || decls.length > 0) && !hasOwnImport(textOf(out)))
				out.unshift(...generatedLines('import Distill', 'open Distill Distill.English', ''));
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

/** Where the lines end that say what a file imports, opens and sets, above its first declaration. */
export function headerEnd(lines: string[]): number {
	let end = 0;
	for (const [i, line] of lines.entries()) {
		if (/^(import|open|set_option) /.test(line)) end = i + 1;
		else if (line.trim() !== '' && !line.startsWith('--')) break;
	}
	return end;
}

/** The value of the option `name`, if this line sets it to a text. */
export function optionValue(line: string, name: string): string | null {
	const [, option, value] = /^set_option (\S+) "([^"]*)"$/.exec(line) ?? [];
	return option === name ? value : null;
}
