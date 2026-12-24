import { goesOnFrom, type Joined } from './pieces.ts';
import {
	anyAuthoredStep,
	leadingWhitespace,
	makeBlockId,
	walkAuthoredSteps,
	type BlockDocument,
	type DeclBlock,
	type DocBlock,
	type StepLanguage,
	type StepNode
} from './types.ts';

/**
 * Single serialization and prose-escaping module for the typed block model.
 * Prose <-> `/-! ... -/` escaping lives ONLY here.
 */

/** Escape `/-` and `-/` markers inside prose so it stays safe inside a Lean block comment. */
export function escapeProseText(s: string): string {
	return s.replace(/~/g, '~~').replace(/\/-/g, '/~-').replace(/-\//g, '-~/');
}

/** Inverse of `escapeProseText` when parsing a `/-! distill:prose` block back to plain text. */
export function unescapeProseText(s: string): string {
	return s.replace(/-~\//g, '-/').replace(/\/~-/g, '/-').replace(/~~/g, '~');
}

/** Wrap plain prose lines in a `/-! distill:prose ... -/` Lean comment block. */
export function serializeProseBlock(lines: string[]): string[] {
	if (lines.length === 0) return ['/-!', '-/'];
	if (lines.length === 1) return [`/-! ${escapeProseText(lines[0])} -/`];
	return ['/-!', ...lines.map(escapeProseText), '-/'];
}

/** The lines of a block of prose, each with what stands around it in the source. */
function proseLines(raw: string[]): { before: string; text: string; after: string }[] {
	const out: { before: string; text: string; after: string }[] = [];
	raw.forEach((line, i) => {
		let [before, text, after] = ['', line, ''];
		if (i === 0) {
			const opening = /^\s*\/-! ?/.exec(text)?.[0] ?? '';
			[before, text] = [opening, text.slice(opening.length)];
		}
		if (i === raw.length - 1) {
			const closing = / ?-\/\s*$/.exec(text)?.[0] ?? '';
			[text, after] = [text.slice(0, text.length - closing.length), closing];
		}
		out.push({ before, text, after });
	});
	return out;
}

/**
 * The source `raw` of a block of prose with `lines` for its text. The lines that stay the same, and the
 * way that the comment opens and closes, stay as they are written.
 */
export function editProse(raw: string[], lines: string[]): string[] {
	const old = proseLines(raw);
	// A line with nothing but the opening or the closing of the comment has no text.
	const isShown = (p: (typeof old)[number]) => p.text !== '' || (p.before === '' && p.after === '');
	const slots = old.filter(isShown);
	const shown = parseProseBlock(raw);
	if (!shown || shown.length !== slots.length || lines.length === 0)
		return serializeProseBlock(lines);
	let top = 0;
	while (top < lines.length && top < shown.length && lines[top] === shown[top]) top++;
	let bottom = 0;
	while (
		bottom < Math.min(lines.length, shown.length) - top &&
		lines[lines.length - 1 - bottom] === shown[shown.length - 1 - bottom]
	)
		bottom++;
	const first = old.indexOf(slots[0]);
	const last = old.indexOf(slots[slots.length - 1]);
	const edited = lines.map((line, i) => {
		const kept =
			i < top
				? slots[i]
				: i >= lines.length - bottom
					? slots[slots.length - (lines.length - i)]
					: null;
		return kept?.text ?? escapeProseText(line);
	});
	const { before } = slots[0];
	const { after } = slots[slots.length - 1];
	// An empty line next to a sign of the comment would not be a line of its text.
	const isEmpty = (line: string) => line.trim() === '';
	if (after && isEmpty(edited[edited.length - 1])) edited.push(after.trim());
	else edited[edited.length - 1] += after;
	if (before && isEmpty(edited[0])) edited.unshift(before.trim());
	else edited[0] = before + edited[0];
	return [...raw.slice(0, first), ...edited, ...raw.slice(last + 1)];
}

/** Extract unescaped prose lines from a `/-! distill:prose ... -/` block, or `null` if not one. */
export function parseProseBlock(leanLines: string[]): string[] | null {
	if (leanLines.length === 0) return null;
	const first = leanLines[0].trim();
	if (!first.startsWith('/-!')) return null;
	if (leanLines.length === 1) {
		if (!first.endsWith('-/') || first.length < 5) return null;
		const inner = first.slice(3, -2);
		const unpadded =
			inner.startsWith(' ') && inner.endsWith(' ') && inner.length >= 2
				? inner.slice(1, -1)
				: inner.trim();
		return [unescapeProseText(unpadded)];
	}
	const last = leanLines[leanLines.length - 1].trimEnd();
	if (!last.endsWith('-/')) return null;
	const firstRest = first.slice(3);
	const body: string[] = [];
	if (firstRest.length > 0)
		body.push(unescapeProseText(firstRest.startsWith(' ') ? firstRest.slice(1) : firstRest));
	for (let i = 1; i < leanLines.length - 1; i++) body.push(unescapeProseText(leanLines[i]));
	const lastText = last.slice(0, -2).trimEnd();
	if (lastText) body.push(unescapeProseText(lastText));
	return body;
}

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

function isLeanCommandLine(line: string): boolean {
	const t = line.trim();
	if (
		!t ||
		t.startsWith('--') ||
		t.startsWith('/-') ||
		t.startsWith('@[') ||
		t.startsWith('|') ||
		line[0] === ' ' ||
		line[0] === '\t'
	)
		return true;
	return LEAN_TOP_LEVEL_WORDS.has(firstWord(t));
}

/**
 * Partition a Lean/Distill source file into top-level `DocBlock`s (theorems, prose, preamble, code).
 * `typedIn` says which view each line was typed in.
 *
 * Words that are new in Document view become prose: `isNewWords` says which lines can be that. Nothing else
 * does. What an author wrote in a file can be a command that Distill does not know, and as prose it would be
 * gone.
 */
export function parseTopLevelBlocks(
	lines: string[],
	isNewWords: boolean | boolean[] = false,
	typedIn: (StepLanguage | undefined)[] = []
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

	const canBeWords = (ln: number) => (isNewWords === true ? true : isNewWords && isNewWords[ln]);
	const declRanges = isNewWords ? frameFallbackDecls(lines) : [];
	const isInFallbackDecl = (ln: number): boolean =>
		declRanges.some((r) => ln >= r.startLine && ln <= r.endLine);
	let i = 0;
	while (i < lines.length) {
		const line = lines[i];
		const t = line.trim();

		if (t.startsWith('/-!')) {
			if (t.endsWith('-/') && t.length >= 5) {
				const parsed = parseProseBlock([line]);
				if (parsed?.length) {
					flushPrelude();
					blocks.push({
						id: makeBlockId('prose'),
						kind: 'prose',
						lines: parsed,
						rawLeanLines: [line]
					});
					i++;
					continue;
				}
			} else {
				let end = i + 1;
				while (end < lines.length && !lines[end].trimEnd().endsWith('-/')) end++;
				if (end < lines.length) {
					const rawSlice = lines.slice(i, end + 1);
					const parsed = parseProseBlock(rawSlice);
					// Nothing would be shown of a comment without words.
					if (parsed?.length) {
						flushPrelude();
						blocks.push({
							id: makeBlockId('prose'),
							kind: 'prose',
							lines: parsed,
							rawLeanLines: rawSlice
						});
						i = end + 1;
						continue;
					}
				}
			}
		}

		if (t.startsWith('/-')) {
			preludeBuf.push(line);
			if (!t.includes('-/')) {
				while (++i < lines.length) {
					preludeBuf.push(lines[i]);
					if (lines[i].includes('-/')) break;
				}
			}
			i++;
			continue;
		}

		if (canBeWords(i)) {
			if (isInFallbackDecl(i)) {
				preludeBuf.push(line);
				i++;
				continue;
			}
			if (t && !isLeanCommandLine(line)) {
				flushPrelude();
				blocks.push({ id: makeBlockId('prose'), kind: 'prose', lines: [line] });
				i++;
				continue;
			}
		}

		preludeBuf.push(line);
		i++;
	}

	flushPrelude();
	return blocks;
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
		return (block.rawLeanLines ?? serializeProseBlock(block.lines)).map((text, offset) => ({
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
