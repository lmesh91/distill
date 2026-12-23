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
	structure: 'structure'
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
 */
export function parseTopLevelBlocks(
	lines: string[],
	wrapBareProse = false,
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

	const declRanges = wrapBareProse ? frameFallbackDecls(lines) : [];
	const isInFallbackDecl = (ln: number): boolean =>
		declRanges.some((r) => ln >= r.startLine && ln <= r.endLine);
	let i = 0;
	while (i < lines.length) {
		const line = lines[i];
		const t = line.trim();

		if (t.startsWith('/-!')) {
			if (t.endsWith('-/') && t.length >= 5) {
				const parsed = parseProseBlock([line]);
				if (parsed) {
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
					if (parsed) {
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

		if (wrapBareProse) {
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

/** One line of the source, with what the document knows about it. */
export interface SourceLine {
	text: string;
	/** The view that shows the line as written. */
	language?: StepLanguage;
	/** The authored step that the line belongs to, and its place in the step's own lines. */
	step?: StepNode;
	offset: number;
}

function linesOfBlock(block: DocBlock): SourceLine[] {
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
	const out: SourceLine[] = block.rawHeaderLines.map((text, offset) => ({
		text,
		language: block.headerLanguage,
		offset
	}));
	walkAuthoredSteps(block.steps, (step) => {
		step.rawLines.forEach((text, offset) =>
			out.push({ text, language: step.language, step, offset })
		);
	});
	return out;
}

const generatedLines = (...texts: string[]): SourceLine[] =>
	texts.map((text) => ({ text, offset: 0 }));

/** The source of a document, line by line. */
export function sourceLines(doc: BlockDocument): SourceLine[] {
	const isImport = (l: SourceLine) => l.text.trim().startsWith('import Distill');
	const textOf = (ls: SourceLine[]) => ls.map((l) => l.text);
	if (!doc.structuredFromLean) {
		const raw = doc.blocks.flatMap(linesOfBlock);
		const parsed = parseTopLevelBlocks(
			textOf(raw),
			true,
			raw.map((l) => l.language)
		);
		const out = parsed.flatMap(linesOfBlock);
		const hasDistill = out.some(
			({ text }) =>
				text.trim().startsWith('distill ') &&
				DECL_START_WORDS.has(firstWord(text.trim().slice(8).trimStart()))
		);
		if (hasDistill) {
			const hasOpen = hasActiveDistillEnglishOpen(textOf(out));
			const importIdx = out.findIndex(isImport);
			if (importIdx < 0)
				out.unshift(
					...(hasOpen
						? generatedLines('import Distill', '')
						: generatedLines('import Distill', 'open Distill Distill.English', ''))
				);
			else if (!hasOpen)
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

	if (needsOpen && !hasActiveDistillEnglishOpen(textOf(out))) {
		const openIdx = out.findIndex((l) => l.text.trim() === 'open Distill');
		if (openIdx >= 0)
			out[openIdx] = {
				...out[openIdx],
				text: `${leadingWhitespace(out[openIdx].text)}open Distill Distill.English`
			};
		else {
			const impIdx = out.findIndex((l) => l.text.trim().startsWith('import '));
			if (impIdx >= 0) out.splice(impIdx + 1, 0, ...generatedLines('open Distill Distill.English'));
			else if (out.length > 0 || decls.length > 0)
				out.unshift(...generatedLines('import Distill', 'open Distill Distill.English', ''));
		}
	}
	if (firstDeclIdx >= 0) out.push(...doc.blocks.slice(firstDeclIdx).flatMap(linesOfBlock));
	return out;
}

/** Serialize a `BlockDocument` back to canonical Lean/Distill source text without mutating stored steps. */
export const serializeBlocks = (doc: BlockDocument): string =>
	sourceLines(doc)
		.map((l) => l.text)
		.join('\n');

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

/** Compute 0-based `[start, end)` line spans for every block and recursive step in serialized order. */
export function computeBlockLineSpans(doc: BlockDocument): BlockLineSpan[] {
	const spans: BlockLineSpan[] = [];
	let cursor = 0;
	for (const b of doc.blocks) {
		const start = cursor;
		if (b.kind !== 'declaration') {
			cursor += linesOfBlock(b).length;
			spans.push({ start, end: cursor });
		} else {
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
					stepSpanById.set(st.id, { start: ss, ownEnd, end: Math.max(ownEnd, cursor) });
				}
			};
			walkSpan(b.steps);
			spans.push({ start, end: cursor, headerStart, headerEnd, stepSpanById });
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
