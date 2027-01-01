import {
	cloneBlock,
	cloneBlockDocument,
	findStepNode,
	findStepWithPath,
	getStepAtPath,
	isBlankStep,
	leadingWhitespace,
	makeBlockId,
	sameStepPath,
	walkAuthoredSteps,
	type BlockDocument,
	type BlockOp,
	type LineOrigin,
	type DeclBlock,
	type PreludeBlock,
	type ProseBlock,
	type DocBlock,
	type ProjectedView,
	type StepKind,
	type StepLanguage,
	type StepNode,
	type StepPath,
	type ViewChange,
	type ViewLineOwner
} from './types.ts';
import {
	computeBlockLineSpans,
	headerKeywords,
	linesOfBlock,
	parseTopLevelBlocks,
	placesInSource,
	serializeBlocks,
	sourceLines,
	commandWordsOf,
	mayHaveOtherWords,
	endOf,
	sourceOfProse
} from './serialize.ts';
import { sanitizeEnglishText } from './reconcile.ts';
import { editComment, linesInsideBlocks, rowsOfText } from './comments.ts';
import { goesOnFrom, type Joined } from './pieces.ts';

export const makeAuthoredStep = (
	prefix: string,
	language: StepLanguage,
	rawLine: string,
	indent: string,
	nestingDepth = 0,
	kind: StepKind = 'step'
): StepNode => ({
	id: makeBlockId(prefix),
	origin: 'authored',
	kind,
	language,
	status: 'pending',
	rawLines: [rawLine],
	indent,
	nestingDepth,
	englishLines: null,
	leanLines: null,
	children: []
});

const linesToAuthoredSteps = (
	lines: string[],
	prefix: string,
	language: StepLanguage,
	nestingDepth = 0,
	keepBlank = true
): StepNode[] =>
	lines
		.filter((l) => l.trim().length > 0 || keepBlank)
		.map((l) =>
			makeAuthoredStep(
				prefix,
				language,
				!l.trim() || l.startsWith(' ') || l.startsWith('\t') ? l : `  ${l}`,
				leadingWhitespace(l) || '  ',
				nestingDepth
			)
		);

/** The blocks that a document without an answer from Lean is shown as. */
function unstructuredBlocks(doc: BlockDocument): DocBlock[] {
	const rawLines = doc.blocks.flatMap((b) =>
		b.kind === 'prelude' ? b.rawLines : b.kind === 'prose' ? sourceOfProse(b) : []
	);
	const typedIn = doc.blocks.flatMap((b) =>
		b.kind === 'prelude'
			? b.rawLines.map((_, i) => b.typedIn?.[i])
			: b.kind === 'prose'
				? sourceOfProse(b).map(() => (b.rawLeanLines ? undefined : ('words' as const)))
				: []
	);
	return parseTopLevelBlocks(rawLines, { typedIn });
}

/** Project a `BlockDocument` into either the English (Document) or Lean (Code) view. */
export function projectView(doc: BlockDocument, view: StepLanguage): ProjectedView {
	const lines: string[] = [];
	const owners: ViewLineOwner[] = [];
	const viewToHybridLine: number[] = [];
	const hybridToViewLines = new Map<number, number[]>();

	// The bullet of a section that has just been opened goes over the indentation of the next line.
	let bullet: { text: string; section: ViewLineOwner } | undefined;
	const pushLine = (line: string, lineOwner: ViewLineOwner, joined?: Joined) => {
		let [text, owner] = [line, lineOwner];
		const last = owners.at(-1);
		if (view === 'lean' && owner.isRaw && last?.isRaw && goesOnFrom(joined, lines.at(-1))) {
			// Lean's own lines are shown as they are, whatever is on them.
			lines[lines.length - 1] += line;
			owners[owners.length - 1] = { ...last, others: [...(last.others ?? []), owner] };
			return;
		}
		if (bullet) {
			const pending = bullet;
			bullet = undefined;
			if (leadingWhitespace(line).length >= pending.text.length) {
				text = pending.text + line.slice(pending.text.length);
				owner = { ...lineOwner, bullet: pending.text };
			} else pushLine(pending.text.trimEnd(), pending.section);
		}
		const vl = lines.length;
		lines.push(text);
		owners.push(owner);
		viewToHybridLine.push(owner.hybridLine);
		const arr = hybridToViewLines.get(owner.hybridLine) ?? [];
		arr.push(vl);
		hybridToViewLines.set(owner.hybridLine, arr);
	};

	const pushOwned = (
		arr: string[],
		kind: ViewLineOwner['kind'],
		blockId: string,
		blockIdx: number,
		startLine: number,
		{
			maxLine,
			isRaw,
			joined,
			rows
		}: { maxLine?: number; isRaw?: boolean; joined?: Joined; rows?: number[] } = {}
	) => {
		arr.forEach((l, li) =>
			pushLine(
				l,
				{
					kind,
					blockId,
					blockIdx,
					lineOffset: li,
					hybridLine: Math.min(startLine + (rows?.[li] ?? li), maxLine ?? Infinity),
					...(isRaw && { isRaw })
				},
				li === 0 ? joined : undefined
			)
		);
	};

	if (!doc.structuredFromLean) {
		let cursor = 0;
		const parsed = unstructuredBlocks(doc);
		const at = placesInSource(doc);
		for (let bi = 0; bi < parsed.length; bi++) {
			const b = parsed[bi];
			if (b.kind === 'prose') {
				const lean = sourceOfProse(b);
				pushOwned(view === 'lean' ? lean : b.lines, 'prose', b.id, bi, cursor, {
					rows: view === 'lean' ? undefined : rowsOfText(lean)
				});
				cursor += lean.length;
			} else if (b.kind === 'prelude') {
				pushOwned(b.rawLines, 'prelude', b.id, bi, cursor);
				b.typedIn?.forEach((lang, i) => {
					owners[owners.length - b.rawLines.length + i].typedIn = lang;
				});
				cursor += b.rawLines.length;
			}
		}
		if (at(0) !== 0 || at(cursor) !== cursor) {
			hybridToViewLines.clear();
			owners.forEach((owner, i) => {
				owners[i] = { ...owner, hybridLine: at(owner.hybridLine) };
				viewToHybridLine[i] = owners[i].hybridLine;
				hybridToViewLines.set(owners[i].hybridLine, [
					...(hybridToViewLines.get(owners[i].hybridLine) ?? []),
					i
				]);
			});
		}
		return { view, text: lines.join('\n'), lines, owners, viewToHybridLine, hybridToViewLines };
	}

	const spans = computeBlockLineSpans(doc);
	for (let bi = 0; bi < doc.blocks.length; bi++) {
		const b = doc.blocks[bi];
		const bSpan = spans[bi];
		if (b.kind === 'prelude' || b.kind === 'remark') {
			pushOwned(b.rawLines, b.kind, b.id, bi, bSpan.start, { isRaw: true, joined: b.joined });
			if (b.kind === 'prelude')
				b.typedIn?.forEach((lang, i) => {
					owners[owners.length - b.rawLines.length + i].typedIn = lang;
				});
		} else if (b.kind === 'prose') {
			const out = view === 'lean' ? sourceOfProse(b) : b.lines;
			pushOwned(out, 'prose', b.id, bi, bSpan.start, {
				maxLine: Math.max(bSpan.start, bSpan.end - 1),
				isRaw: view === 'lean',
				rows: view === 'lean' ? undefined : rowsOfText(sourceOfProse(b)),
				joined: b.joined
			});
		} else if (b.kind === 'declaration') {
			const hStart = bSpan.headerStart ?? bSpan.start;
			const hEnd = bSpan.headerEnd ?? hStart + b.rawHeaderLines.length;
			const headerLines =
				b.headerLanguage === view
					? b.rawHeaderLines
					: view === 'english'
						? (b.englishHeaderLines ?? b.rawHeaderLines)
						: (b.leanHeaderLines ?? b.rawHeaderLines);
			const hMax = Math.max(hStart, hEnd - 1);
			pushOwned(headerLines, 'header', b.id, bi, hStart, {
				maxLine: hMax,
				isRaw: b.headerLanguage === view,
				joined: b.preface ? undefined : b.joined
			});
			if (view === 'english' && b.steps.length === 0 && b.inlineTermEnglishLines?.length) {
				pushOwned(b.inlineTermEnglishLines, 'step', b.id, bi, hMax, { maxLine: hMax });
			}
			const spanMap = bSpan.stepSpanById;
			const emitStep = (st: StepNode, path: StepPath) => {
				if (st.origin !== 'authored') return;
				const stSpan = spanMap?.get(st.id) ?? { start: hEnd, ownEnd: hEnd, end: hEnd };
				const authoredKids = st.children.filter((c) => c.origin === 'authored');
				const snippet = (st.rawLines[0] ?? '').trim();
				const isUnresolved = st.status === 'error' || st.status === 'unresolved';
				const ownerKind = st.kind === 'remark' ? 'remark' : 'step';

				const isLeanSection =
					view === 'lean' && st.language === 'english' && authoredKids.length > 0;
				const leanSection = isLeanSection ? st.leanSection : undefined;
				if (isLeanSection && !leanSection && st.leanLines?.length) {
					st.leanLines.forEach((l, li) => {
						const hLine = Math.min(stSpan.start + li, Math.max(stSpan.start, stSpan.end - 1));
						pushLine(l, {
							kind: ownerKind,
							blockId: b.id,
							blockIdx: bi,
							lineOffset: li,
							stepPath: path,
							stepId: st.id,
							coversSubtree: true,
							hybridLine: hLine
						});
					});
					return;
				}

				const unresLine =
					view === 'lean'
						? `${st.indent}sorry -- [unresolved] ${snippet}`
						: `${st.indent}⋯ [unresolved] ${snippet}`;
				const stepLines =
					st.language === view || isBlankStep(st)
						? st.rawLines
						: isUnresolved && !(view === 'lean' ? st.leanLines : st.englishLines)?.length
							? st.rawLines.length > 0 || authoredKids.length === 0
								? [unresLine]
								: []
							: view === 'english'
								? st.englishLines?.length
									? st.englishLines
									: st.rawLines.length
										? [`${st.indent}⋯ ${snippet}`]
										: []
								: (leanSection?.opener ?? st.leanLines ?? st.rawLines);

				stepLines.forEach((l, li) => {
					const hLine = Math.min(stSpan.start + li, Math.max(stSpan.start, stSpan.ownEnd - 1));
					pushLine(
						view === 'english' ? sanitizeEnglishText(l) : l,
						{
							kind: ownerKind,
							blockId: b.id,
							blockIdx: bi,
							lineOffset: li,
							stepPath: path,
							stepId: st.id,
							hybridLine: hLine,
							...((st.language === view || isBlankStep(st)) && { isRaw: true })
						},
						li === 0 ? st.joined : undefined
					);
				});

				if (leanSection?.bullet)
					bullet = {
						text: `${bullet?.text ?? ''}${st.indent.slice((bullet?.text ?? '').length)}· `,
						section: {
							kind: ownerKind,
							blockId: b.id,
							blockIdx: bi,
							lineOffset: 0,
							stepPath: path,
							stepId: st.id,
							coversSubtree: true,
							hybridLine: stSpan.start
						}
					};

				for (let ci = 0; ci < st.children.length; ci++) {
					if (st.children[ci].origin === 'authored') emitStep(st.children[ci], [...path, ci]);
				}
				leanSection?.closer.forEach((l, li) =>
					pushLine(l, {
						kind: 'step',
						blockId: b.id,
						blockIdx: bi,
						lineOffset: li,
						stepId: st.id,
						hybridLine: Math.max(stSpan.start, stSpan.end - 1)
					})
				);
			};
			for (let si = 0; si < b.steps.length; si++) emitStep(b.steps[si], [si]);
			// View-only: owned by no step, so it never reaches the stored source unless edited.
			if (view === 'lean' && b.endsUnfinished) {
				const last = Math.max(hStart, bSpan.end - 1);
				pushOwned(['  sorry'], 'step', b.id, bi, last, { maxLine: last });
			}
		}
	}
	return { view, text: lines.join('\n'), lines, owners, viewToHybridLine, hybridToViewLines };
}

/** The Lean of Code view as Lean can read it. It has the same lines as the view, and some begin in another column. */
export interface LeanFile {
	text: string;
	/** By line: how many columns further to the right it begins than in the view. */
	moved: number[];
}

/**
 * An author can indent one claim more than the last one, and the steps under it as far as they like. Code view keeps these columns, since what is typed there goes to
 * the same place of the document. For Lean, all steps of a level have to begin in one column, and so do the lines that it has around them.
 */
export function leanFileOf(doc: BlockDocument, view: ProjectedView): LeanFile {
	const regular = cloneBlockDocument(doc);
	const shift = (step: StepNode, by: number) => {
		const move = (lines: string[]) => movedBy(lines, by);
		step.indent = spaces(Math.max(0, step.indent.length + by));
		step.rawLines = move(step.rawLines);
		step.leanLines &&= move(step.leanLines);
		const around = step.leanSection;
		if (around)
			step.leanSection = { ...around, opener: move(around.opener), closer: move(around.closer) };
	};
	const align = (steps: StepNode[], parent?: StepNode, by = 0) => {
		const written = steps.filter((s) => s.origin === 'authored' && !isBlankStep(s));
		const isInEnglish = written.every((s) => s.language === 'english' || s.kind === 'remark');
		const column =
			written.length === 0 || !isInEnglish
				? undefined
				: parent?.language === 'english'
					? parent.indent.length + 2
					: written[0].indent.length + by;
		for (const step of written) {
			const own = column === undefined ? by : column - step.indent.length;
			shift(step, own);
			align(step.children, step, own);
		}
	};
	for (const b of regular.blocks) if (b.kind === 'declaration') align(b.steps);
	const { lines } = projectView(regular, 'lean');
	// The first step of a case is on the line of its `·`.
	const begins = (line: string) => /^[\s·]*/.exec(line)![0].length;
	const isSameLine = (line: string, i: number) =>
		line.slice(begins(line)) === view.lines[i].slice(begins(view.lines[i]));
	// Whatever the view says stays as it is, if the lines are not the same ones.
	if (lines.length !== view.lines.length || !lines.every(isSameLine))
		return { text: view.text, moved: view.lines.map(() => 0) };
	return { text: lines.join('\n'), moved: lines.map((l, i) => begins(l) - begins(view.lines[i])) };
}

/** The document with the details that Lean has sent for a step, when a reader asked for them. */
export function withDetails(
	doc: BlockDocument,
	stepId: string,
	explains: string | undefined,
	details: StepNode[]
): BlockDocument {
	const next = cloneBlockDocument(doc);
	for (const b of next.blocks) {
		const step = b.kind === 'declaration' ? findStepNode(b.steps, stepId) : undefined;
		if (step) step.children.push(...details.map((d) => ({ ...d, explains })));
	}
	return next;
}

function resolveStepList(decl: DeclBlock, parentPath?: StepPath): StepNode[] | undefined {
	if (!parentPath || parentPath.length === 0) return decl.steps;
	return getStepAtPath(decl.steps, parentPath)?.children;
}

/** `a` directly above `b`. */
const joinPreludes = (a: PreludeBlock, b: PreludeBlock): PreludeBlock => ({
	...b,
	rawLines: [...a.rawLines, ...b.rawLines],
	typedIn: [a, b].flatMap((p) => p.rawLines.map((_, i) => p.typedIn?.[i]))
});

const spaces = (n: number) => ' '.repeat(n);
interface Place {
	line: number;
	character: number;
}

/** A place of the view, in the text that Lean has. */
export const placeInFile = (file: LeanFile, { line, character }: Place): Place => ({
	line,
	character: Math.max(0, character + (file.moved[line] ?? 0))
});

/** What Lean says about a place, at the same words of the view. */
export function rangeInView(
	file: LeanFile,
	{ start, end }: { start: Place; end?: Place }
): { start: Place; end?: Place } {
	const inView = ({ line, character }: Place) => ({
		line,
		character: Math.max(0, character - (file.moved[line] ?? 0))
	});
	return { start: inView(start), ...(end && { end: inView(end) }) };
}

/** Lines that begin `by` columns further to the right, or to the left. */
const movedBy = (lines: string[], by: number): string[] =>
	lines.map((l) =>
		!l.trim() || by === 0
			? l
			: by > 0
				? spaces(by) + l
				: l.slice(Math.min(-by, leadingWhitespace(l).length))
	);
const withIndent = (line: string, indent: string) => indent + line.trimStart();
const isOwnLeanLine = (st: StepNode) =>
	st.origin === 'authored' && st.language === 'lean' && !st.joined && !isBlankStep(st);

/**
 * Put `steps` in place of others in `list`. If the first of these starts in the middle of a line, the ones
 * under it are aligned with it, and then with what takes its place.
 */
function spliceSteps(list: StepNode[], index: number, count: number, steps: StepNode[]): void {
	const removed = list.slice(index, index + count);
	const column = removed.find((st) => st.joined)?.joined?.column;
	const first = steps.find((st) => st.origin === 'authored' && !isBlankStep(st));
	list.splice(index, count, ...steps);
	if (column === undefined || !first || first.joined) return;
	const isAligned = (st: StepNode) =>
		isOwnLeanLine(st) && leadingWhitespace(st.rawLines[0] ?? '').length === column;
	if (!list.some(isAligned)) return;
	const by = leadingWhitespace(first.rawLines[0]).length - column;
	list.forEach((st, i) => {
		if (!steps.includes(st) && st.origin === 'authored') list[i] = movedFrom(st, column, by);
	});
}

/** The step with everything that is at `column` or right of it moved by `by`. */
const movedFrom = (st: StepNode, column: number, by: number): StepNode => {
	const move = (line: string) => {
		const width = leadingWhitespace(line).length;
		return width < column || width === line.length ? line : spaces(width + by) + line.slice(width);
	};
	return {
		...st,
		rawLines: st.rawLines.map((l, i) => (st.joined && i === 0 ? l : move(l))),
		joined: st.joined && { ...st.joined, column: st.joined.column + by },
		children: st.children.map((c) => movedFrom(c, column, by))
	};
};

/**
 * A piece goes on in the line above it as long as that ends as it did. If an edit has changed that, the
 * piece gets a line of its own, with the indentation that it needs there. If the edit has only moved it, the
 * lines that are aligned with it move, too.
 */
function settlePieces(doc: BlockDocument): BlockDocument {
	const hasJoined = doc.blocks.some(
		(b) => b.joined || (b.kind === 'declaration' && anyJoined(b.steps))
	);
	if (!doc.structuredFromLean || !hasJoined) return doc;
	let above: string | undefined;
	let indentOfLine = '';
	/** How long the line is up to now. */
	let width = 0;
	const pass = (lines: string[], isInLine: boolean) => {
		if (lines.length === 0) return;
		if (!isInLine || lines.length > 1) indentOfLine = leadingWhitespace(lines[lines.length - 1]);
		width = (isInLine && lines.length === 1 ? width : 0) + lines[lines.length - 1].length;
		above = lines[lines.length - 1];
	};
	const settleSteps = (list: StepNode[], indent: string): StepNode[] => {
		let steps = list;
		return list.map((_, i) => {
			const st = steps[i];
			if (st.origin !== 'authored') return st;
			let next = st;
			const isInLine = goesOnFrom(st.joined, above);
			if (st.joined) {
				const { column } = st.joined;
				const isAligned = [
					...st.rawLines.slice(1),
					...steps.slice(i + 1).flatMap((s) => (isOwnLeanLine(s) ? [s.rawLines[0]] : []))
				].some((l) => leadingWhitespace(l ?? '').length === column);
				const [first = '', ...rest] = st.rawLines;
				// A step in words that has come under a proof on one line: this proof gets lines of its own.
				const isFirst = !steps.slice(0, i).some((s) => s.origin === 'authored');
				const isLeft =
					isFirst &&
					steps.some(
						(s) =>
							s.language === 'english' &&
							!s.joined &&
							!isBlankStep(s) &&
							leadingWhitespace(s.rawLines[0] ?? '').length < column
					);
				if (isInLine && isLeft) {
					const by = indent.length - column;
					steps = steps.map((s, k) => (k < i ? s : movedFrom(s, column, by)));
					const [own = '', ...more] = steps[i].rawLines;
					next = { ...steps[i], joined: undefined, rawLines: [withIndent(own, indent), ...more] };
					pass(next.rawLines, false);
					const children = settleSteps(next.children, `${indentOfLine}  `);
					return { ...next, children };
				}
				if (!isInLine) {
					const own = isAligned ? spaces(column) : indent;
					next = { ...st, joined: undefined, rawLines: [withIndent(first, own), ...rest] };
				} else if (width !== column) {
					const by = width - column;
					if (isAligned) {
						steps = steps.map((s, k) => (k < i ? s : movedFrom(s, column, by)));
						next = steps[i];
					} else next = { ...st, joined: { ...st.joined, column: width } };
				}
			}
			pass(next.rawLines, isInLine);
			const children = settleSteps(next.children, `${indentOfLine}  `);
			return { ...next, children };
		});
	};
	const blocks = doc.blocks.map((b): DocBlock => {
		const lines = linesOfBlock(b.kind === 'declaration' ? { ...b, steps: [] } : b).map(
			(l) => l.text
		);
		const isInLine = goesOnFrom(b.joined, above);
		let next = b;
		if (b.joined && !isInLine) next = { ...b, joined: undefined };
		pass(lines, isInLine);
		if (next.kind === 'declaration') next = { ...next, steps: settleSteps(next.steps, '  ') };
		return next;
	});
	return { ...doc, blocks };
}
const anyJoined = (steps: StepNode[]): boolean =>
	steps.some((st) => st.joined !== undefined || anyJoined(st.children));

/** `header` for a proof with tactics instead of a term. */
function withBy(header: string[]): string[] {
	const last = header[header.length - 1].trimEnd();
	return [...header.slice(0, -1), last.endsWith(':=') ? `${last} by` : `${last} := by`];
}

/** The term that proves a theorem, as a tactic. */
function asTactic(term: StepNode): StepNode {
	const [first = '', ...rest] = term.rawLines;
	const text = first.trimStart();
	const start = leadingWhitespace(first);
	const deeper = rest.map((l) => `  ${l}`);
	return {
		...term,
		rawLines: text.startsWith('|')
			? [`${start}exact fun`, `${start || '  '}  ${text}`, ...deeper]
			: [`${start}exact ${text}`, ...deeper]
	};
}

/** With the letters that mathematics has of its own, such as `ℝ` and `𝒜`, which have no capitals. */
const isLetter = (c: string) => {
	const code = c.codePointAt(0) ?? 0;
	const isIn = (from: number, to: number) => from <= code && code <= to;
	return c.toLowerCase() !== c.toUpperCase() || isIn(0x2100, 0x214f) || isIn(0x1d400, 0x1d7ff);
};
/** `𝒜` is two units long, and each half of it is a part of a name, too. */
const isHalf = (c: string) => c >= '\ud800' && c <= '\udfff';
const isNamePart = (c: string | undefined) =>
	c !== undefined && (isLetter(c) || isHalf(c) || "0123456789_'₀₁₂₃₄₅₆₇₈₉".includes(c));
/** Whether `name` is in the text by itself, and not as a part of another name. */
function hasName(text: string, name: string): boolean {
	for (let i = text.indexOf(name); i >= 0; i = text.indexOf(name, i + 1))
		if (!isNamePart(text[i - 1]) && !isNamePart(text[i + name.length])) return true;
	return false;
}
const isIdentifier = (name: string) => isLetter([...name][0] ?? '') && [...name].every(isNamePart);

/**
 * The header with another title. The name says it if it can, as `add_zero` does for "add zero". `null` if
 * the header has no name.
 */
export function withTitle(
	header: string[],
	title: string,
	isUsedElsewhere: boolean
): string[] | null {
	const attribute = '@[distill_name ';
	const words = title.split(' ').filter(Boolean);
	const said = header.findIndex((l) => l.includes(attribute));
	if (said >= 0) {
		const [before, after] = header[said].split(attribute);
		const end = after.split(']').slice(1).join(']');
		if (after.split(']')[0].includes(',')) return null;
		return header.with(said, `${before}${attribute}${words.join(' ')}]${end}`);
	}
	for (const [i, line] of header.entries()) {
		const tokens = line.split(' ');
		const k = tokens.findIndex((t) => ['theorem', 'lemma', 'def'].includes(t));
		if (k < 0) continue;
		if (!tokens[k + 1]) return null;
		const name = words.join('_');
		if (isUsedElsewhere || !isIdentifier(name)) {
			// A declaration has one list of attributes.
			const list = header.findIndex((l, n) => n <= i && l.includes('@['));
			if (list >= 0)
				return header.with(list, header[list].replace('@[', `${attribute}${words.join(' ')}, `));
			const start = leadingWhitespace(line);
			const named = `${start}${attribute}${words.join(' ')}] ${line.slice(start.length)}`;
			return header.with(i, named);
		}
		return header.with(i, tokens.with(k + 1, name).join(' '));
	}
	return null;
}

/** Execute a single typed `BlockOp` immutably, touching ONLY its target block. */
/** Notes from where on a declaration is not what Lean has looked at. */
function withChangedAt(doc: BlockDocument, op: BlockOp): BlockDocument {
	if (!('blockId' in op) || op.op === 'delete_block') return doc;
	const at =
		op.op === 'insert_steps'
			? (op.parentPath?.[0] ?? op.index)
			: op.op === 'replace_steps' || op.op === 'delete_steps'
				? (op.parentPath?.[0] ?? op.startIdx)
				: op.op === 'replace_decl_header'
					? 0
					: undefined;
	if (at === undefined) return doc;
	const blocks = doc.blocks.map((b) =>
		b.id === op.blockId && b.kind === 'declaration'
			? { ...b, changedAt: Math.min(at, b.changedAt ?? at) }
			: b
	);
	return { ...doc, blocks };
}

export function applyBlockOp(doc: BlockDocument, op: BlockOp): BlockDocument {
	const next = withChangedAt(applyOp(doc, op), op);
	return settlePieces({
		...next,
		blocks: settleWords(next.blocks, (b) => doc.blocks.includes(b))
	});
}

/**
 * Words that an edit has left alone are a comment from now on, and stay one. Lines that were typed one under the other become one comment.
 * What the view shows does not change by that.
 */
function settleWords(blocks: DocBlock[], isLeft: (b: ProseBlock) => boolean): DocBlock[] {
	const isWords = (b: DocBlock): b is ProseBlock =>
		b.kind === 'prose' && !b.rawLeanLines && isLeft(b);
	if (!blocks.some(isWords)) return blocks;
	const out: DocBlock[] = [];
	for (const b of blocks) {
		const above = out.at(-1);
		if (!isWords(b)) out.push(b);
		else if (above?.kind === 'prose' && isOurs(above))
			out[out.length - 1] = settled({ ...above, lines: [...above.lines, ...b.lines] });
		else out.push(settled(b));
	}
	return out;
}

const settled = (b: ProseBlock): ProseBlock => ({
	...b,
	rawLeanLines: sourceOfProse({ ...b, rawLeanLines: undefined })
});

/** Whether a comment is written as we write it, and not in a way that its author has chosen */
const isOurs = (b: ProseBlock): boolean =>
	!b.rawLeanLines || b.rawLeanLines.join('\n') === settled(b).rawLeanLines!.join('\n');

function applyOp(doc: BlockDocument, op: BlockOp): BlockDocument {
	const mapBlock = (id: string, fn: (b: DocBlock) => DocBlock): BlockDocument => ({
		...doc,
		blocks: doc.blocks.map((b) => (b.id === id ? fn(b) : b))
	});
	const mapDecl = (id: string, fn: (decl: DeclBlock) => void): BlockDocument =>
		mapBlock(id, (b) => {
			if (b.kind !== 'declaration') return b;
			const decl = cloneBlock(b) as DeclBlock;
			fn(decl);
			return decl;
		});
	switch (op.op) {
		case 'replace_unstructured':
			return {
				structuredFromLean: false,
				...(doc.commandWords && { commandWords: doc.commandWords }),
				blocks: [
					{
						id: makeBlockId('pre'),
						kind: 'prelude',
						rawLines: [...op.rawLines],
						typedIn: op.typedIn
					}
				]
			};
		case 'insert_block': {
			const blocks = [...doc.blocks];
			blocks.splice(Math.max(0, Math.min(op.index, blocks.length)), 0, cloneBlock(op.block));
			return { ...doc, blocks };
		}
		case 'delete_block':
			return { ...doc, blocks: doc.blocks.filter((b) => b.id !== op.blockId) };
		case 'replace_block_range': {
			const blocks = [...doc.blocks];
			blocks.splice(op.startIdx, op.deleteCount, ...op.blocks.map(cloneBlock));
			return { ...doc, blocks };
		}
		case 'replace_prose':
			return mapBlock(op.blockId, (b) =>
				b.kind === 'prose'
					? {
							...b,
							lines: [...op.lines],
							rawLeanLines: b.rawLeanLines && editComment(b.rawLeanLines, op.lines)
						}
					: b
			);
		case 'replace_prelude':
			return mapBlock(op.blockId, (b) =>
				b.kind === 'prelude' ? { ...b, rawLines: [...op.rawLines], typedIn: op.typedIn } : b
			);
		case 'rename_decl':
			return mapBlock(op.blockId, (b) =>
				b.kind === 'declaration'
					? {
							...b,
							rawHeaderLines: op.rawHeaderLines,
							englishHeaderLines: b.englishHeaderLines && [
								headerKeywords(b.englishHeaderLines[0]) + op.title,
								...b.englishHeaderLines.slice(1)
							]
						}
					: b
			);
		case 'replace_decl_header':
			return mapBlock(op.blockId, (b) =>
				b.kind === 'declaration'
					? {
							...b,
							...(op.language === 'english' &&
								b.headerLanguage === 'lean' &&
								b.isTermProof && {
									isTermProof: false,
									steps: b.steps.map((st, i) => (i === 0 ? asTactic(st) : st))
								}),
							headerLanguage: op.language,
							preface: op.language === 'english' ? prefaceOf(b) : undefined,
							leanDetails: undefined,
							rawHeaderLines: [...op.rawHeaderLines],
							englishHeaderLines: null,
							englishDoubt: undefined,
							leanHeaderLines: null,
							members: undefined
						}
					: b
			);
		case 'replace_remark':
			return mapDecl(op.blockId, (decl) => {
				const st = findStepNode(decl.steps, op.stepId);
				if (!st) return;
				// A sentence starts its own line, where a comment can go on in one.
				const isComment = ['--', '/-'].some((c) => op.rawLines[0]?.trimStart().startsWith(c));
				if (!isComment) st.joined = undefined;
				st.rawLines = st.joined
					? [op.rawLines[0].trimStart(), ...op.rawLines.slice(1)]
					: [...op.rawLines];
				st.leanLines = null;
				st.englishLines = null;
				st.status = 'pending';
			});
		case 'insert_steps':
			return mapDecl(op.blockId, (decl) => {
				const list = resolveStepList(decl, op.parentPath);
				if (list) spliceSteps(list, Math.max(0, Math.min(op.index, list.length)), 0, op.steps);
				if (!op.overSorry) return;
				if (list === decl.steps) decl.endsUnfinished = false;
				const section = op.parentPath && getStepAtPath(decl.steps, op.parentPath)?.leanSection;
				if (section) section.closer = [];
			});
		case 'delete_steps':
			return mapDecl(op.blockId, (decl) => {
				const list = resolveStepList(decl, op.parentPath);
				if (list) list.splice(op.startIdx, op.deleteCount);
			});
		case 'replace_steps': {
			const blocks = [...doc.blocks];
			const bi = blocks.findIndex((b) => b.id === op.blockId && b.kind === 'declaration');
			if (bi < 0) return doc;
			const decl = cloneBlock(blocks[bi]) as DeclBlock;
			const list = resolveStepList(decl, op.parentPath);
			const before = list?.slice(op.startIdx, op.startIdx + op.deleteCount) ?? [];
			const steps = op.steps.map((s, i) => stillSaying(s, before[i]));
			if (list) spliceSteps(list, op.startIdx, op.deleteCount, steps);
			// English is a proof with steps, so `:=` has to say so.
			const isInWords = op.steps.some((st) => st.language === 'english' && !isBlankStep(st));
			if (decl.isTermProof && decl.headerLanguage === 'lean' && isInWords) {
				decl.isTermProof = false;
				decl.rawHeaderLines = withBy(decl.rawHeaderLines);
			}
			if (op.parentPath?.length && op.steps.some((st) => st.language === 'english')) {
				const parent = getStepAtPath(decl.steps, op.parentPath);
				if (parent?.kind === 'goal' && parent.language === 'lean' && parent.englishLines?.length) {
					parent.language = 'english';
					parent.rawLines = [...parent.englishLines];
					parent.englishLines = null;
					parent.leanLines = null;
					parent.status = 'pending';
				}
			}
			blocks[bi] = decl;
			if (op.trailing?.length) {
				const next = blocks[bi + 1];
				const last = op.trailing.at(-1)!;
				const isOnePrelude = last.kind === 'prelude' && next?.kind === 'prelude';
				blocks.splice(
					bi + 1,
					isOnePrelude ? 1 : 0,
					...(isOnePrelude ? [...op.trailing.slice(0, -1), joinPreludes(last, next)] : op.trailing)
				);
			}
			return { ...doc, blocks };
		}
	}
}

/**
 * A step after an edit, with what Lean has said of the sentences that the edit has not touched. Until Lean answers, that is the best that is known of them,
 * and without it, every letter would take all marks and explanations away from the paragraph around it. It keeps its name, and so do they.
 */
function stillSaying(step: StepNode, before: StepNode | undefined): StepNode {
	const isNew = step.sentences || step.children.some((c) => c.origin === 'generated');
	if (!before?.sentences || isNew || step.language !== 'english' || before === step) return step;
	const [old, text] = [before.rawLines.join('\n'), step.rawLines.join('\n')];
	const most = Math.min(old.length, text.length);
	let start = 0;
	while (start < most && old[start] === text[start]) start++;
	let end = 0;
	while (end < most - start && old.at(-1 - end) === text.at(-1 - end)) end++;
	const placeIn = (all: string, at: number) => {
		const above = all.slice(0, at).split('\n');
		return { line: above.length - 1, character: above.at(-1)!.length };
	};
	const offset = ({ line, character }: { line: number; character: number }) =>
		before.rawLines.slice(0, line).reduce((sum, l) => sum + l.length + 1, character);
	const sentences = before.sentences.flatMap((s) => {
		const [from, to] = [offset(s.from), offset(s.to)];
		const by = text.length - old.length;
		// A sentence without its period is still being written.
		const isBefore = to < start || (to === start && old[to - 1] === '.');
		const isAfter = from >= old.length - end;
		// The edit is in this sentence, which stays where it is: a part can begin with it.
		const isAround = from <= start && to >= old.length - end;
		// Of two spaces after it, nobody can say which one is gone.
		const isOnlySpace = to === start && !old.slice(start, old.length - end).trim();
		if (!isBefore && !isAfter && !isAround && !isOnlySpace) return [];
		return [
			{
				...s,
				from: placeIn(text, isAfter && !isBefore ? from + by : from),
				to: placeIn(text, isBefore || (isOnlySpace && !isAround) ? to : to + by),
				...(!isBefore && !isAfter && { isChanged: true })
			}
		];
	});
	const isHere = (id?: string) => before.sentences!.some((s) => s.leanStepId === id);
	const isKnown = (id?: string) => sentences.some((s) => s.leanStepId === id);
	// What is about a changed sentence is not shown (see `explained`), and what is about a sentence in another step is not touched.
	const details = before.children.filter(
		(c) => c.origin === 'generated' && (isKnown(c.explains) || !isHere(c.explains))
	);
	return sentences.length === 0
		? step
		: { ...step, id: before.id, sentences, children: [...step.children, ...details] };
}

/** The lines for Lean that go above the header when it is in English. */
const prefaceOf = (b: DeclBlock): string[] | undefined =>
	b.headerLanguage === 'english' ? b.preface : b.leanDetails;

/**
 * Edited lines of Document view, with what it does not show of each declaration that is still there. `headers`
 * are the declarations whose headers are among the lines that were there before.
 */
function withPrefaces(lines: TypedLines, headers: DeclBlock[]): TypedLines {
	const isHeader = (l: string) => l.startsWith('distill ');
	const starts = lines.lines.flatMap((l, i) => (isHeader(l) ? [i] : []));
	const shown = (b: DeclBlock) => (b.englishHeaderLines ?? b.rawHeaderLines)[0];
	const out = inOneView([]);
	lines.lines.forEach((text, i) => {
		const nth = starts.indexOf(i);
		const owner =
			nth < 0
				? undefined
				: (headers.find((b) => shown(b) === text) ??
					(starts.length === headers.length ? headers[nth] : undefined));
		for (const line of (owner && prefaceOf(owner)) ?? []) {
			out.lines.push(line);
			out.typedIn.push('english');
			out.isNew.push(false);
		}
		out.lines.push(text);
		out.typedIn.push(lines.typedIn[i]);
		out.isNew.push(lines.isNew[i]);
	});
	return out;
}

interface AtomicViewUnit {
	start: number;
	end: number;
	blockIdx: number;
	kind: ViewLineOwner['kind'];
	stepPath?: StepPath;
	coversSubtree?: boolean;
	/** The only line of the block that this is, where the view shows the source line by line. */
	line?: number;
	/** The line itself, if it is the source as it is written, with everything that is on it. */
	raw?: { text: string; typedIn?: LineOrigin };
}

/** Some lines of the source, and the view that each was typed in. */
interface TypedLines {
	lines: string[];
	typedIn: (LineOrigin | undefined)[];
	/** The lines that were not there before, or were blank. */
	isNew: boolean[];
	/** Pieces that go on in the line above them. */
	joined?: (Joined | undefined)[];
}

const inOneView = (lines: string[], language?: LineOrigin): TypedLines => ({
	lines,
	typedIn: lines.map(() => language),
	isNew: lines.map(() => false)
});

function rawLinesForUnit(doc: BlockDocument, u: AtomicViewUnit): TypedLines {
	const none = inOneView([]);
	if (u.raw) return inOneView([u.raw.text], u.raw.typedIn);
	const b = doc.blocks[u.blockIdx];
	if (!b) return none;
	if (b.kind === 'prelude') {
		if (u.line !== undefined) return inOneView([b.rawLines[u.line]], b.typedIn?.[u.line]);
		return { ...inOneView(b.rawLines), typedIn: b.rawLines.map((_, i) => b.typedIn?.[i]) };
	}
	if (b.kind === 'remark') return inOneView(b.rawLines);
	if (b.kind === 'prose') {
		const raw = sourceOfProse(b);
		return inOneView(u.line === undefined ? raw : [raw[u.line]]);
	}
	if (u.kind === 'header')
		return {
			...inOneView([...(b.preface ?? []), ...b.rawHeaderLines], b.headerLanguage),
			joined: [b.joined]
		};
	const st = u.stepPath && getStepAtPath(b.steps, u.stepPath);
	if (!st) return none;
	if (!u.coversSubtree)
		return {
			...inOneView(st.rawLines, st.language),
			joined: st.rawLines.map((_, i) => (i ? undefined : st.joined))
		};
	const parts: TypedLines[] = [];
	walkAuthoredSteps([st], (c) =>
		parts.push({
			...inOneView(c.rawLines, c.language),
			joined: c.rawLines.map((_, i) => (i ? undefined : c.joined))
		})
	);
	return {
		lines: parts.flatMap((p) => p.lines),
		typedIn: parts.flatMap((p) => p.typedIn),
		isNew: parts.flatMap((p) => p.isNew),
		joined: parts.flatMap((p) => p.joined ?? [])
	};
}

function linesEqual(
	a: string[],
	aStart: number,
	b: string[],
	bStart: number,
	len: number
): boolean {
	if (aStart < 0 || bStart < 0 || aStart + len > a.length || bStart + len > b.length) return false;
	for (let k = 0; k < len; k++) {
		if (a[aStart + k] !== b[bStart + k]) return false;
	}
	return true;
}

/**
 * The line of the view that `text`, now line `line`, was before: the same one, or one that only changed a
 * little. `undefined` if it is new.
 */
function lineBefore(
	proj: ProjectedView,
	line: number,
	deltaLines: number,
	text: string
): ViewLineOwner | undefined {
	const old = [line, line - deltaLines].find((i) => proj.lines[i] === text);
	if (old !== undefined) return proj.owners[old];
	const isEdited = deltaLines === 0 && proj.lines[line]?.trim() !== '';
	return isEdited ? proj.owners[line] : undefined;
}

/**
 * Reconstruct the `.lean` source lines for blocks `[firstBlockIdx, lastBlockIdx]`
 * while preserving the exact authored `rawLines` (`language` + source) of every
 * untouched header, step, remark, prose, or prelude unit outside `[fromLine, toLineExcl)`.
 */
function reconstructRangePreservingUntouched(
	doc: BlockDocument,
	prevProj: ProjectedView,
	newLines: string[],
	deltaLines: number,
	fromLine: number,
	toLineExcl: number,
	firstBlockIdx: number,
	lastBlockIdx: number
): TypedLines {
	let s = fromLine;
	while (
		s > 0 &&
		prevProj.owners[s - 1].blockIdx >= firstBlockIdx &&
		prevProj.owners[s - 1].blockIdx <= lastBlockIdx
	)
		s--;
	// New lines at the end of the document have no line of the view under them.
	let e = Math.min(prevProj.owners.length, Math.max(fromLine + 1, toLineExcl));
	while (
		e < prevProj.owners.length &&
		prevProj.owners[e].blockIdx >= firstBlockIdx &&
		prevProj.owners[e].blockIdx <= lastBlockIdx
	)
		e++;

	const units: AtomicViewUnit[] = [];
	let i = s;
	while (i < e) {
		const o = prevProj.owners[i];
		let j = i + 1;
		// Lines that a view shows as they are written do not depend on each other.
		const isRaw = prevProj.view === 'lean' && o.isRaw && !o.bullet;
		const isLineByLine =
			isRaw || o.kind === 'prelude' || (o.kind === 'prose' && prevProj.view === 'lean');
		while (
			!isLineByLine &&
			j < e &&
			prevProj.owners[j].blockIdx === o.blockIdx &&
			prevProj.owners[j].kind === o.kind &&
			sameStepPath(prevProj.owners[j].stepPath, o.stepPath)
		) {
			j++;
		}
		units.push({
			start: i,
			end: j,
			blockIdx: o.blockIdx,
			kind: o.kind,
			stepPath: o.stepPath,
			coversSubtree: o.coversSubtree,
			line: isLineByLine ? o.lineOffset : undefined,
			raw: isRaw
				? {
						text: prevProj.lines[i],
						typedIn: o.kind === 'header' || o.kind === 'step' ? 'lean' : o.typedIn
					}
				: undefined
		});
		i = j;
	}

	const overlaps = (u: AtomicViewUnit): boolean =>
		fromLine < toLineExcl
			? u.start < toLineExcl && fromLine < u.end
			: u.start < fromLine && fromLine < u.end;

	let firstOv: AtomicViewUnit | undefined;
	let lastOv: AtomicViewUnit | undefined;
	for (const u of units) {
		if (overlaps(u)) {
			if (!firstOv) firstOv = u;
			lastOv = u;
		}
	}

	let editStart = firstOv ? Math.min(fromLine, firstOv.start) : fromLine;
	let editEnd = lastOv ? Math.max(toLineExcl, lastOv.end) : toLineExcl;

	// Tighten editStart / editEnd past any boundary unit whose projected lines were not modified
	for (const u of units) {
		if (u.start === editStart && u.end <= editEnd) {
			const len = u.end - u.start;
			const newEditEnd = editEnd + deltaLines;
			if (
				u.start + len <= newEditEnd &&
				linesEqual(prevProj.lines, u.start, newLines, u.start, len)
			) {
				editStart = u.end;
			}
		}
	}
	for (let idx = units.length - 1; idx >= 0; idx--) {
		const u = units[idx];
		if (u.end === editEnd && u.start >= editStart) {
			const len = u.end - u.start;
			const newUStart = u.start + deltaLines;
			if (newUStart >= editStart && linesEqual(prevProj.lines, u.start, newLines, newUStart, len)) {
				editEnd = u.start;
			}
		}
	}

	const out = inOneView([]);
	const add = (part: TypedLines) => {
		part.lines.forEach((text, i) => {
			const joined = part.joined?.[i];
			if (goesOnFrom(joined, out.lines.at(-1))) {
				out.lines[out.lines.length - 1] += text;
				return;
			}
			out.lines.push(joined ? `  ${text}` : text);
			out.typedIn.push(part.typedIn[i]);
			out.isNew.push(part.isNew[i]);
		});
	};
	for (const u of units) {
		if (u.end <= editStart) add(rawLinesForUnit(doc, u));
	}
	const midEnd = Math.min(newLines.length, Math.max(editStart, editEnd + deltaLines));
	const edited = newLines.slice(editStart, midEnd);
	const before = edited.map((l, k) => lineBefore(prevProj, editStart + k, deltaLines, l));
	// What is left of a line of text after a deletion that starts or ends in it is still a part of that text.
	const isText = (o?: ViewLineOwner) => o?.kind === 'prose';
	const first = fromLine - editStart;
	const top = prevProj.owners[fromLine];
	if (isText(top) && edited[first] && edited[first][0] === prevProj.lines[fromLine][0])
		before[first] ??= top;
	const last = toLineExcl + deltaLines - 1 - editStart;
	const bottom = prevProj.owners[toLineExcl - 1];
	const rest = edited[last];
	if (rest && isText(bottom) && prevProj.lines[toLineExcl - 1].endsWith(rest))
		before[last] = bottom;
	const editedLines: TypedLines = {
		lines: edited,
		typedIn: before.map((o) => (o?.kind === 'prelude' ? o.typedIn : prevProj.view)),
		// `def` can become `definition`, which is a word.
		isNew: before.map(
			(o) =>
				o === undefined ||
				o.kind === 'prose' ||
				(o.kind === 'prelude' && (o.typedIn === 'english' || o.typedIn === 'signs'))
		)
	};
	const headers = units
		.filter((u) => u.kind === 'header' && u.start >= editStart && u.start < editEnd)
		.map((u) => doc.blocks[u.blockIdx])
		.filter((b): b is DeclBlock => b.kind === 'declaration');
	/** The comment that a line belongs to, if it is not just being typed. The view does not show its signs, and it stays a comment. */
	const commentOf = (k: number): string[] | undefined => {
		const owner = before[k];
		const block = owner && doc.blocks[owner.blockIdx];
		return block?.kind === 'prose' ? block.rawLeanLines : undefined;
	};
	const withComments = (typed: TypedLines): TypedLines => {
		const signed = inOneView([]);
		for (let k = 0; k < typed.lines.length;) {
			const raw = commentOf(k);
			let end = k + 1;
			while (raw && end < typed.lines.length && commentOf(end) === raw) end++;
			const lines = typed.lines.slice(k, end);
			const isText = raw && lines.some((l) => l.trim() !== '');
			signed.lines.push(...(isText ? editComment(raw, lines) : lines));
			const count = signed.lines.length - signed.isNew.length;
			signed.typedIn.push(...Array(count).fill(isText ? undefined : typed.typedIn[k]));
			signed.isNew.push(...Array(count).fill(isText ? false : typed.isNew[k]));
			k = end;
		}
		return signed;
	};
	const signedLines = prevProj.view === 'english' ? withComments(editedLines) : editedLines;
	add(prevProj.view === 'english' ? withPrefaces(signedLines, headers) : signedLines);
	for (const u of units) {
		if (u.start >= editEnd) add(rawLinesForUnit(doc, u));
	}
	return out;
}

function sliceOwnedRange(
	prevProj: ProjectedView,
	newLines: string[],
	deltaLines: number,
	fromLine: number,
	toLineExcl: number,
	pred: (o: ViewLineOwner) => boolean
): { start: number; slice: string[] } {
	let s = fromLine;
	while (s > 0 && pred(prevProj.owners[s - 1])) s--;
	let e = Math.max(fromLine + 1, toLineExcl);
	while (e < prevProj.owners.length && pred(prevProj.owners[e])) e++;
	return {
		start: s,
		slice: newLines.slice(s, Math.min(newLines.length, Math.max(s, e + deltaLines)))
	};
}

/** The view and its edited lines without the bullets of sections, which are not part of any step. */
function withoutBullets(
	proj: ProjectedView,
	edited: string[],
	change: ViewChange
): { prevProj: ProjectedView; newLines: string[] } {
	if (!proj.owners.some((o) => o.bullet)) return { prevProj: proj, newLines: edited };
	const strip = (line: string, bullet: string) =>
		line.startsWith(bullet) ? ' '.repeat(bullet.length) + line.slice(bullet.length) : line;
	const lines = proj.lines.map((l, i) => strip(l, proj.owners[i].bullet ?? ''));
	const added = edited.length - proj.lines.length;
	const newLines = [...edited];
	proj.owners.forEach(({ bullet }, i) => {
		const at = i < change.toLineExclusive ? i : i + added;
		if (bullet && newLines[at] !== undefined) newLines[at] = strip(newLines[at], bullet);
	});
	return { prevProj: { ...proj, lines, text: lines.join('\n') }, newLines };
}

/** The lines of `before` between `from` and `to` that are different in `after`, as `[start, end)`. */
function changedRange(
	before: string[],
	after: string[],
	from: number,
	to: number
): [number, number] {
	const added = after.length - before.length;
	let start = from;
	let end = Math.max(from, to);
	while (start < end && start < end + added && before[start] === after[start]) start++;
	while (end > start && end + added > start && before[end - 1] === after[end + added - 1]) end--;
	return [start, end];
}

/**
 * The blocks of an edit that has to do with a line of several pieces. Such a line is edited as it is written,
 * and Lean says again what is on it. `undefined` if the edit is away from these lines.
 */
function blocksInLine(
	{ owners }: ProjectedView,
	from: number,
	to: number
): [first: number, last: number] | undefined {
	const allOf = (o: ViewLineOwner) => [o, ...(o.others ?? [])];
	const shared = owners.filter((o) => o.others?.length);
	if (shared.length === 0) return undefined;
	const touched = owners.slice(from, Math.max(to, from + 1)).flatMap(allOf);
	/** One of them is in the other, or they are the same. */
	const areRelated = (a: ViewLineOwner, b: ViewLineOwner) => {
		if (a.blockIdx !== b.blockIdx) return false;
		if (!a.stepPath || !b.stepPath) return a.kind === b.kind && !a.stepPath && !b.stepPath;
		const n = Math.min(a.stepPath.length, b.stepPath.length);
		return a.stepPath.slice(0, n).every((x, i) => x === b.stepPath![i]);
	};
	if (!shared.some((s) => allOf(s).some((p) => touched.some((t) => areRelated(p, t)))))
		return undefined;
	let [first, last] = [
		Math.min(...touched.map((o) => o.blockIdx)),
		Math.max(...touched.map((o) => o.blockIdx))
	];
	for (let before = -1; before !== last - first;) {
		before = last - first;
		for (const s of shared) {
			const blocks = allOf(s).map((o) => o.blockIdx);
			if (!blocks.some((b) => b >= first && b <= last)) continue;
			first = Math.min(first, ...blocks);
			last = Math.max(last, ...blocks);
		}
	}
	return [first, last];
}

/**
 * The source after an edit of lines that Code view shows as they are written: exactly this text, whatever is
 * on the lines. `undefined` if the edit has to do with other lines.
 */
function sourceAfterEdit(
	doc: BlockDocument,
	proj: ProjectedView,
	change: ViewChange
): { lines: string[]; from: number; to: number } | undefined {
	const edited = change.fullText.split('\n');
	const [from, to] = changedRange(proj.lines, edited, 0, proj.lines.length);
	const near = proj.owners.slice(Math.max(0, from - 1), Math.max(to, from) + 1);
	if (near.length === 0 || near.some((o) => !o.isRaw || o.bullet)) return undefined;
	const source = serializeBlocks(doc).split('\n');
	const isLast = to >= proj.lines.length;
	const start = from < proj.owners.length ? proj.owners[from].hybridLine : source.length;
	const end = isLast ? source.length : proj.owners[to].hybridLine;
	const inSource = source.slice(start, end);
	if (inSource.length !== to - from || inSource.some((l, i) => l !== proj.lines[from + i]))
		return undefined;
	const now = edited.slice(from, to + edited.length - proj.lines.length);
	return { lines: [...source.slice(0, start), ...now, ...source.slice(end)], from: start, to: end };
}

/**
 * The definition that is written in Lean, if Document view shows it in English and its last line is right above `line`. What is
 * typed below that belongs to it if it is indented: one more law of a group.
 */
function definitionAbove(
	doc: BlockDocument,
	{ owners }: ProjectedView,
	line: number
): { block: DeclBlock; idx: number } | undefined {
	const above = owners[line - 1];
	if (above?.kind !== 'header' || owners[line]?.blockId === above.blockId) return undefined;
	const block = doc.blocks[above.blockIdx];
	const isDefinition =
		block?.kind === 'declaration' &&
		block.headerLanguage === 'lean' &&
		block.englishHeaderLines !== null &&
		block.steps.length === 0 &&
		['definition', 'structure', 'inductive'].includes(block.role ?? '');
	return isDefinition ? { block, idx: above.blockIdx } : undefined;
}

/** Map a change of a view through the owners of its lines into a single typed `BlockOp`. */
export function mapViewChangeToOp(
	doc: BlockDocument,
	view: StepLanguage,
	shownProj: ProjectedView,
	change: ViewChange
): BlockOp | null {
	const op = opFor(doc, view, shownProj, change);
	if (!op || view !== 'lean' || op.op === 'replace_unstructured') return op;
	const wanted = sourceAfterEdit(doc, shownProj, change);
	if (!wanted || serializeBlocks(applyBlockOp(doc, op)) === wanted.lines.join('\n')) return op;
	// The document would not have what the author typed, so it starts again from that text.
	const languages = sourceLines(doc).flatMap((l, i, all) =>
		i > 0 && goesOnFrom(l.joined, all[i - 1].text) ? [] : [l.language]
	);
	const added = wanted.lines.length - languages.length;
	return {
		op: 'replace_unstructured',
		rawLines: wanted.lines,
		typedIn: wanted.lines.map((_, i) =>
			i < wanted.from ? languages[i] : i < wanted.to + added ? 'lean' : languages[i - added]
		)
	};
}

/**
 * Whether an edit only changes spaces in lines that are a translation. What they translate stays as it is, so there is
 * nothing to do before something is written.
 */
function isOnlySpacing(proj: ProjectedView, change: ViewChange): boolean {
	const edited = change.fullText.split('\n');
	if (edited.length !== proj.lines.length) return false;
	const words = (l: string) => l.split(' ').filter(Boolean).join(' ');
	// In a text or a name such as «a b», which can go over several lines, a space is a letter like any other.
	const withLiterals = new Set(
		proj.lines.flatMap((l, i) =>
			['"', '«'].some((c) => (l + edited[i]).includes(c)) ? [proj.owners[i].blockId] : []
		)
	);
	return edited.every(
		(l, i) =>
			l === proj.lines[i] ||
			(!proj.owners[i].isRaw &&
				['header', 'step'].includes(proj.owners[i].kind) &&
				!withLiterals.has(proj.owners[i].blockId) &&
				words(l) === words(proj.lines[i]))
	);
}

function opFor(
	doc: BlockDocument,
	view: StepLanguage,
	shownProj: ProjectedView,
	change: ViewChange
): BlockOp | null {
	if (change.fullText === shownProj.text) return null;
	if (change.fullText.trim().length === 0) return { op: 'replace_unstructured', rawLines: [''] };
	if (view === 'english' && isOnlySpacing(shownProj, change)) return null;
	const { prevProj, newLines } = withoutBullets(shownProj, change.fullText.split('\n'), change);

	const isStale =
		change.oldLineCount !== undefined && change.oldLineCount !== prevProj.lines.length;
	const total = prevProj.owners.length;
	// Pressing Enter at the end of a line does not change that line.
	const [changedFrom, toLineExcl] = changedRange(
		prevProj.lines,
		newLines,
		isStale ? 0 : Math.max(0, Math.min(change.fromLine, total)),
		isStale ? total : Math.max(0, Math.min(change.toLineExclusive, total))
	);
	const deltaLines = newLines.length - prevProj.lines.length;
	// New lines between two blocks go on from the block above, not into the header below.
	const above = prevProj.owners[changedFrom - 1];
	const isBetweenBlocks =
		changedFrom === toLineExcl &&
		above !== undefined &&
		(changedFrom < total
			? above.blockId !== prevProj.owners[changedFrom].blockId
			: view === 'english' && above.kind === 'prose');
	const fromLine = isBetweenBlocks && above.kind !== 'header' ? changedFrom - 1 : changedFrom;
	const { bullet, blockId: sectionBlock, stepPath } = prevProj.owners[fromLine] ?? {};
	if (fromLine === toLineExcl && bullet && sectionBlock && stepPath) {
		// A new line above a `·` is not in the section that the `·` opens, but above it.
		const section = stepPath.slice(0, -(bullet.split('·').length - 1));
		return {
			op: 'insert_steps',
			blockId: sectionBlock,
			parentPath: section.slice(0, -1),
			index: section.at(-1)!,
			steps: linesToAuthoredSteps(newLines.slice(fromLine, fromLine + deltaLines), 'ed', view),
			overSorry: false
		};
	}
	// The new lines were typed in this view, and the others stay as they were.
	const typedInRange = (start: number, count: number) =>
		Array.from({ length: count }, (_, i): LineOrigin | undefined => {
			const line = start + i;
			if (line < fromLine) return prevProj.owners[line]?.typedIn;
			if (line >= toLineExcl + deltaLines) return prevProj.owners[line - deltaLines]?.typedIn;
			const before = lineBefore(prevProj, line, deltaLines, newLines[line]);
			return before?.kind === 'prelude' ? before.typedIn : view;
		});
	/** The source of some blocks with the change in it. What the change does not touch stays as written. */
	const editedSource = (from: BlockDocument, first: number, last: number): TypedLines =>
		reconstructRangePreservingUntouched(
			from,
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			first,
			last
		);
	/** What can be a command here */
	const vocabulary = {
		commandWords: commandWordsOf(doc),
		hasOtherWords: view === 'english' && mayHaveOtherWords(doc, newLines)
	};
	/** What is typed under `above`, as blocks */
	const newBlocks = (lines: string[], blocks: DocBlock[], lineAbove?: string) => {
		const above = endOf(blocks, commandWordsOf(doc));
		if (lineAbove?.trim() === '') above.pass('', false);
		return parseTopLevelBlocks(lines, {
			isNewWords: view === 'english',
			typedIn: lines.map(() => view),
			...vocabulary,
			above
		});
	};
	/** What takes the place of a block of prose under `above` when some of its lines change in Document view */
	const editedProse = (prose: ProseBlock, above: DocBlock[]): DocBlock[] => {
		const { slice } = sliceOwnedRange(
			prevProj,
			newLines,
			deltaLines,
			fromLine,
			toLineExcl,
			(o) => o.blockId === prevProj.owners[fromLine].blockId
		);
		// Words that are just being typed can become anything.
		if (!prose.rawLeanLines) return newBlocks(slice, above);
		const isBlank = (l: string) => l.trim() === '';
		const blanksAtEnd = (lines: string[]) =>
			lines.length - 1 - lines.findLastIndex((l) => !isBlank(l));
		// New empty lines at the end are no part of the comment, so that what comes next can be anything.
		const isInBlock = linesInsideBlocks(slice).at(-1);
		const added = isInBlock ? 0 : Math.max(0, blanksAtEnd(slice) - blanksAtEnd(prose.lines));
		const lines = slice.slice(0, slice.length - added);
		if (lines.every(isBlank)) return newBlocks(slice, above);
		return [
			{
				...prose,
				id: makeBlockId('prose'),
				lines,
				rawLeanLines: editComment(prose.rawLeanLines, lines)
			},
			...newBlocks(slice.slice(lines.length), [])
		];
	};
	const proseIdx = prevProj.owners[fromLine]?.blockIdx;
	const isWithinProse =
		view === 'english' &&
		prevProj.owners
			.slice(fromLine, Math.max(toLineExcl, fromLine + 1))
			.every((o) => o.kind === 'prose' && o.blockIdx === proseIdx);
	if (!doc.structuredFromLean) {
		// The view does not show all of the source, such as the signs around a comment, so only the lines
		// that changed come from the view.
		const touched = new Set(
			prevProj.owners.slice(fromLine, Math.max(toLineExcl, fromLine + 1)).map((o) => o.blockIdx)
		);
		const parsed: BlockDocument = {
			structuredFromLean: true,
			blocks: unstructuredBlocks(doc).map((b, i) =>
				b.kind === 'prose' && !b.rawLeanLines && !touched.has(i) ? settled(b) : b
			)
		};
		const prose = isWithinProse ? parsed.blocks[proseIdx] : undefined;
		let blocks: DocBlock[];
		if (prose?.kind === 'prose')
			blocks = parsed.blocks.toSpliced(
				proseIdx,
				1,
				...editedProse(prose, parsed.blocks.slice(0, proseIdx))
			);
		else {
			const source = editedSource(parsed, 0, parsed.blocks.length - 1);
			blocks = parseTopLevelBlocks(source.lines, {
				isNewWords: view === 'english' && source.isNew,
				typedIn: source.typedIn,
				...vocabulary
			});
		}
		const written = blocks.flatMap(linesOfBlock);
		return {
			op: 'replace_unstructured',
			rawLines: written.map((l) => l.text),
			typedIn: written.map((l) => l.origin)
		};
	}
	const sliceOwned = (pred: (o: ViewLineOwner) => boolean) =>
		sliceOwnedRange(prevProj, newLines, deltaLines, fromLine, toLineExcl, pred);
	const replaceRange = (first: number, last: number) => {
		const slice = editedSource(doc, first, last);
		return {
			op: 'replace_block_range' as const,
			startIdx: first,
			deleteCount: last - first + 1,
			blocks: parseTopLevelBlocks(slice.lines, {
				isNewWords: view === 'english' && slice.isNew,
				typedIn: slice.typedIn,
				...vocabulary,
				above: endOf(doc.blocks.slice(0, first), commandWordsOf(doc))
			})
		};
	};

	const definition = view === 'english' ? definitionAbove(doc, prevProj, changedFrom) : undefined;
	if (definition) {
		const typed = newLines.slice(changedFrom, toLineExcl + deltaLines);
		const isBlank = (l: string) => l.trim() === '';
		const under = prevProj.owners.slice(changedFrom, toLineExcl);
		const isNewLine = under.every(
			(o, i) => o.kind === 'prelude' && isBlank(prevProj.lines[changedFrom + i])
		);
		if (isNewLine && typed[0]?.trim() && leadingWhitespace(typed[0]) !== '') {
			if (definition.block.englishDoubt) return null;
			const changed = applyOp(doc, {
				op: 'replace_decl_header',
				blockId: definition.block.id,
				language: 'english',
				rawHeaderLines: [...(definition.block.englishHeaderLines ?? []), ...typed]
			}).blocks[definition.idx];
			const next = doc.blocks[definition.idx + 1];
			const rest =
				under.length > 0 && next?.kind === 'prelude'
					? [
							{
								...next,
								rawLines: next.rawLines.slice(under.length),
								typedIn: next.typedIn?.slice(under.length)
							}
						].filter((b) => b.rawLines.length > 0)
					: [];
			return {
				op: 'replace_block_range',
				startIdx: definition.idx,
				deleteCount: under.length > 0 ? 2 : 1,
				blocks: [changed, ...rest]
			};
		}
	}

	if (fromLine >= prevProj.owners.length) {
		return {
			op: 'replace_block_range',
			startIdx: doc.blocks.length,
			deleteCount: 0,
			blocks: newBlocks(newLines.slice(prevProj.lines.length), doc.blocks)
		};
	}

	if (view === 'lean') {
		const range = blocksInLine(prevProj, fromLine, toLineExcl);
		if (range) return replaceRange(...range);
	}

	if (isBetweenBlocks && above.kind === 'header') {
		return {
			op: 'replace_block_range',
			startIdx: above.blockIdx + 1,
			deleteCount: 0,
			blocks: newBlocks(
				newLines.slice(fromLine, fromLine + deltaLines),
				doc.blocks.slice(0, above.blockIdx + 1)
			)
		};
	}

	const touched =
		toLineExcl > fromLine
			? prevProj.owners.slice(fromLine, toLineExcl)
			: [prevProj.owners[Math.min(fromLine, prevProj.owners.length - 1)]];
	const blockIds = new Set(touched.map((o) => o.blockId));
	if (blockIds.size !== 1) {
		const firstIdx = Math.min(...touched.map((o) => o.blockIdx));
		const lastIdx = Math.max(...touched.map((o) => o.blockIdx));
		return replaceRange(firstIdx, lastIdx);
	}

	const blockId = touched[0].blockId;
	const target = doc.blocks.find((b) => b.id === blockId);
	// Every line of a view belongs to a block of the document that it shows.
	if (!target) return null;

	const replaceThisBlock = (blocks: DocBlock[]): BlockOp => ({
		op: 'replace_block_range',
		startIdx: touched[0].blockIdx,
		deleteCount: 1,
		blocks
	});
	if (target.kind === 'prose' && touched.every((o) => o.kind === 'prose')) {
		// Code view shows the comment as it is written, and with an edit it can stop being one.
		if (view === 'lean') return replaceRange(touched[0].blockIdx, touched[0].blockIdx);
		const blocks = editedProse(target, doc.blocks.slice(0, touched[0].blockIdx));
		if (blocks.length === 0) return { op: 'delete_block', blockId };
		const [only] = blocks;
		if (blocks.length === 1 && only.kind === 'prose' && !only.rawLeanLines === !target.rawLeanLines)
			return { op: 'replace_prose', blockId, lines: only.lines };
		return replaceThisBlock(blocks);
	}
	if (target.kind === 'prelude' && touched.every((o) => o.kind === 'prelude')) {
		const { start, slice } = sliceOwned((o) => o.blockId === blockId && o.kind === 'prelude');
		const typedIn = typedInRange(start, slice.length);
		if (view === 'english') {
			// New words among the code are blocks of their own.
			const parsed = replaceRange(touched[0].blockIdx, touched[0].blockIdx);
			const [only] = parsed.blocks;
			if (parsed.blocks.length !== 1 || only.kind !== 'prelude') return parsed;
			return { op: 'replace_prelude', blockId, rawLines: only.rawLines, typedIn: only.typedIn };
		}
		return { op: 'replace_prelude', blockId, rawLines: slice, typedIn };
	}
	if (target.kind !== 'declaration') return replaceRange(touched[0].blockIdx, touched[0].blockIdx);

	const singleStepId = (kind: ViewLineOwner['kind']) =>
		touched[0].stepId && touched.every((o) => o.kind === kind && o.stepId === touched[0].stepId)
			? touched[0].stepId
			: undefined;

	if (touched.every((o) => o.kind === 'header')) {
		const { slice } = sliceOwned((o) => o.blockId === blockId && o.kind === 'header');
		const shown = target.kind === 'declaration' ? target.englishHeaderLines : null;
		if (view === 'english' && shown && target.kind === 'declaration') {
			const keywords = headerKeywords(shown[0]);
			const isTitleOnly =
				slice.length === shown.length &&
				slice[0].startsWith(keywords) &&
				slice.slice(1).every((l, i) => l === shown[i + 1]);
			const title = slice[0].slice(keywords.length);
			if (isTitleOnly && title.trim()) {
				const name = target.declName.split('.').at(-1) ?? '';
				const others = doc.blocks.filter((b) => b.id !== blockId).flatMap(linesOfBlock);
				const isUsedElsewhere = others.some((l) => hasName(l.text, name));
				const rawHeaderLines = withTitle(target.rawHeaderLines, title, isUsedElsewhere);
				if (rawHeaderLines) return { op: 'rename_decl', blockId, title, rawHeaderLines };
			}
		}
		// English that is not known to be the same declaration never takes its place.
		if (view === 'english' && target.englishDoubt) return null;
		return { op: 'replace_decl_header', blockId, language: view, rawHeaderLines: slice };
	}
	const remarkStepId = singleStepId('remark');
	if (remarkStepId) {
		const { slice } = sliceOwned(
			(o) => o.blockId === blockId && o.kind === 'remark' && o.stepId === remarkStepId
		);
		const ind = findStepNode(target.steps, remarkStepId)?.indent ?? '  ';
		return {
			op: 'replace_remark',
			blockId,
			stepId: remarkStepId,
			rawLines: slice.map((l) => (l.startsWith(' ') || l.startsWith('\t') ? l : `${ind}${l}`))
		};
	}

	// Typing over the closing `sorry` of an unfinished proof or section adds steps to it. Until there
	// is something to add, the document is unchanged.
	const isPlaceholder = (o: ViewLineOwner) =>
		view === 'lean' &&
		o.blockId === blockId &&
		o.kind === 'step' &&
		!o.stepPath &&
		o.stepId === touched[0].stepId;
	if (touched.every(isPlaceholder)) {
		const section = touched[0].stepId && findStepWithPath(target.steps, touched[0].stepId);
		const parentPath = section ? section.path : [];
		// The rest of the closing lines stay as they are.
		const isInsertion = fromLine === toLineExcl;
		const steps = linesToAuthoredSteps(
			newLines.slice(fromLine, toLineExcl + deltaLines),
			'ins',
			'lean',
			parentPath.length,
			isInsertion
		);
		const siblings = section ? section.node.children : target.steps;
		const index = siblings.filter((st) => st.origin === 'authored').length;
		return steps.length > 0
			? { op: 'insert_steps', blockId, parentPath, index, steps, overSorry: !isInsertion }
			: null;
	}

	const isStepOwner = (o: ViewLineOwner) =>
		o.blockId === blockId && (o.kind === 'step' || o.kind === 'remark');
	const stepOwners = touched.filter((o) => isStepOwner(o) && o.stepPath !== undefined);
	const parentPath = stepOwners[0]?.stepPath?.slice(0, -1) ?? [];
	const sameParent =
		stepOwners.length > 0 &&
		stepOwners.every((o) => sameStepPath(o.stepPath!.slice(0, -1), parentPath));
	if (stepOwners.length !== touched.length || !sameParent) {
		return replaceRange(touched[0].blockIdx, touched[0].blockIdx);
	}

	const parentList = resolveStepList(target, parentPath) ?? [];
	const depth = parentPath.length;
	const childIdxOf = (o: ViewLineOwner): number | undefined =>
		o.stepPath &&
		o.stepPath.length === depth + 1 &&
		sameStepPath(o.stepPath.slice(0, depth), parentPath)
			? o.stepPath[depth]
			: undefined;

	let minIdx = Math.min(...stepOwners.map((o) => o.stepPath![depth]));
	let maxIdx = Math.max(...stepOwners.map((o) => o.stepPath![depth]));
	let { start: sStart, slice: editedSlice } = sliceOwned((o) => {
		const ci = isStepOwner(o) ? childIdxOf(o) : undefined;
		return ci !== undefined && ci >= minIdx && ci <= maxIdx;
	});

	// Preserve untouched boundary steps when pasting/inserting lines adjacent to an unchanged step
	while (minIdx <= maxIdx) {
		let uEnd = sStart;
		while (
			uEnd < prevProj.owners.length &&
			isStepOwner(prevProj.owners[uEnd]) &&
			childIdxOf(prevProj.owners[uEnd]) === minIdx
		)
			uEnd++;
		const uLen = uEnd - sStart;
		const leadEq =
			uLen > 0 &&
			editedSlice.length >= uLen &&
			linesEqual(prevProj.lines, sStart, editedSlice, 0, uLen);
		if (leadEq && (editedSlice.length > uLen || minIdx < maxIdx)) {
			editedSlice = editedSlice.slice(uLen);
			sStart = uEnd;
			minIdx++;
			continue;
		}
		break;
	}
	let sEnd = sStart;
	while (sEnd < prevProj.owners.length && isStepOwner(prevProj.owners[sEnd])) {
		const ci = childIdxOf(prevProj.owners[sEnd]);
		if (ci === undefined || ci > maxIdx) break;
		sEnd++;
	}
	while (maxIdx >= minIdx) {
		let uStart = sEnd;
		while (
			uStart > sStart &&
			isStepOwner(prevProj.owners[uStart - 1]) &&
			childIdxOf(prevProj.owners[uStart - 1]) === maxIdx
		)
			uStart--;
		const uLen = sEnd - uStart;
		const trailEq =
			uLen > 0 &&
			editedSlice.length >= uLen &&
			linesEqual(prevProj.lines, uStart, editedSlice, editedSlice.length - uLen, uLen);
		if (trailEq && (editedSlice.length > uLen || maxIdx > minIdx)) {
			editedSlice = editedSlice.slice(0, editedSlice.length - uLen);
			sEnd = uStart;
			maxIdx--;
			continue;
		}
		break;
	}

	const isLastInDecl = !prevProj.owners.slice(sEnd).some((o) => o.blockId === blockId && o.stepId);

	// If a column-0 declaration/prose line was pasted in the middle of a declaration,
	// route through replace_block_range while preserving untouched steps before and after.
	if (!isLastInDecl && editedSlice.some((l) => l.length > 0 && leadingWhitespace(l).length === 0)) {
		return replaceRange(touched[0].blockIdx, touched[0].blockIdx);
	}

	// Split trailing blank or column-0 lines after the final step into blocks of their own
	let stepLines = editedSlice;
	let trailing: string[] = [];
	if (isLastInDecl) {
		const col0Idx = editedSlice.findIndex(
			(l, idx) => idx > 0 && l.length > 0 && leadingWhitespace(l).length === 0
		);
		if (col0Idx > 0) {
			stepLines = editedSlice.slice(0, col0Idx);
			trailing = editedSlice.slice(col0Idx);
			// The step stays as it was, and only what is under it is new.
			const before = sEnd - sStart;
			if (before > 0 && linesEqual(prevProj.lines, sStart, stepLines, 0, before)) {
				const declIdx = doc.blocks.findIndex((b) => b.id === blockId);
				const added = [...stepLines.slice(before), ...trailing];
				return {
					op: 'replace_block_range',
					startIdx: declIdx + 1,
					deleteCount: 0,
					blocks: newBlocks(added, doc.blocks.slice(0, declIdx + 1), stepLines.at(-1))
				};
			}
		} else {
			let trimEnd = editedSlice.length;
			while (trimEnd > 0 && editedSlice[trimEnd - 1].trim().length === 0) trimEnd--;
			if (trimEnd < editedSlice.length) {
				stepLines = editedSlice.slice(0, trimEnd);
				trailing = editedSlice.slice(trimEnd);
			}
		}
	}

	const replacementSteps = linesToAuthoredSteps(stepLines, 'ed', view, depth);
	const isHiddenInLean = (st: StepNode) =>
		view === 'lean' && st.language === 'english' && st.leanLines !== null && !st.leanLines.length;
	const sliceSteps = parentList.slice(minIdx, maxIdx + 1);
	let lead = 0;
	while (lead < sliceSteps.length && isHiddenInLean(sliceSteps[lead])) lead++;
	let trail = 0;
	while (trail < sliceSteps.length - lead && isHiddenInLean(sliceSteps.at(-1 - trail)!)) trail++;

	// The steps under the last of these are below the edited lines, so they stay, also if the line that
	// they are under is gone.
	const isWhole = stepOwners.some((o) => o.coversSubtree && childIdxOf(o) === maxIdx);
	const below = isWhole ? undefined : parentList[maxIdx]?.children;
	const kept = maxIdx >= minIdx ? (below ?? []).filter((c) => c.origin === 'authored') : [];
	const last = replacementSteps.at(-1);
	if (last && kept.length > 0)
		replacementSteps[replacementSteps.length - 1] = { ...last, children: kept };
	const finalSteps: StepNode[] = [
		...sliceSteps.slice(0, lead),
		...replacementSteps,
		...(last ? [] : kept),
		...(trail > 0 ? sliceSteps.slice(sliceSteps.length - trail) : [])
	];

	const opParent = parentPath.length > 0 ? parentPath : undefined;
	if (finalSteps.length === 0 && !trailing.length) {
		return {
			op: 'delete_steps',
			blockId,
			parentPath: opParent,
			startIdx: minIdx,
			deleteCount: maxIdx - minIdx + 1
		};
	}
	return {
		op: 'replace_steps',
		blockId,
		parentPath: opParent,
		startIdx: minIdx,
		deleteCount: maxIdx - minIdx + 1,
		steps: finalSteps,
		trailing: trailing.length
			? newBlocks(trailing, doc.blocks.slice(0, touched[0].blockIdx + 1), stepLines.at(-1))
			: undefined
	};
}
