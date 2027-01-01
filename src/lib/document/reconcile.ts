import type {
	ProofPart,
	Diagnostic,
	DocumentInspection,
	InteractiveDecl,
	InteractiveStep,
	TextPart
} from '$lib/lean/client';
import {
	cloneBlockDocument,
	leadingWhitespace,
	makeBlockId,
	getDeclBlocks,
	walkAuthoredSteps,
	type BlockDocument,
	type DeclBlock,
	type DocBlock,
	type LeanSection,
	type StepKind,
	type StepLanguage,
	type SaidPart,
	type SentencePlace,
	type StepNode,
	type StepPath,
	type StepStatus
} from './types.ts';
import {
	computeBlockLineSpans,
	parseTopLevelBlocks,
	serializeBlocks,
	sourceLines,
	type SourceLine
} from './serialize.ts';
import {
	cutIntoPieces,
	cutsFor,
	declInPieces,
	goesOnFrom,
	linesOfPieces,
	pieceAt,
	withoutGenerated,
	type Joined,
	type Place
} from './pieces.ts';

export const sanitizeEnglishText = (s: string): string =>
	s.includes('sorryAx') ? 'Proof incomplete (sorry).' : s;

const flattenTextParts = (parts: TextPart[]): string =>
	parts
		.map((p) =>
			p.kind === 'text' ? p.text : p.kind === 'atom' ? flattenTextParts(p.children) : p.text
		)
		.join('');

/** The words that Document view shows for a step. */
const textOf = (step: InteractiveStep): TextPart[] => step.sourceText ?? step.text ?? [];

/** What Lean says in several steps, one below the other. */
const joinTexts = (steps: InteractiveStep[]): TextPart[] =>
	steps.flatMap((s, i) => [...(i ? [{ kind: 'text' as const, text: '\n' }] : []), ...textOf(s)]);

const hasAdmittedStep = (step: InteractiveStep): boolean =>
	Boolean(step.admitted || step.kind === 'gap' || step.children?.some(hasAdmittedStep));

const isSamePlace = (a: SentencePlace, b: SentencePlace): boolean =>
	(['from', 'to'] as const).every(
		(end) => a[end].line === b[end].line && a[end].character === b[end].character
	);
const isAuthoredVisible = (s: InteractiveStep) => s.origin !== 'generated' && !s.folded;

function maxStepSpanEnd(steps: InteractiveStep[], init: number): number {
	let mx = init;
	for (const s of steps) {
		if (!isAuthoredVisible(s)) continue;
		for (const sp of s.leanSpans) mx = Math.max(mx, sp.endLine);
		if (s.children?.length) mx = maxStepSpanEnd(s.children, mx);
	}
	return mx;
}

function minAuthoredSpanStart(steps: InteractiveStep[]): number | undefined {
	let mn: number | undefined;
	for (const s of steps) {
		if (!isAuthoredVisible(s)) continue;
		for (const sp of s.leanSpans) mn = mn === undefined ? sp.startLine : Math.min(mn, sp.startLine);
	}
	return mn;
}

function deriveStepStatus(
	errMsg: string | undefined,
	partial: boolean,
	admitted: boolean,
	vga: number[]
): StepStatus {
	if (errMsg || partial) return 'error';
	if (admitted) return 'admitted';
	return vga.length > 0 ? 'verified_given_admitted' : 'verified';
}

function makeGeneratedDetail(
	id: string,
	kind: StepKind,
	englishText: string,
	leanTactic: string,
	children: StepNode[],
	hasExpansion: boolean,
	richText?: TextPart[]
): StepNode {
	return {
		id,
		origin: 'generated',
		kind,
		language: 'english',
		status: 'verified',
		rawLines: [],
		indent: '  ',
		nestingDepth: 1,
		englishLines: [englishText],
		leanLines: leanTactic ? [leanTactic] : null,
		children,
		hasExpansion,
		richText
	};
}

/** Steps of Lean that are said on the lines of one node, each with the last line that says it. */
interface SaidStep {
	step: InteractiveStep;
	depth: number;
	firstLine: number;
	lastLine: number;
}

/**
 * What is said on lines of its own, in Lean's order. `depth` is how far a step is inside the others.
 */
function sayInOrder(
	steps: Array<{ step: InteractiveStep; depth: number }>,
	indent: string
): { lines: string[]; said: SaidStep[] } {
	const lines: string[] = [];
	const said = steps.map(({ step, depth }) => {
		const firstLine = lines.length;
		lines.push(...formatIndentedEnglish([step], indent + '  '.repeat(depth), true));
		return { step, depth, firstLine, lastLine: lines.length - 1 };
	});
	return { lines, said };
}

/** The steps, each followed by those inside it. */
const inOrder = (
	steps: InteractiveStep[],
	depth = 0
): Array<{ step: InteractiveStep; depth: number }> =>
	steps
		.filter(isAuthoredVisible)
		.flatMap((step) => [{ step, depth }, ...inOrder(step.children ?? [], depth + 1)]);

const isEnglishStep = (step: InteractiveStep): boolean => step.sourceMode === 'english';

/** The step is not proved, or Distill cannot explain it. */
const isOpenStep = (step: InteractiveStep): boolean =>
	hasAdmittedStep(step) || UNEXPLAINED.has(step.kind);

const partsOf = (said: SaidStep[]): SaidPart[] | undefined =>
	said.some((s) => s.depth > 0)
		? said
				.filter((s) => s.lastLine >= s.firstLine)
				.map((s) => ({
					from: s.firstLine,
					to: s.lastLine,
					depth: s.depth,
					isOpen: isOpenStep(s.step)
				}))
		: undefined;

const startLineOf = (step: InteractiveStep): number =>
	Math.min(...step.leanSpans.map((sp) => sp.startLine));

/** "We show that P.", which says nothing of how. */
const announces = ({ step }: SaidStep) =>
	step.kind === 'goal' && !step.children?.some(isAuthoredVisible);

/** A detail as Lean sent it, with those inside it. */
export function detailNode(c: InteractiveStep, fid: string): StepNode | null {
	const eng = (c.englishSource ?? '').trim() || flattenTextParts(textOf(c)).trim();
	const lean = (c.leanSource ?? '').trim();
	if (!eng && !lean) return null;
	const kids = (c.children ?? [])
		.map((g, gi) => detailNode(g, `${fid}_${gi}`))
		.filter((x): x is StepNode => x !== null);
	const node = makeGeneratedDetail(
		c.id || fid,
		c.kind,
		eng || lean,
		lean,
		kids,
		Boolean(c.hasExpansion || kids.length > 0),
		textOf(c)
	);
	return { ...node, isRead: c.isRead, isCovering: c.isCovering };
}

const allSteps = (steps: InteractiveStep[]): InteractiveStep[] =>
	steps.flatMap((s) => [s, ...allSteps((s.children ?? []).filter(isAuthoredVisible))]);

/** The sentence that a detail is about, if it is not the one that it was found with: what ends a case is found when the next one begins. */
const aboutOf = (detail: InteractiveStep, step: InteractiveStep, all: InteractiveStep[]) => {
	const [span] = detail.leanSpans;
	const isAt = (
		{ startLine, startChar, endLine, endChar }: InteractiveStep['leanSpans'][number],
		of: InteractiveStep['leanSpans'][number]
	) =>
		(startLine < of.startLine || (startLine === of.startLine && startChar <= of.startChar)) &&
		(endLine > of.startLine || (endLine === of.startLine && endChar > of.startChar));
	if (!span || step.leanSpans.some((own) => isAt(own, span))) return step.id;
	// The innermost step comes last.
	return all.findLast((other) => other.leanSpans.some((s) => isAt(s, span)))?.id ?? step.id;
};

function buildGeneratedChildren(
	said: SaidStep[],
	parentId: string,
	all: InteractiveStep[]
): StepNode[] {
	const out: StepNode[] = [];
	const seen = new Set<string>();
	for (const one of said) {
		const { step, firstLine, lastLine } = one;
		for (const c of step.children ?? []) {
			if (c.origin !== 'generated' && !c.folded) continue;
			const node = detailNode(c, `${parentId}_ch_${out.length}`);
			if (!node) continue;
			const of = isEnglishStep(step) ? step.id : '';
			const key = `${of}::${node.kind}::${node.englishLines?.[0] ?? ''}::${node.leanLines?.[0] ?? ''}`;
			if (seen.has(key)) continue;
			seen.add(key);
			node.afterLine = Math.max(0, Math.min(firstLine, lastLine));
			node.explains = aboutOf(c, step, all);
			if (announces(one)) node.announces = true;
			out.push(node);
		}
	}
	return out;
}

/** Where each sentence of the author is on the lines from `first` up to `end`, without it. */
function sentencesOf(
	items: InteractiveStep[],
	lines: string[],
	first: number,
	end: number
): SentencePlace[] | undefined {
	const found = items.filter(isEnglishStep).flatMap((step): SentencePlace[] => {
		const [span] = step.leanSpans;
		if (!span || span.startLine < first || span.startLine >= end) return [];
		// The steps that are indented under a sentence have places of their own.
		const isWhole = span.endLine < end;
		return [
			{
				leanStepId: step.id,
				canExpand: step.hasExpansion && !step.children?.length,
				from: { line: span.startLine - first, character: span.startChar },
				to: isWhole
					? { line: span.endLine - first, character: span.endChar }
					: { line: end - 1 - first, character: lines[end - 1].trimEnd().length }
			}
		];
	});
	return found.length > 0 ? found : undefined;
}

/** What stands above the parts that a step makes, by the id of the step */
function leadsOf(parts: ProofPart[] = [], out = new Map<string, string>()): Map<string, string> {
	for (const { steps, lead, children } of parts) {
		if (lead.length > 0) out.set(steps[0], flattenTextParts(lead));
		leadsOf(children, out);
	}
	return out;
}

/** Kinds of steps that are shown as Lean. */
export const UNEXPLAINED: ReadonlySet<StepKind> = new Set(['opaque', 'explanation_unavailable']);

const NON_PROOF_ROLES = new Set([
	'definition',
	'structure',
	'inductive',
	'instance',
	'axiom',
	'opaque'
]);

const makeAuthoredNode = (
	fields: Omit<StepNode, 'origin' | 'englishLines' | 'leanLines' | 'children'> &
		Partial<Pick<StepNode, 'englishLines' | 'leanLines' | 'children'>>
): StepNode => ({
	origin: 'authored',
	englishLines: null,
	leanLines: null,
	children: [],
	...fields
});

/** The Lean around the steps of an English section, indented to where the section is. */
const leanSectionOf = (items: InteractiveStep[], indent: string): LeanSection | undefined => {
	const frame = items.length === 1 ? items[0].leanFrame : undefined;
	const indented = (lines: string[]) => lines.map((l) => `${indent}${l}`);
	return (
		frame && {
			opener: indented(frame.opener),
			bullet: frame.bullet,
			closer: indented(frame.closer)
		}
	);
};

const collectAdmittedDeps = (items: InteractiveStep[]): number[] =>
	Array.from(new Set(items.flatMap((it) => it.verifiedGivenAdmitted ?? []))).sort((a, b) => a - b);

const formatIndentedEnglish = (
	items: InteractiveStep[],
	indent: string,
	skipSorry = false
): string[] =>
	items.flatMap((m) => {
		const src = m.englishSource ?? '';
		if (skipSorry && (!src.trim() || src.includes('sorryAx'))) return [];
		return src
			.split('\n')
			.filter((l) => l.trim())
			.map((l) => `${indent}${l.trim()}`);
	});

/** For each place, what the document has there, and whether that starts at this place. */
function knownPieces(doc: BlockDocument, starts: Place[]) {
	const known: { line: SourceLine; start: Place }[] = [];
	let at: Place = { line: -1, character: 0 };
	let above = '';
	sourceLines(doc).forEach((line, i) => {
		if (i > 0 && goesOnFrom(line.joined, above))
			at = { line: at.line, character: at.character + above.length };
		else at = { line: at.line + 1, character: 0 };
		known.push({ line, start: at });
		above = line.text;
	});
	let i = 0;
	return starts.map((place) => {
		const isPast = (p: Place) =>
			p.line > place.line || (p.line === place.line && p.character > place.character);
		while (i + 1 < known.length && !isPast(known[i + 1].start)) i++;
		const { line, start } = known[i];
		const isHere = start.line === place.line && start.character === place.character;
		return { line, isStart: isHere && line.offset === 0 };
	});
}

/** Reconcile Lean `Distill.inspect` + `diagnostics` into a typed recursive `BlockDocument`. */
export function reconcileInspection(
	doc: BlockDocument,
	inspection: DocumentInspection | null,
	diagnostics: Diagnostic[]
): BlockDocument {
	let errorDiags = diagnostics.filter((d) => d.severity === 1);
	const findError = (s: number, e: number): string | undefined =>
		errorDiags.find((d) => d.range.start.line >= s && d.range.start.line < Math.max(s + 1, e))
			?.message;

	const decls = inspection?.declarations ?? [];
	if (!inspection || decls.length === 0) {
		const next = cloneBlockDocument(doc);
		if (inspection?.commandWords) next.commandWords = inspection.commandWords;
		if (inspection && !next.structuredFromLean)
			// Lean has answered, so a comment that somebody wrote as Lean has it is text now.
			for (const b of next.blocks)
				if (b.kind === 'prelude')
					b.typedIn = b.typedIn?.map((origin) => (origin === 'signs' ? undefined : origin));
		if (!next.structuredFromLean) return next;
		const spans = computeBlockLineSpans(next);
		next.blocks.forEach((b, bi) => {
			const spanMap = spans[bi]?.stepSpanById;
			if (b.kind !== 'declaration' || !spanMap) return;
			walkAuthoredSteps(b.steps, (st) => {
				const sp = spanMap.get(st.id);
				const err = sp ? findError(sp.start, sp.end) : undefined;
				if (err) {
					st.status = 'error';
					st.errorMessage = err;
				}
			});
		});
		return next;
	}

	// Lean's answer is about exactly this text. From here on, a line is a piece of it.
	const text = serializeBlocks(doc).split('\n');
	const written = withoutGenerated(decls);
	const pieces = cutIntoPieces(text, cutsFor(text, written));
	const hybridLines = pieces.lines;
	errorDiags = errorDiags.map((d) => {
		const start = pieceAt(pieces, d.range.start);
		const end = d.range.end && pieceAt(pieces, d.range.end);
		return { ...d, range: { start, end } };
	});
	// What the document knows about each piece from before this answer.
	const source = knownPieces(doc, pieces.starts);
	/** The step that starts on a line, from before this answer. */
	const prevStepAt = (line: number): StepNode | undefined =>
		source[line]?.isStart ? source[line].line.step : undefined;
	/** What is around a step and has no text of its own, such as the case of `· exact h`. */
	const around = new Map<string, StepNode>();
	for (const d of getDeclBlocks(doc))
		walkAuthoredSteps(d.steps, (st) => {
			const first = st.children.find((c) => c.origin === 'authored');
			if (first && st.rawLines.length === 0) around.set(first.id, st);
		});
	const isTaken = new Set<string>();
	/** What a step was before. Each one can only be one step now, so no two of them ever have the same id. */
	const claim = (st: StepNode | undefined): StepNode | undefined => {
		if (!st || isTaken.has(st.id)) return undefined;
		isTaken.add(st.id);
		return st;
	};
	/** What a step without text of its own was before: the next one from the outside, around the step on this line. */
	const prevAround = (line: number): StepNode | undefined => {
		let found: StepNode | undefined;
		const seen = new Set<string>();
		for (let st = prevStepAt(line); st && !seen.has(st.id); st = around.get(st.id)) {
			seen.add(st.id);
			if (st.rawLines.length === 0 && !isTaken.has(st.id)) found = st;
		}
		return found;
	};
	const languageAt = (line: number) => source[line]?.line.language;
	const slice = (from: number, to: number) => linesOfPieces(pieces, from, to);
	const joinedAt = (line: number): { joined?: Joined } =>
		pieces.joined[line] ? { joined: pieces.joined[line] } : {};
	/** The blocks of what is not in a declaration. */
	const blocksBetween = (from: number, to: number): DocBlock[] => {
		const lines = slice(from, to);
		// With a line for each piece, it is known in which view each of them was typed.
		const typedIn =
			lines.length === to - from
				? lines.map((_, i) => {
						const { origin, language } = source[from + i]?.line ?? {};
						return origin === 'signs' ? undefined : (origin ?? language);
					})
				: [];
		const found = parseTopLevelBlocks(lines, { typedIn });
		if (found[0] && pieces.joined[from]) found[0].joined = pieces.joined[from];
		return found;
	};
	/** What a step was translated to, if it has not changed since. */
	const translationOf = (prev: StepNode | undefined, rawLines: string[]): StepNode | undefined =>
		prev && prev.rawLines.join('\n') === rawLines.join('\n') ? prev : undefined;

	const declStartLine = (d: InteractiveDecl) =>
		Math.min(d.span.startLine, d.headerSpan?.startLine ?? d.span.startLine);
	const sortedDecls = written.map((d) => declInPieces(pieces, d));
	const declStarts = sortedDecls.map((d) => Math.min(declStartLine(d), hybridLines.length));

	const blocks: DocBlock[] = [];
	if ((declStarts[0] ?? hybridLines.length) > 0)
		blocks.push(...blocksBetween(0, declStarts[0] ?? hybridLines.length));

	for (let di = 0; di < sortedDecls.length; di++) {
		const iDecl: InteractiveDecl = sortedDecls[di];
		const declStart = declStarts[di];
		const nextDeclStart = di + 1 < sortedDecls.length ? declStarts[di + 1] : hybridLines.length;
		const headerLanguage: StepLanguage = iDecl.headerOrigin === 'english' ? 'english' : 'lean';
		const isTermProof = Boolean(iDecl.isTermProof);
		const isNonProof = NON_PROOF_ROLES.has(iDecl.role ?? '');
		const rawSteps = iDecl.steps ?? [];

		// Lean's headerSpan/bodySpan/span are authoritative for declaration framing.
		let headerEnd = iDecl.headerSpan
			? isNonProof
				? Math.max(iDecl.headerSpan.endLine, iDecl.span.endLine)
				: iDecl.headerSpan.endLine
			: iDecl.bodySpan
				? Math.max(declStart, iDecl.bodySpan.startLine - 1)
				: isNonProof
					? iDecl.span.endLine
					: iDecl.span.startLine;
		if (isTermProof && !isNonProof && !iDecl.bodySpan && iDecl.span.endLine > declStart) {
			headerEnd = (hybridLines[declStart] ?? '').trimEnd().endsWith(':=')
				? declStart
				: iDecl.span.endLine;
		}
		headerEnd = Math.max(declStart, Math.min(headerEnd, nextDeclStart - 1));
		const headerLines = slice(declStart, headerEnd + 1);
		// What is above "distill theorem" is for Lean.
		const saidFrom =
			headerLanguage === 'english' ? headerLines.findIndex((l) => l.startsWith('distill ')) : 0;
		const rawHeaderLines = headerLines.slice(Math.max(0, saidFrom));
		const preface = saidFrom > 0 ? headerLines.slice(0, saidFrom) : undefined;
		if (
			headerLanguage === 'english' &&
			!rawHeaderLines.some((l) => l.trimStart().startsWith('distill '))
		)
			return doc;

		const { englishHeader } = iDecl;
		const inEnglish = typeof englishHeader === 'string' ? englishHeader : englishHeader?.text;
		// Lean puts `sorry` where something is missing. Then there is no English for it yet, and the author goes on with the Lean.
		const isBegun = inEnglish?.includes('sorry') && !rawHeaderLines.join(' ').includes('sorry');
		const said = isBegun ? undefined : inEnglish;
		const englishHeaderLines =
			headerLanguage === 'lean' && said
				? isNonProof
					? said.split('\n')
					: [...said.split('\n'), 'proof']
				: null;
		const englishDoubt =
			englishHeaderLines && typeof englishHeader === 'object' ? englishHeader?.doubt : undefined;
		const leanHeaderLines =
			headerLanguage === 'english' && iDecl.leanHeader ? iDecl.leanHeader.split('\n') : null;

		const bodyStart = headerEnd + 1;
		const maxStepEnd = maxStepSpanEnd(rawSteps, iDecl.bodySpan?.endLine ?? iDecl.span.endLine);
		let bodyEndExcl = isNonProof
			? bodyStart
			: Math.min(nextDeclStart, Math.max(bodyStart, maxStepEnd + 1));
		if (!isNonProof) {
			for (let ln = bodyEndExcl; ln < nextDeclStart; ln++) {
				const l = hybridLines[ln] ?? '';
				if (pieces.joined[ln]) break;
				if (l.trim().length > 0 && leadingWhitespace(l).length === 0) break;
				if (l.trim().length > 0) bodyEndExcl = ln + 1;
			}
		}

		let steps: StepNode[] = [];
		let inlineTermEnglishLines: string[] | undefined;
		let inlineTermRichText: TextPart[] | undefined;

		if (isTermProof && bodyStart >= bodyEndExcl) {
			if (rawSteps.length > 0) {
				inlineTermEnglishLines = formatIndentedEnglish(rawSteps, '  ');
				inlineTermRichText = joinTexts(rawSteps);
			}
		} else if (isTermProof && bodyStart < bodyEndExcl) {
			const rawLines = slice(bodyStart, bodyEndExcl);
			const indent = leadingWhitespace(rawLines[0] ?? '') || '  ';
			const prev = claim(prevStepAt(bodyStart));
			const errMsg = findError(bodyStart, bodyEndExcl);
			const vga = collectAdmittedDeps(rawSteps);
			const stepId = prev?.id ?? makeBlockId('term');
			const endChar = (rawLines[rawLines.length - 1] ?? '').length;
			const termSaid = sayInOrder(inOrder(rawSteps), indent).said;
			const termDetails = buildGeneratedChildren(termSaid, stepId, allSteps(iDecl.steps));
			steps.push(
				makeAuthoredNode({
					id: stepId,
					kind: rawSteps[0]?.kind ?? 'step',
					language: 'lean',
					status: deriveStepStatus(
						errMsg,
						false,
						rawSteps.some((it) => Boolean(it.admitted)),
						vga
					),
					rawLines,
					...joinedAt(bodyStart),
					indent,
					nestingDepth: 0,
					englishLines: formatIndentedEnglish(rawSteps, indent),
					verifiedGivenAdmitted: vga.length ? vga : undefined,
					errorMessage: errMsg,
					children: termDetails,
					richText: joinTexts(rawSteps),
					leanStepId: rawSteps[0]?.id,
					hybridSpan: { startLine: bodyStart, startChar: 0, endLine: bodyEndExcl - 1, endChar }
				})
			);
		} else {
			// Lean leaves out steps that only keep the books, such as taking a hypothesis apart. The next
			// step says what comes of them, so their lines belong to it.
			const isAccepted =
				iDecl.verification?.status !== 'error' && findError(declStart, nextDeclStart) === undefined;
			const leads = leadsOf(iDecl.parts);
			const buildLevel = (
				levelItems: InteractiveStep[],
				rangeStart: number,
				rangeEndExcl: number,
				parentPath: StepPath,
				depth: number,
				parentIndent: string
			): StepNode[] => {
				const out: StepNode[] = [];
				const groups: Array<{ startLine: number; endLine: number; items: InteractiveStep[] }> = [];
				for (const is of levelItems) {
					if (!isAuthoredVisible(is) || is.leanSpans.length === 0) continue;
					const sStart = Math.min(...is.leanSpans.map((sp) => sp.startLine));
					const sEnd = Math.max(...is.leanSpans.map((sp) => sp.endLine));
					if (sStart < rangeStart || sStart >= rangeEndExcl) continue;
					const existing = groups.find((g) => sStart <= g.endLine && sEnd >= g.startLine);
					if (existing) {
						existing.startLine = Math.min(existing.startLine, sStart);
						existing.endLine = Math.max(existing.endLine, sEnd);
						existing.items.push(is);
					} else {
						groups.push({
							startLine: sStart,
							endLine: Math.min(sEnd, rangeEndExcl - 1),
							items: [is]
						});
					}
				}
				groups.sort((a, b) => a.startLine - b.startLine);

				let cursor = rangeStart;
				let gi = 0;
				/** "We show both directions" is a level of its own above the directions, so it is no detail. */
				const isLead = (detail: StepNode, items: InteractiveStep[]) =>
					detail.kind === 'split' &&
					items.some((i) => leads.get(i.id) === flattenTextParts(detail.richText ?? []));
				/** The first line, right above `cursor`, that waits for the step that it belongs to. */
				let waitingFrom: number | undefined;
				while (cursor < rangeEndExcl) {
					if (gi < groups.length && groups[gi].startLine === cursor) {
						const g = groups[gi++];
						const primary = g.items[0];
						const isLean = !isEnglishStep(primary);
						const kids = g.items.flatMap((it) => (it.children ?? []).filter(isAuthoredVisible));
						// Several steps on the same lines are said together, with everything inside them. So are
						// steps that Lean made elsewhere, such as the hypothesis of an induction.
						const areTogether = isLean && g.items.length > 1 && kids.length > 0;
						const hasOwnLine = (k: InteractiveStep) => !isLean || startLineOf(k) >= g.startLine;
						const rawAuthoredKids = areTogether ? [] : kids.filter(hasOwnLine);
						const saidHere = areTogether
							? inOrder(g.items)
							: [
									...g.items.map((step) => ({ step, depth: 0 })),
									...inOrder(
										kids.filter((k) => !hasOwnLine(k)),
										1
									)
								];
						const minKidStart = minAuthoredSpanStart(rawAuthoredKids);
						const subtreeEndExcl = Math.min(
							rangeEndExcl,
							Math.max(g.endLine + 1, maxStepSpanEnd(kids, g.endLine) + 1)
						);
						const ownEndExcl = areTogether
							? subtreeEndExcl
							: minKidStart !== undefined
								? Math.max(g.startLine, Math.min(g.endLine + 1, minKidStart))
								: g.endLine + 1;
						const firstLine = (isLean && waitingFrom) || g.startLine;
						waitingFrom = undefined;
						const rawLines = slice(firstLine, ownEndExcl);
						const rawIndent = leadingWhitespace(hybridLines[g.startLine] ?? '') || '  ';
						const needsDeep = depth > 0 && rawIndent.length <= parentIndent.length;
						const displayIndent = needsDeep ? `${parentIndent}  ` : rawIndent;
						const stepPath = [...parentPath, out.length];
						// The step that is inside of this one can begin on the same line.
						const hasOwnText = ownEndExcl > g.startLine;
						const prev = claim(
							(rawLines.length > 0 ? prevStepAt(firstLine) : undefined) ??
								(hasOwnText ? prevStepAt(g.startLine) : prevAround(g.startLine))
						);
						const stepId = prev?.id ?? makeBlockId('step');
						const errMsg =
							ownEndExcl > g.startLine ? findError(g.startLine, ownEndExcl) : undefined;
						const lastOwnLine = rawLines[rawLines.length - 1] ?? hybridLines[g.endLine] ?? '';
						const lastLen = lastOwnLine.trimEnd().length;
						const maxEndChar = g.items.reduce(
							(mx, it) =>
								it.leanSpans.reduce(
									(m, sp) => (sp.endLine === g.endLine ? Math.max(m, sp.endChar) : m),
									mx
								),
							0
						);
						const partial =
							errorDiags.length > 0 &&
							primary.sourceMode !== 'english' &&
							rawAuthoredKids.length === 0 &&
							lastLen > 0 &&
							maxEndChar < lastLen;
						const hasErr = Boolean(errMsg) || partial;
						const prevLang = languageAt(g.startLine);
						const language: StepLanguage =
							hasErr && prevLang
								? prevLang
								: primary.sourceMode === 'english' || primary.sourceMode === 'lean'
									? primary.sourceMode
									: (prevLang ?? headerLanguage);

						const { lines: saidLines, said } = sayInOrder(saidHere, displayIndent);
						let leanLines: string[] | null = null;
						let englishLines: string[] | null = null;
						if (language === 'english') {
							const lines = g.items
								.flatMap((m) => (m.leanSource?.trim() ? m.leanSource.split('\n') : []))
								.map((l) => `${displayIndent}${l.trimEnd()}`);
							// An English step written on a bullet line opens the matching Lean `·` block.
							if (lines.length > 0 && rawLines[0]?.trimStart().startsWith('·'))
								lines[0] = `${rawIndent}· ${lines[0].trimStart()}`;
							leanLines = lines.length > 0 ? lines : hasErr ? null : [];
						} else if (!hasErr) {
							if (saidLines.length > 0) englishLines = saidLines;
						}

						if (hasErr) {
							// While a step does not check, the other view keeps what it showed for it.
							const before = translationOf(prev, rawLines);
							leanLines ??= before?.leanLines ?? null;
							englishLines ??= before?.englishLines ?? null;
						}

						const vga = collectAdmittedDeps(g.items);
						const authoredChildren =
							rawAuthoredKids.length > 0
								? buildLevel(
										rawAuthoredKids,
										ownEndExcl,
										subtreeEndExcl,
										stepPath,
										depth + 1,
										displayIndent
									)
								: [];
						const sent = buildGeneratedChildren(said, stepId, allSteps(iDecl.steps));
						const fresh = sent.filter((d) => !isLead(d, g.items));
						const isUnchanged = prev?.rawLines.join('\n') === rawLines.join('\n');
						const sentences = sentencesOf(g.items, hybridLines, firstLine, ownEndExcl);
						const canExpand = ({ step }: (typeof saidHere)[number]) =>
							step.hasExpansion && !step.children?.length;
						// Details that were loaded when the reader asked for them are not in this answer. Everything else is, and nothing of it is kept.
						const loaded = prev?.children.filter((c) => c.loaded) ?? [];
						const kept = loaded.flatMap((d): StepNode[] => {
							const old = prev!.sentences?.find((s) => s.leanStepId === d.explains);
							// The numbers of Lean change with every edit, and the place of a sentence has been kept since.
							const now =
								old && !old.isChanged ? sentences?.find((s) => isSamePlace(s, old)) : undefined;
							const isThere = sentences ? now?.canExpand : isUnchanged && saidHere.some(canExpand);
							return isThere
								? [{ ...d, explains: now?.leanStepId ?? primary.id, loaded: 'before' }]
								: [];
						});
						const genChildren = [...fresh, ...kept];

						const endLine = Math.max(g.startLine, subtreeEndExcl - 1);
						const admitted = hasAdmittedStep(primary) || g.items.some(hasAdmittedStep);
						const node = makeAuthoredNode({
							id: stepId,
							kind: primary.kind,
							language,
							status: deriveStepStatus(errMsg, partial, admitted, vga),
							rawLines,
							...(rawLines.length > 0 && joinedAt(firstLine)),
							indent: displayIndent,
							nestingDepth: primary.nestingDepth ?? depth,
							englishLines,
							leanLines,
							parts: language === 'lean' && !hasErr ? partsOf(said) : undefined,
							verifiedGivenAdmitted: vga.length ? vga : undefined,
							errorMessage: errMsg,
							children: [...authoredChildren, ...genChildren],
							richText: joinTexts(saidHere.map((s) => s.step)),
							leanStepId: primary.id,
							sentences,
							// What is inside a step can be on the page already.
							hasExpansion:
								fresh.length === sent.length &&
								saidHere.some(
									({ step }) => step.hasExpansion && !step.children?.some(isAuthoredVisible)
								),
							hybridSpan: {
								startLine: firstLine,
								startChar: 0,
								endLine,
								endChar: (hybridLines[endLine] ?? '').length
							}
						});
						if (language === 'english') node.leanSection = leanSectionOf(g.items, displayIndent);
						out.push(node);
						cursor = subtreeEndExcl;
					} else {
						const lineText = hybridLines[cursor] ?? '';
						const isComment = ['--', '/-'].some((c) => lineText.trimStart().startsWith(c));
						const above = out.at(-1);
						if (!lineText.trim() && waitingFrom === undefined) {
							// A blank line is part of what the author wrote.
							out.push(
								makeAuthoredNode({
									id: makeBlockId('blank'),
									kind: 'step',
									language: languageAt(cursor) ?? headerLanguage,
									status: 'verified',
									rawLines: [lineText],
									indent: lineText,
									nestingDepth: depth
								})
							);
						} else if (
							isAccepted &&
							!isComment &&
							groups[gi] &&
							!isEnglishStep(groups[gi].items[0])
						) {
							waitingFrom ??= cursor;
						} else if (
							isAccepted &&
							!isComment &&
							above?.language === 'lean' &&
							above.kind !== 'remark' &&
							above.rawLines.length
						) {
							if (pieces.joined[cursor]) above.rawLines[above.rawLines.length - 1] += lineText;
							else above.rawLines.push(lineText);
						} else if (waitingFrom === undefined && lineText.trim() !== '·') {
							const prev = claim(prevStepAt(cursor));
							const errMsg = findError(cursor, cursor + 1);
							out.push(
								makeAuthoredNode({
									id: prev?.id ?? makeBlockId('unres'),
									kind: isComment ? 'remark' : (prev?.kind ?? 'step'),
									language: languageAt(cursor) ?? headerLanguage,
									status: errMsg ? 'error' : isAccepted ? 'verified' : 'unresolved',
									rawLines: [lineText],
									...joinedAt(cursor),
									indent: leadingWhitespace(lineText) || '  ',
									nestingDepth: prev?.nestingDepth ?? depth,
									errorMessage: errMsg,
									leanLines: translationOf(prev, [lineText])?.leanLines ?? null,
									englishLines: isComment
										? [lineText]
										: (translationOf(prev, [lineText])?.englishLines ?? null),
									hybridSpan: {
										startLine: cursor,
										startChar: 0,
										endLine: cursor,
										endChar: lineText.length
									}
								})
							);
						}
						cursor++;
					}
				}
				return out;
			};

			steps = buildLevel(rawSteps, bodyStart, bodyEndExcl, [], 0, '');
		}

		blocks.push({
			id: iDecl.id || `decl_${di}_${iDecl.declName}`,
			kind: 'declaration',
			declName: iDecl.declName,
			title: iDecl.title ?? undefined,
			role: iDecl.role ?? undefined,
			headerLanguage,
			preface,
			rawHeaderLines,
			leanDetails: headerLanguage === 'lean' ? iDecl.leanDetails?.split('\n') : undefined,
			...joinedAt(declStart),
			englishHeaderLines,
			englishDoubt,
			leanHeaderLines,
			isTermProof,
			endsUnfinished: Boolean(iDecl.endsUnfinished),
			isVerified: iDecl.verification?.status === 'verified',
			attachedNotations: iDecl.attachedNotations,
			statementRichText: iDecl.statementSource ?? iDecl.statement ?? undefined,
			members: iDecl.members,
			inlineTermEnglishLines,
			inlineTermRichText,
			steps,
			...(iDecl.parts?.length && { parts: iDecl.parts })
		} satisfies DeclBlock);
		if (bodyEndExcl < nextDeclStart) blocks.push(...blocksBetween(bodyEndExcl, nextDeclStart));
	}

	return {
		blocks,
		structuredFromLean: true,
		...(doc.folds && { folds: doc.folds }),
		commandWords: inspection.commandWords ?? doc.commandWords
	};
}
