import type {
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
	walkAuthoredSteps,
	type BlockDocument,
	type DeclBlock,
	type DocBlock,
	type LeanSection,
	type StepKind,
	type StepLanguage,
	type StepNode,
	type StepPath,
	type StepStatus
} from './types.ts';
import { computeBlockLineSpans, parseTopLevelBlocks, sourceLines } from './serialize.ts';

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
		expanded: false,
		hasExpansion,
		richText
	};
}

function buildGeneratedChildren(steps: InteractiveStep[], parentId: string): StepNode[] {
	const out: StepNode[] = [];
	const seen = new Set<string>();
	const toNode = (c: InteractiveStep, fid: string): StepNode | null => {
		const eng = (c.englishSource ?? '').trim() || flattenTextParts(textOf(c)).trim();
		const lean = (c.leanSource ?? '').trim();
		if (!eng && !lean) return null;
		const kids = (c.children ?? [])
			.map((g, gi) => toNode(g, `${fid}_${gi}`))
			.filter((x): x is StepNode => x !== null);
		return makeGeneratedDetail(
			c.id || fid,
			c.kind,
			eng || lean,
			lean,
			kids,
			Boolean(c.hasExpansion || kids.length > 0),
			textOf(c)
		);
	};
	for (const st of steps) {
		for (const c of st.children ?? []) {
			if (c.origin !== 'generated' && !c.folded) continue;
			const node = toNode(c, `${parentId}_ch_${out.length}`);
			if (!node) continue;
			const key = `${node.kind}::${node.englishLines?.[0] ?? ''}::${node.leanLines?.[0] ?? ''}`;
			if (seen.has(key)) continue;
			seen.add(key);
			out.push(node);
		}
	}
	return out;
}

const NON_PROOF_ROLES = new Set(['definition', 'structure', 'inductive', 'axiom', 'opaque']);

const makeAuthoredNode = (
	fields: Omit<StepNode, 'origin' | 'englishLines' | 'leanLines' | 'children' | 'expanded'> &
		Partial<Pick<StepNode, 'englishLines' | 'leanLines' | 'children' | 'expanded'>>
): StepNode => ({
	origin: 'authored',
	englishLines: null,
	leanLines: null,
	children: [],
	expanded: false,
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

/** Reconcile Lean `Distill.inspect` + `diagnostics` into a typed recursive `BlockDocument`. */
export function reconcileInspection(
	doc: BlockDocument,
	inspection: DocumentInspection | null,
	diagnostics: Diagnostic[]
): BlockDocument {
	const errorDiags = diagnostics.filter((d) => d.severity === 1);
	const findError = (s: number, e: number): string | undefined =>
		errorDiags.find((d) => d.range.start.line >= s && d.range.start.line < Math.max(s + 1, e))
			?.message;

	const decls = inspection?.declarations ?? [];
	if (!inspection || decls.length === 0) {
		const next = cloneBlockDocument(doc);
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

	// What the document knows about each line. Lean's answer is about exactly these lines.
	const source = sourceLines(doc);
	const hybridLines = source.map((l) => l.text);
	/** The step that starts on a line, from before this answer. */
	const prevStepAt = (line: number): StepNode | undefined =>
		source[line]?.offset === 0 ? source[line].step : undefined;
	/** What a step was translated to, if it has not changed since. */
	const translationOf = (prev: StepNode | undefined, rawLines: string[]): StepNode | undefined =>
		prev && prev.rawLines.join('\n') === rawLines.join('\n') ? prev : undefined;

	const declStartLine = (d: InteractiveDecl) =>
		Math.min(d.span.startLine, d.headerSpan?.startLine ?? d.span.startLine);
	// Lean counts attributes and the docstring as part of a declaration. Some declarations are made by
	// another one (`@[to_additive]`) and have its lines: those lines are shown once.
	const sortedDecls: InteractiveDecl[] = [];
	for (const d of [...decls].sort((a, b) => declStartLine(a) - declStartLine(b))) {
		const last = sortedDecls.at(-1);
		if (!last || declStartLine(last) < declStartLine(d)) sortedDecls.push(d);
		else if (!last.steps?.length && d.steps?.length) sortedDecls[sortedDecls.length - 1] = d;
	}
	const declStarts = sortedDecls.map((d) => Math.min(declStartLine(d), hybridLines.length));

	const blocks: DocBlock[] = [];
	if ((declStarts[0] ?? hybridLines.length) > 0)
		blocks.push(
			...parseTopLevelBlocks(hybridLines.slice(0, declStarts[0] ?? hybridLines.length), false)
		);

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
		if (isTermProof && !iDecl.bodySpan && iDecl.span.endLine > declStart) {
			headerEnd = (hybridLines[declStart] ?? '').trimEnd().endsWith(':=')
				? declStart
				: iDecl.span.endLine;
		}
		headerEnd = Math.max(declStart, Math.min(headerEnd, nextDeclStart - 1));
		const rawHeaderLines = hybridLines.slice(declStart, headerEnd + 1);
		if (
			headerLanguage === 'english' &&
			!rawHeaderLines.some((l) => l.trimStart().startsWith('distill '))
		)
			return doc;

		const englishHeaderLines =
			headerLanguage === 'lean' && iDecl.englishHeader
				? isNonProof
					? iDecl.englishHeader.split('\n')
					: [...iDecl.englishHeader.split('\n'), 'proof']
				: null;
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
			const rawLines = hybridLines.slice(bodyStart, bodyEndExcl);
			const indent = leadingWhitespace(rawLines[0] ?? '') || '  ';
			const prev = prevStepAt(bodyStart);
			const errMsg = findError(bodyStart, bodyEndExcl);
			const vga = collectAdmittedDeps(rawSteps);
			const stepId = prev?.id ?? makeBlockId('term');
			const endChar = (rawLines[rawLines.length - 1] ?? '').length;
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
					indent,
					nestingDepth: 0,
					englishLines: formatIndentedEnglish(rawSteps, indent),
					verifiedGivenAdmitted: vga.length ? vga : undefined,
					errorMessage: errMsg,
					children: buildGeneratedChildren(rawSteps, stepId),
					expanded: prev?.expanded ?? false,
					richText: joinTexts(rawSteps),
					leanStepId: rawSteps[0]?.id,
					hybridSpan: { startLine: bodyStart, startChar: 0, endLine: bodyEndExcl - 1, endChar }
				})
			);
		} else {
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
				while (cursor < rangeEndExcl) {
					if (gi < groups.length && groups[gi].startLine === cursor) {
						const g = groups[gi++];
						const primary = g.items[0];
						const rawAuthoredKids = g.items.flatMap((it) =>
							(it.children ?? []).filter(isAuthoredVisible)
						);
						const minKidStart = minAuthoredSpanStart(rawAuthoredKids);
						const subtreeEndExcl = Math.min(
							rangeEndExcl,
							Math.max(g.endLine + 1, maxStepSpanEnd(rawAuthoredKids, g.endLine) + 1)
						);
						const ownEndExcl =
							minKidStart !== undefined
								? Math.max(g.startLine, Math.min(g.endLine + 1, minKidStart))
								: g.endLine + 1;
						const rawLines =
							ownEndExcl > g.startLine ? hybridLines.slice(g.startLine, ownEndExcl) : [];
						const rawIndent = leadingWhitespace(hybridLines[g.startLine] ?? '') || '  ';
						const needsDeep = depth > 0 && rawIndent.length <= parentIndent.length;
						const displayIndent = needsDeep ? `${parentIndent}  ` : rawIndent;
						const stepPath = [...parentPath, out.length];
						const prev = prevStepAt(g.startLine);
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
						const prevLang = source[g.startLine]?.language;
						const language: StepLanguage =
							hasErr && prevLang
								? prevLang
								: primary.sourceMode === 'english' || primary.sourceMode === 'lean'
									? primary.sourceMode
									: (prevLang ?? headerLanguage);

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
							const eng = formatIndentedEnglish(g.items, displayIndent, true);
							if (eng.length > 0) englishLines = eng;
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
						const prevGen = prev?.children.filter((c) => c.origin === 'generated') ?? [];
						const keepPrevGen = prevGen.some((c) => c.children.length > 0 || c.expanded);
						const genChildren = keepPrevGen ? prevGen : buildGeneratedChildren(g.items, stepId);

						const endLine = Math.max(g.startLine, subtreeEndExcl - 1);
						const admitted = hasAdmittedStep(primary) || g.items.some(hasAdmittedStep);
						const node = makeAuthoredNode({
							id: stepId,
							kind: primary.kind,
							language,
							status: deriveStepStatus(errMsg, partial, admitted, vga),
							rawLines,
							indent: displayIndent,
							nestingDepth: primary.nestingDepth ?? depth,
							englishLines,
							leanLines,
							verifiedGivenAdmitted: vga.length ? vga : undefined,
							errorMessage: errMsg,
							children: [...authoredChildren, ...genChildren],
							expanded: prev?.expanded ?? false,
							richText: joinTexts(g.items),
							leanStepId: primary.id,
							hasExpansion: Boolean(primary.hasExpansion || g.items.some((it) => it.hasExpansion)),
							hybridSpan: {
								startLine: g.startLine,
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
						if (!lineText.trim()) {
							// A blank line is part of what the author wrote.
							out.push(
								makeAuthoredNode({
									id: makeBlockId('blank'),
									kind: 'step',
									language: source[cursor]?.language ?? headerLanguage,
									status: 'verified',
									rawLines: [lineText],
									indent: lineText,
									nestingDepth: depth
								})
							);
						} else if (lineText.trim() !== '·') {
							const prev = prevStepAt(cursor);
							const errMsg = findError(cursor, cursor + 1);
							out.push(
								makeAuthoredNode({
									id: prev?.id ?? makeBlockId('unres'),
									kind: prev?.kind ?? 'step',
									language: source[cursor]?.language ?? headerLanguage,
									status: errMsg ? 'error' : 'unresolved',
									rawLines: [lineText],
									indent: leadingWhitespace(lineText) || '  ',
									nestingDepth: prev?.nestingDepth ?? depth,
									errorMessage: errMsg,
									leanLines: translationOf(prev, [lineText])?.leanLines ?? null,
									englishLines: translationOf(prev, [lineText])?.englishLines ?? null,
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
			rawHeaderLines,
			englishHeaderLines,
			leanHeaderLines,
			isTermProof,
			endsUnfinished: Boolean(iDecl.endsUnfinished),
			attachedNotations: iDecl.attachedNotations,
			statementRichText: iDecl.statement ?? undefined,
			inlineTermEnglishLines,
			inlineTermRichText,
			steps
		} satisfies DeclBlock);
		if (bodyEndExcl < nextDeclStart)
			blocks.push(...parseTopLevelBlocks(hybridLines.slice(bodyEndExcl, nextDeclStart), false));
	}

	return { blocks, structuredFromLean: true };
}
