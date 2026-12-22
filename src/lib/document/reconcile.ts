import type {
	Diagnostic,
	DocumentInspection,
	InteractiveDecl,
	InteractiveStep,
	TextPart
} from '$lib/lean/client';
import {
	anyAuthoredStep,
	cloneBlockDocument,
	leadingWhitespace,
	makeBlockId,
	stepPathKey,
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
import { computeBlockLineSpans, parseTopLevelBlocks, serializeBlocks } from './serialize.ts';

export const sanitizeEnglishText = (s: string): string =>
	s.includes('sorryAx') ? 'Proof incomplete (sorry).' : s;

const flattenTextParts = (parts: TextPart[]): string =>
	parts
		.map((p) =>
			p.kind === 'text' ? p.text : p.kind === 'atom' ? flattenTextParts(p.children) : p.text
		)
		.join('');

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
		const eng = (c.englishSource ?? '').trim() || flattenTextParts(c.text ?? []).trim();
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
			c.text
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

interface PrevDeclIndex {
	byPath: Map<string, StepNode>;
	byLeanStepId: Map<string, StepNode>;
	entries: Array<{ node: StepNode; spanStart: number }>;
	claimed: Set<string>;
}

/** Match a newly inspected step to its prior `StepNode` by structural path, Lean step id, or span proximity. */
function matchPrevStep(
	idx: PrevDeclIndex | undefined,
	path: StepPath,
	leanStepId: string | undefined,
	startLine: number,
	kind?: StepKind
): StepNode | undefined {
	if (!idx) return undefined;
	const claim = (n: StepNode | undefined): StepNode | undefined => {
		if (!n || idx.claimed.has(n.id)) return undefined;
		idx.claimed.add(n.id);
		return n;
	};
	const pk = stepPathKey(path);
	const byPath = idx.byPath.get(pk);
	const byId = leanStepId ? idx.byLeanStepId.get(leanStepId) : undefined;
	const idHit = claim(byId);
	if (idHit) return idHit;
	if (byPath && (!byPath.leanStepId || !leanStepId || byPath.leanStepId === leanStepId)) {
		const pathHit = claim(byPath);
		if (pathHit) return pathHit;
	}
	let best: StepNode | undefined;
	let bestDist = 3;
	for (const e of idx.entries) {
		if (idx.claimed.has(e.node.id)) continue;
		const dist = Math.abs(e.spanStart - startLine);
		const betterKind = dist === bestDist && kind && e.node.kind === kind && best?.kind !== kind;
		if (dist < bestDist || betterKind) {
			bestDist = dist;
			best = e.node;
		}
	}
	return claim(best);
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

/** The non-blank Lean lines of an authored step and everything under it, without indentation. */
function leanTextOf(st: StepNode): string[] {
	const own = st.language === 'lean' ? st.rawLines : (st.leanLines ?? []);
	const lines = own.map((l) => l.trim()).filter((l) => l.length > 0);
	if (st.language === 'english') return lines;
	return [...lines, ...st.children.filter((c) => c.origin === 'authored').flatMap(leanTextOf)];
}

/**
 * Splits the Lean block of an English section with Lean steps inside it into what is around the
 * steps and the steps themselves. Undefined when every step is English, or when the block has
 * anything else in it; the block is then shown and edited as a whole.
 */
function leanSectionOf(st: StepNode): LeanSection | undefined {
	const steps = st.children.filter((c) => c.origin === 'authored');
	if (st.language !== 'english' || !anyAuthoredStep(steps, (c) => c.language === 'lean'))
		return undefined;
	const inner = steps.flatMap(leanTextOf);
	const block = st.leanLines ?? [];
	const split = (body: string[]): string[] | undefined => {
		const start = body.length - inner.length;
		if (inner.length === 0 || start < 0) return undefined;
		const isBullet = body[start].trim() === `· ${inner[0]}`;
		const matches = inner.every((l, i) => (i === 0 && isBullet) || body[start + i].trim() === l);
		if (!matches) return undefined;
		return isBullet ? [...body.slice(0, start), `${st.indent}·`] : body.slice(0, start);
	};
	const opener = split(block);
	if (opener) return { opener };
	const last = block.at(-1);
	if (last?.trim() !== 'sorry') return undefined;
	const unfinishedOpener = split(block.slice(0, -1));
	return unfinishedOpener && { opener: unfinishedOpener, unfinished: last };
}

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

	const hybridLines = serializeBlocks(doc).split('\n');
	const prevByDecl = new Map<string, PrevDeclIndex>();
	const prevLangByLine = new Map<number, StepLanguage>();
	if (doc.structuredFromLean) {
		const prevSpans = computeBlockLineSpans(doc);
		doc.blocks.forEach((b, bi) => {
			if (b.kind !== 'declaration') return;
			const spanMap = prevSpans[bi]?.stepSpanById;
			const idx: PrevDeclIndex = {
				byPath: new Map(),
				byLeanStepId: new Map(),
				entries: [],
				claimed: new Set()
			};
			walkAuthoredSteps(b.steps, (ps, path) => {
				idx.byPath.set(stepPathKey(path), ps);
				if (ps.leanStepId) idx.byLeanStepId.set(ps.leanStepId, ps);
				const sp = spanMap?.get(ps.id);
				idx.entries.push({ node: ps, spanStart: sp?.start ?? -100 });
				if (sp) {
					for (let ln = sp.start; ln < sp.ownEnd; ln++) prevLangByLine.set(ln, ps.language);
				}
			});
			prevByDecl.set(b.declName, idx);
		});
	}

	const declStartLine = (d: InteractiveDecl) =>
		Math.min(d.span.startLine, d.headerSpan?.startLine ?? d.span.startLine);
	const sortedDecls = [...decls].sort((a, b) => declStartLine(a) - declStartLine(b));
	const declStarts = sortedDecls.map((d) => {
		let s = Math.max(0, Math.min(declStartLine(d), hybridLines.length));
		while (s > 0 && (hybridLines[s - 1] ?? '').trim().startsWith('@[')) s--;
		return s;
	});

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
		const declPrev = prevByDecl.get(iDecl.declName);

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
				inlineTermRichText = rawSteps[0]?.text;
			}
		} else if (isTermProof && bodyStart < bodyEndExcl) {
			const rawLines = hybridLines.slice(bodyStart, bodyEndExcl);
			const indent = leadingWhitespace(rawLines[0] ?? '') || '  ';
			const prev = matchPrevStep(declPrev, [0], rawSteps[0]?.id, bodyStart, rawSteps[0]?.kind);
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
					richText: rawSteps[0]?.text,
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
						const prev = matchPrevStep(declPrev, stepPath, primary.id, g.startLine, primary.kind);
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
						const prevLang = prev?.language ?? prevLangByLine.get(g.startLine);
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
							richText: g.items.flatMap((it) => it.text ?? []),
							leanStepId: primary.id,
							hasExpansion: Boolean(primary.hasExpansion || g.items.some((it) => it.hasExpansion)),
							hybridSpan: {
								startLine: g.startLine,
								startChar: 0,
								endLine,
								endChar: (hybridLines[endLine] ?? '').length
							}
						});
						node.leanSection = leanSectionOf(node);
						out.push(node);
						cursor = subtreeEndExcl;
					} else {
						const lineText = hybridLines[cursor] ?? '';
						if (lineText.trim() && lineText.trim() !== '·') {
							const stepPath = [...parentPath, out.length];
							const prev = matchPrevStep(declPrev, stepPath, undefined, cursor);
							const errMsg = findError(cursor, cursor + 1);
							out.push(
								makeAuthoredNode({
									id: prev?.id ?? makeBlockId('unres'),
									kind: prev?.kind ?? 'step',
									language: prev?.language ?? prevLangByLine.get(cursor) ?? headerLanguage,
									status: errMsg ? 'error' : 'unresolved',
									rawLines: [lineText],
									indent: leadingWhitespace(lineText) || '  ',
									nestingDepth: prev?.nestingDepth ?? depth,
									errorMessage: errMsg,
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
