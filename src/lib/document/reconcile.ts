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
	stepPathKey,
	walkAuthoredSteps,
	type BlockDocument,
	type DeclBlock,
	type DocBlock,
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

function maxStepSpanEnd(steps: InteractiveStep[], init: number): number {
	let mx = init;
	for (const s of steps) {
		if (s.origin === 'generated' || s.folded) continue;
		for (const sp of s.leanSpans) mx = Math.max(mx, sp.endLine);
		if (s.children?.length) mx = maxStepSpanEnd(s.children, mx);
	}
	return mx;
}

function minAuthoredSpanStart(steps: InteractiveStep[]): number | undefined {
	let mn: number | undefined;
	for (const s of steps) {
		if (s.origin === 'generated' || s.folded) continue;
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

	const sortedDecls = [...decls].sort(
		(a, b) =>
			Math.min(a.span.startLine, a.headerSpan?.startLine ?? a.span.startLine) -
			Math.min(b.span.startLine, b.headerSpan?.startLine ?? b.span.startLine)
	);
	const declStarts = sortedDecls.map((d) => {
		let s = Math.max(
			0,
			Math.min(
				Math.min(d.span.startLine, d.headerSpan?.startLine ?? d.span.startLine),
				hybridLines.length
			)
		);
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

		let headerEnd = iDecl.headerSpan
			? iDecl.headerSpan.endLine
			: iDecl.bodySpan
				? Math.max(declStart, iDecl.bodySpan.startLine - 1)
				: iDecl.span.startLine;
		if (isTermProof && iDecl.span.endLine > declStart) {
			headerEnd = (hybridLines[declStart] ?? '').trimEnd().endsWith(':=')
				? declStart
				: iDecl.span.endLine;
		}
		if (headerLanguage === 'lean' && !isTermProof) {
			for (let ln = declStart; ln <= Math.min(headerEnd, nextDeclStart - 1); ln++) {
				if ((hybridLines[ln] ?? '').includes(':= by')) {
					headerEnd = ln;
					break;
				}
			}
		}
		if (isNonProof) {
			headerEnd = Math.max(headerEnd, iDecl.span.endLine);
			for (let ln = headerEnd + 1; ln < nextDeclStart; ln++) {
				const l = hybridLines[ln] ?? '';
				if (l.trim().length > 0 && leadingWhitespace(l).length === 0) break;
				if (l.trim().length > 0) headerEnd = ln;
			}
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
		let bodyEndExcl = Math.min(nextDeclStart, Math.max(bodyStart, maxStepEnd + 1));
		for (let ln = bodyStart; ln < nextDeclStart; ln++) {
			const l = hybridLines[ln] ?? '';
			if (l.trim().length > 0 && leadingWhitespace(l).length === 0) break;
			if (l.trim().length > 0) bodyEndExcl = Math.max(bodyEndExcl, ln + 1);
		}

		let steps: StepNode[] = [];
		let inlineTermEnglishLines: string[] | undefined;
		let inlineTermRichText: TextPart[] | undefined;

		if (isTermProof && bodyStart >= bodyEndExcl) {
			if (rawSteps.length > 0) {
				inlineTermEnglishLines = rawSteps.flatMap((is) =>
					(is.englishSource ?? '')
						.split('\n')
						.filter((l) => l.trim())
						.map((l) => `  ${l.trim()}`)
				);
				inlineTermRichText = rawSteps[0]?.text;
			}
		} else if (isTermProof && bodyStart < bodyEndExcl) {
			const rawLines = hybridLines.slice(bodyStart, bodyEndExcl);
			const indent = leadingWhitespace(rawLines[0] ?? '') || '  ';
			const prev = matchPrevStep(declPrev, [0], rawSteps[0]?.id, bodyStart, rawSteps[0]?.kind);
			const errMsg = findError(bodyStart, bodyEndExcl);
			const vga = Array.from(
				new Set(rawSteps.flatMap((it) => it.verifiedGivenAdmitted ?? []))
			).sort((a, b) => a - b);
			const stepId = prev?.id ?? makeBlockId('term');
			steps.push({
				id: stepId,
				origin: 'authored',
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
				englishLines: rawSteps.flatMap((is) =>
					(is.englishSource ?? '')
						.split('\n')
						.filter((l) => l.trim())
						.map((l) => `${indent}${l.trim()}`)
				),
				leanLines: null,
				verifiedGivenAdmitted: vga.length ? vga : undefined,
				errorMessage: errMsg,
				children: buildGeneratedChildren(rawSteps, stepId),
				expanded: prev?.expanded ?? false,
				richText: rawSteps[0]?.text,
				leanStepId: rawSteps[0]?.id,
				hybridSpan: {
					startLine: bodyStart,
					startChar: 0,
					endLine: bodyEndExcl - 1,
					endChar: (rawLines[rawLines.length - 1] ?? '').length
				}
			});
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
					if (is.origin === 'generated' || is.folded || is.leanSpans.length === 0) continue;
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
							(it.children ?? []).filter((c) => c.origin !== 'generated' && !c.folded)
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
						const displayIndent =
							depth > 0 && rawIndent.length <= parentIndent.length ? `${parentIndent}  ` : rawIndent;
						const stepPath = [...parentPath, out.length];
						const prev = matchPrevStep(declPrev, stepPath, primary.id, g.startLine, primary.kind);
						const stepId = prev?.id ?? makeBlockId('step');
						const errMsg = ownEndExcl > g.startLine ? findError(g.startLine, ownEndExcl) : undefined;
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
								: primary.sourceMode === 'english'
									? 'english'
									: primary.sourceMode === 'lean'
										? 'lean'
										: (prevLang ?? headerLanguage);

						let leanLines: string[] | null = null;
						let englishLines: string[] | null = null;
						if (language === 'english') {
							const ls = g.items
								.map((m) => m.leanSource)
								.filter((x): x is string => typeof x === 'string' && x.trim().length > 0);
							leanLines =
								ls.length > 0
									? ls.flatMap((x) => x.split('\n').map((l) => `  ${l.trim()}`))
									: !hasErr
										? []
										: null;
						} else if (!hasErr) {
							const eng = g.items.flatMap((m) =>
								m.englishSource?.trim() && !m.englishSource.includes('sorryAx')
									? m.englishSource.split('\n').map((l) => `${displayIndent}${l.trim()}`)
									: []
							);
							if (eng.length > 0) englishLines = eng;
						}

						const vga = Array.from(
							new Set(g.items.flatMap((it) => it.verifiedGivenAdmitted ?? []))
						).sort((a, b) => a - b);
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

						out.push({
							id: stepId,
							origin: 'authored',
							kind: primary.kind,
							language,
							status: deriveStepStatus(
								errMsg,
								partial,
								Boolean(hasAdmittedStep(primary) || g.items.some(hasAdmittedStep)),
								vga
							),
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
								endLine: Math.max(g.startLine, subtreeEndExcl - 1),
								endChar: (hybridLines[Math.max(g.startLine, subtreeEndExcl - 1)] ?? '').length
							}
						});
						cursor = subtreeEndExcl;
					} else {
						const lineText = hybridLines[cursor] ?? '';
						if (lineText.trim() && lineText.trim() !== '·') {
							const stepPath = [...parentPath, out.length];
							const prev = matchPrevStep(declPrev, stepPath, undefined, cursor);
							const errMsg = findError(cursor, cursor + 1);
							out.push({
								id: prev?.id ?? makeBlockId('unres'),
								origin: 'authored',
								kind: prev?.kind ?? 'step',
								language: prev?.language ?? prevLangByLine.get(cursor) ?? headerLanguage,
								status: errMsg ? 'error' : 'unresolved',
								rawLines: [lineText],
								indent: leadingWhitespace(lineText) || '  ',
								nestingDepth: prev?.nestingDepth ?? depth,
								englishLines: null,
								leanLines: null,
								errorMessage: errMsg,
								children: [],
								expanded: false,
								hybridSpan: {
									startLine: cursor,
									startChar: 0,
									endLine: cursor,
									endChar: lineText.length
								}
							});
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

export interface ReconcilableStep {
	id: string;
	anchorHash?: string;
	goalFingerprint?: string;
	parentGoalAnchor?: string;
	kind: string;
	sourceText?: string;
}

export interface ReconciledStep<T extends ReconcilableStep> {
	stableId: string;
	step: T;
	matchKind: 'exact' | 'edited' | 'inserted';
}

export interface StepUIState {
	expanded: Set<string>;
	selectedId: string | null;
}

export interface ReconciliationResult<T extends ReconcilableStep> {
	steps: ReconciledStep<T>[];
	uiState: StepUIState;
	nextCounter: number;
}

const exactKey = (s: ReconcilableStep) =>
	`${s.parentGoalAnchor ?? ''}|${s.kind}|${s.anchorHash ?? ''}`;

function tokenizeStep(text?: string): Set<string> {
	const out = new Set<string>();
	if (!text) return out;
	let start = -1;
	const flush = (end: number) => {
		if (start >= 0 && end > start) out.add(text.slice(start, end).toLowerCase());
		start = -1;
	};
	for (let i = 0; i < text.length; i++) {
		const ch = text[i];
		const sep = ch <= ' ' || '.,;:()[]{}<>'.includes(ch);
		if (sep) flush(i);
		else if (start < 0) start = i;
	}
	flush(text.length);
	return out;
}

function editSimilarity(prev: ReconcilableStep, next: ReconcilableStep): number {
	if (prev.kind !== next.kind || (prev.parentGoalAnchor ?? '') !== (next.parentGoalAnchor ?? ''))
		return 0;
	let score = 0;
	if (prev.goalFingerprint && next.goalFingerprint && prev.goalFingerprint === next.goalFingerprint)
		score += 2.0;
	const a = tokenizeStep(prev.sourceText);
	const b = tokenizeStep(next.sourceText);
	if (a.size > 0 && b.size > 0) {
		let inter = 0;
		for (const tok of a) if (b.has(tok)) inter++;
		const j = inter / (a.size + b.size - inter);
		if (j >= 0.35) score += 2.0 * j;
	}
	return score;
}

/** Reconcile newly inspected steps against existing `StepNode`s, preserving stable IDs, fold state, and authored sources. */
export function reconcileSteps<T extends ReconcilableStep>(
	declName: string,
	prev: ReconciledStep<T>[],
	next: T[],
	uiState: StepUIState = { expanded: new Set(), selectedId: null },
	startCounter = 1
): ReconciliationResult<T> {
	let counter = startCounter;
	const usedPrev = new Set<number>();
	const result: Array<ReconciledStep<T> | null> = new Array(next.length).fill(null);

	const exactBuckets = new Map<string, number[]>();
	prev.forEach((p, idx) => {
		if (!p.step.anchorHash) return;
		const k = exactKey(p.step);
		const arr = exactBuckets.get(k) ?? [];
		arr.push(idx);
		exactBuckets.set(k, arr);
	});
	next.forEach((n, ni) => {
		if (!n.anchorHash) return;
		const bucket = exactBuckets.get(exactKey(n));
		const pi = bucket?.find((idx) => !usedPrev.has(idx));
		if (pi !== undefined) {
			usedPrev.add(pi);
			result[ni] = { stableId: prev[pi].stableId, step: n, matchKind: 'exact' };
		}
	});

	for (let ni = 0; ni < next.length; ni++) {
		if (result[ni]) continue;
		let bestPi = -1;
		let bestScore = 0;
		for (let pi = 0; pi < prev.length; pi++) {
			if (usedPrev.has(pi)) continue;
			const sc = editSimilarity(prev[pi].step, next[ni]);
			if (sc > bestScore) {
				bestScore = sc;
				bestPi = pi;
			}
		}
		if (bestPi >= 0 && bestScore >= 1.0) {
			usedPrev.add(bestPi);
			result[ni] = { stableId: prev[bestPi].stableId, step: next[ni], matchKind: 'edited' };
		} else {
			result[ni] = {
				stableId: `step:${declName}:r${counter++}`,
				step: next[ni],
				matchKind: 'inserted'
			};
		}
	}

	const steps = result as ReconciledStep<T>[];
	const surviving = new Set(steps.map((s) => s.stableId));
	const expanded = new Set<string>();
	for (const id of uiState.expanded) if (surviving.has(id)) expanded.add(id);
	return {
		steps,
		uiState: {
			expanded,
			selectedId:
				uiState.selectedId && surviving.has(uiState.selectedId) ? uiState.selectedId : null
		},
		nextCounter: counter
	};
}
