import type {
	Diagnostic,
	DocumentInspection,
	ImplicitDetail,
	InteractiveDecl,
	InteractiveStep,
	TextPart
} from '$lib/lean/client';
import {
	cloneHybrid,
	leadingWhitespace,
	makeStepId,
	type HybridDecl,
	type HybridDetail,
	type HybridDocument,
	type HybridStep,
	type StepLanguage
} from './types.ts';
import { computeHybridLineSpans, serializeHybrid } from './serialize.ts';

function flattenBranchSteps(arr: InteractiveStep[]): InteractiveStep[] {
	const flat: InteractiveStep[] = [];
	for (const s of arr) {
		if (s.kind === 'branch' && s.children && s.children.length > 0) {
			flat.push(...flattenBranchSteps(s.children));
		} else {
			flat.push(s);
			if (s.children && s.children.length > 0) {
				const sEndLine = s.leanSpans[0]?.endLine ?? s.leanSpans[0]?.startLine ?? -1;
				const distinctChildren = s.children.filter(
					(c) => c.leanSpans.length > 0 && c.leanSpans[0].startLine > sEndLine
				);
				if (distinctChildren.length > 0) {
					flat.push(...flattenBranchSteps(distinctChildren));
				}
			}
		}
	}
	return flat;
}

export function sanitizeEnglishText(s: string): string {
	return /\bsorryAx\b/.test(s) ? '⋯ [unresolved]' : s;
}

function stepToHybridDetail(child: InteractiveStep, fallbackId: string): HybridDetail | null {
	const flatten = (parts: TextPart[]): string =>
		parts.map((p) => (p.kind === 'atom' ? flatten(p.children) : p.text)).join('');
	const eng = sanitizeEnglishText((child.englishSource ?? flatten(child.text ?? [])).trim());
	if (!eng) return null;
	const subChildren = (child.children ?? [])
		.map((c, idx) => stepToHybridDetail(c, `${fallbackId}:${idx}`))
		.filter((x): x is HybridDetail => x !== null);
	return {
		id: child.id || fallbackId,
		kind: child.kind,
		summary: eng,
		englishText: eng,
		leanTactic: child.leanSource ?? child.tactic ?? '',
		richText: child.text,
		children: subChildren.length > 0 ? subChildren : undefined,
		hasExpansion: subChildren.length > 0 || Boolean(child.hasExpansion),
		expanded: false
	};
}

function hasAdmittedStep(step: InteractiveStep): boolean {
	return Boolean(step.admitted) || step.kind === 'gap' || (step.children ?? []).some(hasAdmittedStep);
}

function buildDetailsFromSteps(steps: InteractiveStep[], parentId: string): HybridDetail[] {
	const out: HybridDetail[] = [];
	for (const st of steps) {
		const hasGenChildren = (st.children ?? []).some((c) => c.origin === 'generated');
		if (!hasGenChildren && st.implicitDetails && st.implicitDetails.length > 0) {
			st.implicitDetails.forEach((d: ImplicitDetail, idx: number) => {
				const txt = sanitizeEnglishText(d.summary);
				const det: HybridDetail = {
					id: `${parentId}:imp:${idx}`,
					kind: d.kind,
					summary: txt,
					englishText: txt,
					leanTactic: d.leanTactic
				};
				if ((d.depth ?? 0) > 0 && out.length > 0) {
					const parent = out[out.length - 1];
					parent.children = [...(parent.children ?? []), det];
					parent.hasExpansion = true;
				} else {
					out.push(det);
				}
			});
		}
		if (st.children && st.children.length > 0) {
			st.children.forEach((child, idx) => {
				const det = stepToHybridDetail(child, `${parentId}:child:${idx}`);
				if (det) out.push(det);
			});
		}
	}
	return out;
}

/**
 * Reconcile Lean `Distill.inspect` + `diagnostics` into `HybridDocument`.
 *
 * When `inspection` contains declarations from Lean's syntax tree, declaration boundaries,
 * header/body splits, step boundaries (including multi-line steps), nesting depth, and step
 * language (`english` vs `lean`) are built authoritatively from Lean's RPC response without
 * regex parsing or positional fallback matching.
 */
export function reconcileInspection(
	doc: HybridDocument,
	inspection: DocumentInspection | null,
	diagnostics: Diagnostic[]
): HybridDocument {
	const errorDiags = diagnostics.filter((d) => d.severity === 1);
	const findErrorForRange = (startLine: number, endLineExclusive: number): string | undefined => {
		for (const d of errorDiags) {
			const l = d.range.start.line;
			if (l >= startLine && l < Math.max(startLine + 1, endLineExclusive)) {
				return d.message;
			}
		}
		return undefined;
	};

	const declsFromInspect = inspection?.declarations ?? [];

	// If no inspection declarations are available (e.g. parse error or cold start), only update
	// diagnostics on the existing document without overwriting structure.
	if (!inspection || declsFromInspect.length === 0) {
		const next = cloneHybrid(doc);
		if (!next.structuredFromLean) return next;
		const spans = computeHybridLineSpans(next);
		for (let di = 0; di < next.declarations.length; di++) {
			const hDecl = next.declarations[di];
			const dSpan = spans.declSpans[di];
			if (!dSpan) continue;
			for (let si = 0; si < hDecl.steps.length; si++) {
				const st = hDecl.steps[si];
				const stSpan = dSpan.stepSpans[si];
				if (!stSpan) continue;
				const errMsg = findErrorForRange(stSpan.start, stSpan.end);
				if (errMsg) {
					st.unresolved = true;
					st.errorMessage = errMsg;
				}
			}
		}
		return next;
	}

	// Build authoritative structure directly from Lean's syntax tree & InfoTree spans!
	const hybridLines = serializeHybrid(doc).split('\n');

	// Preserve existing UI expand/collapse state & prior step origins (for unresolved lines)
	const prevStepByKey = new Map<string, HybridStep>();
	const prevOriginByLine = new Map<number, StepLanguage>();
	if (doc.structuredFromLean) {
		const prevSpans = computeHybridLineSpans(doc);
		for (let di = 0; di < doc.declarations.length; di++) {
			const pd = doc.declarations[di];
			const pSpan = prevSpans.declSpans[di];
			for (let si = 0; si < pd.steps.length; si++) {
				const ps = pd.steps[si];
				const rawKey = `${pd.declName}::${ps.rawLines.join('\n')}`;
				prevStepByKey.set(rawKey, ps);
				const sp = pSpan?.stepSpans[si];
				if (sp) {
					for (let ln = sp.start; ln < sp.end; ln++) {
						prevOriginByLine.set(ln, ps.origin);
					}
				}
			}
		}
	}

	const sortedDecls = [...declsFromInspect].sort((a, b) => {
		const aStart = Math.min(a.span.startLine, a.headerSpan?.startLine ?? a.span.startLine);
		const bStart = Math.min(b.span.startLine, b.headerSpan?.startLine ?? b.span.startLine);
		return aStart - bStart;
	});

	// Determine effective start line for each declaration (including preceding `@[...]` attributes)
	const DECL_HDR_RE = /^(?:distill\s+)?(?:theorem|lemma|example|def|inductive|structure|class|instance)\b/;
	const declStartLines = sortedDecls.map((iDecl) => {
		let start = Math.min(iDecl.span.startLine, iDecl.headerSpan?.startLine ?? iDecl.span.startLine);
		start = Math.max(0, Math.min(start, hybridLines.length));
		// If a stale/shifted span landed on an indented line inside a header, walk back to column-0 header start
		if (start < hybridLines.length && !DECL_HDR_RE.test((hybridLines[start] ?? '').trim())) {
			let probe = start;
			while (probe > 0 && probe > start - 6) {
				probe--;
				const t = (hybridLines[probe] ?? '').trim();
				if (leadingWhitespace(hybridLines[probe] ?? '').length === 0 && DECL_HDR_RE.test(t)) {
					start = probe;
					break;
				}
			}
		}
		while (start > 0 && (hybridLines[start - 1] ?? '').trim().startsWith('@[')) {
			start--;
		}
		return Math.max(0, Math.min(start, hybridLines.length));
	});

	const firstDeclStart = declStartLines[0] ?? hybridLines.length;
	const preambleLines = hybridLines.slice(0, firstDeclStart);
	const declarations: HybridDecl[] = [];

	for (let di = 0; di < sortedDecls.length; di++) {
		const iDecl: InteractiveDecl = sortedDecls[di];
		const declStart = declStartLines[di];
		const nextDeclStart = di + 1 < sortedDecls.length ? declStartLines[di + 1] : hybridLines.length;
		const headerOrigin: StepLanguage = iDecl.headerOrigin === 'english' ? 'english' : 'lean';
		const isTermProof = Boolean(iDecl.isTermProof);
		const inspectedSteps = flattenBranchSteps(iDecl.steps ?? []);
		let headerEnd = iDecl.headerSpan ? iDecl.headerSpan.endLine : iDecl.bodySpan ? Math.max(declStart, iDecl.bodySpan.startLine - 1) : iDecl.span.startLine;
		if (isTermProof && iDecl.span.endLine > declStart) {
			const firstLineText = hybridLines[declStart] ?? '';
			headerEnd = firstLineText.includes(':=') && firstLineText.trimEnd().endsWith(':=') ? declStart : iDecl.span.endLine;
		}
		if (headerOrigin === 'lean' && !isTermProof) {
			for (let ln = declStart; ln <= Math.min(headerEnd, nextDeclStart - 1); ln++)
				if (/:=\s*by\b/.test(hybridLines[ln] ?? '')) { headerEnd = ln; break; }
		}
		const isNonProof = iDecl.role === 'definition' || iDecl.role === 'structure' || iDecl.role === 'inductive' || iDecl.role === 'axiom' || iDecl.role === 'opaque';
		if (isNonProof) {
			headerEnd = Math.max(headerEnd, iDecl.span.endLine);
			for (let ln = headerEnd + 1; ln < nextDeclStart; ln++)
				if ((hybridLines[ln] ?? '').trim().length > 0 && leadingWhitespace(hybridLines[ln] ?? '').length > 0) headerEnd = ln;
		}
		headerEnd = Math.max(declStart, Math.min(headerEnd, nextDeclStart - 1));
		const rawHeaderLines = hybridLines.slice(declStart, headerEnd + 1);
		if (headerOrigin === 'english' && !rawHeaderLines.some((l) => /^\s*distill\b/.test(l))) return doc;
		const englishHeaderLines = headerOrigin === 'lean' && iDecl.englishHeader
			? (isNonProof ? iDecl.englishHeader.split('\n') : [...iDecl.englishHeader.split('\n'), 'proof'])
			: null;
		const leanHeaderLines =
			headerOrigin === 'english' && iDecl.leanHeader ? iDecl.leanHeader.split('\n') : null;
		// Compute proof body line range [bodyStart, bodyEndExclusive)
		const bodyStart = headerEnd + 1;
		const maxStepEndLine = inspectedSteps.reduce((mx, s) => s.leanSpans.reduce((m, sp) => Math.max(m, sp.endLine), mx), iDecl.bodySpan?.endLine ?? iDecl.span.endLine);
		// Include any indented proof lines between headerEnd+1 and nextDeclStart (e.g. unresolved lines)
		let bodyEndExclusive = Math.min(nextDeclStart, Math.max(bodyStart, maxStepEndLine + 1));
		for (let ln = bodyStart; ln < nextDeclStart; ln++) {
			const lineText = hybridLines[ln] ?? '';
			if (lineText.trim().length > 0 && leadingWhitespace(lineText).length > 0) bodyEndExclusive = Math.max(bodyEndExclusive, ln + 1);
		}
		const steps: HybridStep[] = [];
		let inlineTermEnglishLines: string[] | undefined;
		let inlineTermRichText: TextPart[] | undefined;
		if (isTermProof && bodyStart >= bodyEndExclusive) {
			// Single-line term proof (e.g. `theorem add_zero_eq (n : Nat) : n + 0 = n := rfl`)
			if (inspectedSteps.length > 0) {
				inlineTermEnglishLines = inspectedSteps.flatMap((is) =>
					(is.englishSource ?? '')
						.split('\n')
						.filter((l) => l.trim().length > 0)
						.map((l) => `  ${l.trim()}`)
				);
				inlineTermRichText = inspectedSteps[0]?.text;
			}
		} else if (isTermProof && bodyStart < bodyEndExclusive) {
			// Multi-line term proof body
			const rawLines = hybridLines.slice(bodyStart, bodyEndExclusive);
			const indent = leadingWhitespace(rawLines[0] ?? '') || '  ';
			const prev = prevStepByKey.get(`${iDecl.declName}::${rawLines.join('\n')}`);
			const errMsg = findErrorForRange(bodyStart, bodyEndExclusive);
			steps.push({
				id: prev?.id ?? makeStepId('term'),
				origin: 'lean',
				rawLines,
				indent,
				nestingDepth: 0,
				englishLines: inspectedSteps.flatMap((is) =>
					(is.englishSource ?? '')
						.split('\n')
						.filter((l) => l.trim().length > 0)
						.map((l) => `${indent}${l.trim()}`)
				),
				leanLines: null,
				unresolved: Boolean(errMsg),
				admitted: inspectedSteps.some((it) => Boolean(it.admitted)),
				verifiedGivenAdmitted: Array.from(new Set(inspectedSteps.flatMap((it) => it.verifiedGivenAdmitted ?? []))).sort((a, b) => a - b),
				errorMessage: errMsg,
				details: buildDetailsFromSteps(inspectedSteps, prev?.id ?? 'term'),
				expanded: prev?.expanded ?? false,
				richText: inspectedSteps[0]?.text,
				hybridSpan: {
					startLine: bodyStart,
					startChar: 0,
					endLine: bodyEndExclusive - 1,
					endChar: (rawLines[rawLines.length - 1] ?? '').length
				},
				kind: inspectedSteps[0]?.kind ?? 'step'
			});
		} else {
			// Tactic proof: group inspected steps by their exact Lean syntax spans [startLine, endLine]
			type StepGroup = {
				startLine: number;
				endLine: number;
				items: InteractiveStep[];
			};
			const groups: StepGroup[] = [];
			for (const is of inspectedSteps) {
				if (is.leanSpans.length === 0) continue;
				const sStart = Math.min(...is.leanSpans.map((sp) => sp.startLine));
				const sEnd = Math.max(...is.leanSpans.map((sp) => sp.endLine));
				if (sStart < bodyStart || sStart >= nextDeclStart) continue;
				const existing = groups.find((g) => sStart <= g.endLine && sEnd >= g.startLine);
				if (existing) {
					existing.startLine = Math.min(existing.startLine, sStart);
					existing.endLine = Math.max(existing.endLine, sEnd);
					existing.items.push(is);
				} else {
					groups.push({ startLine: sStart, endLine: Math.min(sEnd, nextDeclStart - 1), items: [is] });
				}
			}
			groups.sort((a, b) => a.startLine - b.startLine);
			// Walk [bodyStart, bodyEndExclusive), emitting Lean-structured steps and any uncovered
			// non-empty lines (e.g. unresolved lines with parse/elab errors) in exact line order.
			let cursor = bodyStart;
			let gi = 0;
			while (cursor < bodyEndExclusive) {
				if (gi < groups.length && groups[gi].startLine === cursor) {
					const g = groups[gi++];
					const rawLines = hybridLines.slice(g.startLine, g.endLine + 1);
					const indent = leadingWhitespace(rawLines[0] ?? '') || '  ';
					const primary = g.items[0];
					const prev = prevStepByKey.get(`${iDecl.declName}::${rawLines.join('\n')}`);
					const stepId = prev?.id ?? makeStepId('step');
					const errMsg = findErrorForRange(g.startLine, g.endLine + 1);
					// Check if Lean's tactic syntax span actually consumed the last line (partial span = parse error recovery)
					const lastLineTrimLen = (rawLines[rawLines.length - 1] ?? '').trimEnd().length;
					const maxSpanEndChar = g.items.reduce(
						(mx, it) =>
							it.leanSpans.reduce(
								(m, sp) => (sp.endLine === g.endLine ? Math.max(m, sp.endChar) : m),
								mx
							),
						0
					);
					const partialSpanRecovery =
						errorDiags.length > 0 &&
						primary.sourceMode !== 'english' &&
						lastLineTrimLen > 0 &&
						maxSpanEndChar < lastLineTrimLen;
					const isUnresolved = Boolean(errMsg) || partialSpanRecovery;
					const origin: StepLanguage =
						primary.sourceMode === 'english'
							? 'english'
							: primary.sourceMode === 'lean'
								? 'lean'
								: headerOrigin === 'english'
									? 'english'
									: isUnresolved
										? (prev?.origin ?? prevOriginByLine.get(g.startLine) ?? 'lean')
										: 'lean';
					let leanLines: string[] | null = null;
					let englishLines: string[] | null = null;
					if (origin === 'english') {
						const leanSources = g.items
							.map((m) => m.leanSource)
							.filter((ls): ls is string => typeof ls === 'string' && ls.trim().length > 0);
						if (leanSources.length > 0) {
							leanLines = leanSources.flatMap((ls) =>
								ls.split('\n').map((l) => `  ${l.trim()}`)
							);
						} else if (!isUnresolved) {
							leanLines = [];
						}
					} else if (!isUnresolved) {
						const collectEng = (it: InteractiveStep, ind: string): string[] => {
							const out: string[] = [];
							const es = it.englishSource;
							if (typeof es === 'string' && es.trim().length > 0 && !es.includes('sorryAx'))
								out.push(...es.split('\n').map((l) => `${ind}${l.trim()}`));
							for (const ch of it.children ?? [])
								if (ch.origin !== 'generated') out.push(...collectEng(ch, `${ind}  `));
							return out;
						};
						const collected = g.items.flatMap((m) => collectEng(m, indent));
						if (collected.length > 0) englishLines = collected;
					}
					steps.push({
						id: stepId,
						origin,
						rawLines,
						indent,
						nestingDepth: primary.nestingDepth ?? 0,
						englishLines,
						leanLines,
						unresolved: isUnresolved,
						admitted: Boolean(hasAdmittedStep(primary) || g.items.some(hasAdmittedStep)),
						verifiedGivenAdmitted: Array.from(new Set(g.items.flatMap((it) => it.verifiedGivenAdmitted ?? []))).sort((a, b) => a - b),
						errorMessage: errMsg,
						details: prev?.details?.some((d) => d.children?.length || d.expanded)
							? prev.details
							: buildDetailsFromSteps(g.items, stepId),
						expanded: prev?.expanded ?? false,
						richText: g.items.flatMap((it) => it.text ?? []),
						leanStepId: primary.id,
						hasExpansion: Boolean(primary.hasExpansion || g.items.some((it) => it.hasExpansion)),
						hybridSpan: {
							startLine: g.startLine,
							startChar: 0,
							endLine: g.endLine,
							endChar: (rawLines[rawLines.length - 1] ?? '').length
						},
						kind: primary.kind
					});
					cursor = g.endLine + 1;
				} else {
					const lineText = hybridLines[cursor] ?? '';
					if (lineText.trim().length > 0 && lineText.trim() !== '·') {
						const indent = leadingWhitespace(lineText) || '  ';
						const prev = prevStepByKey.get(`${iDecl.declName}::${lineText}`);
						const errMsg = findErrorForRange(cursor, cursor + 1);
						const origin: StepLanguage =
							prev?.origin ?? prevOriginByLine.get(cursor) ?? headerOrigin;
						steps.push({
							id: prev?.id ?? makeStepId('unres'),
							origin,
							rawLines: [lineText],
							indent,
							nestingDepth: prev?.nestingDepth ?? 0,
							englishLines: null,
							leanLines: null,
							unresolved: Boolean(errMsg),
							errorMessage: errMsg,
							details: [],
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
		}
		const trailingLines = hybridLines.slice(bodyEndExclusive, nextDeclStart);
		declarations.push({
			id: iDecl.id || `decl_${di}_${iDecl.declName}`,
			declName: iDecl.declName,
			title: iDecl.title ?? undefined,
			role: iDecl.role ?? undefined,
			headerOrigin,
			rawHeaderLines,
			englishHeaderLines,
			leanHeaderLines,
			isTermProof,
			statementRichText: iDecl.statement ?? undefined,
			inlineTermEnglishLines,
			inlineTermRichText,
			steps,
			trailingLines
		});
	}

	return {
		preambleLines,
		declarations,
		structuredFromLean: true
	};
}


export interface ReconcilableStep {
	id: string;
	anchorHash?: string;
	parentGoalAnchor?: string;
	kind: string;
	sourceText?: string;
	goalFingerprint?: string;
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
	`${s.parentGoalAnchor ?? ''}::${s.anchorHash && s.anchorHash.length > 0 ? s.anchorHash : `${s.kind}:${s.sourceText ?? ''}`}`;

const tokenizeStep = (text?: string) =>
	new Set((text ?? '').toLowerCase().split(/[^a-z0-9_∈⊆∩∪∧∨→∀∃]+/u).filter(Boolean));

function editSimilarity(prev: ReconcilableStep, next: ReconcilableStep): number {
	let score = 0, weight = 0;
	if (prev.parentGoalAnchor || next.parentGoalAnchor) {
		weight += 0.25;
		if (prev.parentGoalAnchor && prev.parentGoalAnchor === next.parentGoalAnchor) score += 0.25;
	}
	if (prev.goalFingerprint || next.goalFingerprint) {
		weight += 0.35;
		if (prev.goalFingerprint && prev.goalFingerprint === next.goalFingerprint) score += 0.35;
	}
	weight += 0.15;
	if (prev.kind === next.kind) score += 0.15;
	const a = tokenizeStep(prev.sourceText), b = tokenizeStep(next.sourceText);
	let inter = 0;
	for (const tok of a) if (b.has(tok)) inter++;
	const union = a.size + b.size - inter;
	weight += 0.4;
	score += 0.4 * (union === 0 ? 0 : inter / union);
	return weight === 0 ? 0 : score / weight;
}

export function reconcileSteps<T extends ReconcilableStep>(
	declName: string,
	prevSteps: ReconciledStep<T>[],
	nextSteps: T[],
	prevUIState: StepUIState = { expanded: new Set(), selectedId: null },
	initialCounter = 1,
	editThreshold = 0.45
): ReconciliationResult<T> {
	let counter = initialCounter;
	const m = prevSteps.length, n = nextSteps.length;
	const prevKeys = prevSteps.map((p) => exactKey(p.step));
	const nextKeys = nextSteps.map(exactKey);
	const dp: number[][] = Array.from({ length: m + 1 }, () => new Array<number>(n + 1).fill(0));
	for (let i = m - 1; i >= 0; i--) {
		for (let j = n - 1; j >= 0; j--) {
			dp[i][j] = prevKeys[i] === nextKeys[j] ? 1 + dp[i + 1][j + 1] : Math.max(dp[i + 1][j], dp[i][j + 1]);
		}
	}
	const anchors: Array<[number, number]> = [];
	for (let i = 0, j = 0; i < m && j < n; ) {
		if (prevKeys[i] === nextKeys[j]) { anchors.push([i++, j++]); }
		else if (dp[i + 1][j] >= dp[i][j + 1]) i++;
		else j++;
	}
	const assigned: Array<ReconciledStep<T> | null> = new Array(n).fill(null);
	for (const [pi, nj] of anchors) {
		assigned[nj] = { stableId: prevSteps[pi].stableId, step: nextSteps[nj], matchKind: 'exact' };
	}
	const boundaries: Array<[number, number]> = [[-1, -1], ...anchors, [m, n]];
	for (let b = 0; b < boundaries.length - 1; b++) {
		const [pStart, nStart] = boundaries[b];
		const [pEnd, nEnd] = boundaries[b + 1];
		const candidates: Array<{ pi: number; nj: number; score: number }> = [];
		for (let pi = pStart + 1; pi < pEnd; pi++) {
			for (let nj = nStart + 1; nj < nEnd; nj++) {
				const score = editSimilarity(prevSteps[pi].step, nextSteps[nj]);
				if (score >= editThreshold) candidates.push({ pi, nj, score });
			}
		}
		candidates.sort((a, c) => c.score - a.score);
		const usedP = new Set<number>(), usedN = new Set<number>();
		for (const c of candidates) {
			if (usedP.has(c.pi) || usedN.has(c.nj)) continue;
			usedP.add(c.pi); usedN.add(c.nj);
			assigned[c.nj] = { stableId: prevSteps[c.pi].stableId, step: nextSteps[c.nj], matchKind: 'edited' };
		}
	}
	const finalSteps: ReconciledStep<T>[] = nextSteps.map((step, nj) =>
		assigned[nj] ?? { stableId: `step:${declName}:r${counter++}`, step, matchKind: 'inserted' }
	);
	const surviving = new Set(finalSteps.map((s) => s.stableId));
	const expanded = new Set([...prevUIState.expanded].filter((id) => surviving.has(id)));
	const selectedId = prevUIState.selectedId && surviving.has(prevUIState.selectedId) ? prevUIState.selectedId : null;
	return { steps: finalSteps, uiState: { expanded, selectedId }, nextCounter: counter };
}
