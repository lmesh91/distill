import type {
	Diagnostic,
	DocumentInspection,
	ImplicitDetail,
	InteractiveDecl,
	InteractiveStep,
	TextPart,
	RpcSpan
} from '$lib/lean/client';

export type StepLanguage = 'english' | 'lean';

export interface HybridDetail {
	id: string;
	kind: string;
	summary: string;
	englishText: string;
	leanTactic: string;
	hasExpansion?: boolean;
	expanded?: boolean;
	children?: HybridDetail[];
	richText?: TextPart[];
}

export interface HybridStep {
	id: string;
	/** The language this step was authored in (derived from Lean syntax tree `sourceMode`). */
	origin: StepLanguage;
	/** Exact authored lines stored in the hybrid .lean source. */
	rawLines: string[];
	/** Indentation prefix in the hybrid source (default "  "). */
	indent: string;
	/** Nesting depth from Lean's syntax/InfoTree hierarchy (`0` = top-level proof step). */
	nestingDepth: number;
	/** Generated English lines (populated from Lean inspect when origin === 'lean'). */
	englishLines: string[] | null;
	/** Generated Lean lines (populated from Lean inspect when origin === 'english').
	 *  An empty array `[]` means the step is definitionally implicit in Lean (no tactic needed). */
	leanLines: string[] | null;
	/** True when the authored text failed to parse or elaborate cleanly. */
	unresolved: boolean;
	/** True when this step was admitted via sentence-level error recovery (`sorry -- admitted`). */
	admitted?: boolean;
	/** 1-based step indices of admitted hypotheses this step depends on. */
	verifiedGivenAdmitted?: number[];
	/** Optional error message for unresolved steps. */
	errorMessage?: string;
	/** Expandable detail lines generated automatically for this step (folded by default). */
	details: HybridDetail[];
	/** Whether the user has expanded this step's details in the Distill view. */
	expanded: boolean;
	/** Rich text parts with hoverable atoms from Lean inspect. */
	richText?: TextPart[];
	/** Source spans in the hybrid .lean document (0-based lines). */
	hybridSpan?: RpcSpan;
	/** Step kind from Lean inspect (intro, have, close, step, gap, branch). */
	kind?: string;
	/** Lean-side step ID for `Distill.expandStep` RPC. */
	leanStepId?: string;
	/** Whether Lean reports hierarchical expansion children via `Distill.expandStep`. */
	hasExpansion?: boolean;
}

export interface HybridDecl {
	id: string;
	declName: string;
	title?: string;
	role?: string;
	headerOrigin: StepLanguage;
	/** Exact authored header lines in the hybrid .lean source (from Lean's `headerSpan`). */
	rawHeaderLines: string[];
	/** Generated English header lines (when headerOrigin === 'lean'). */
	englishHeaderLines: string[] | null;
	/** Generated Lean header lines (when headerOrigin === 'english'). */
	leanHeaderLines: string[] | null;
	/** Whether this declaration is a term-mode proof (from Lean's `isTermProof`). */
	isTermProof: boolean;
	/** Statement rich text (for hover atoms in header). */
	statementRichText?: TextPart[];
	/** English lines for single-line term proofs (e.g. `theorem add_zero_eq (n : Nat) : n + 0 = n := rfl`). */
	inlineTermEnglishLines?: string[];
	inlineTermRichText?: TextPart[];
	steps: HybridStep[];
	trailingLines: string[];
}

export interface HybridDocument {
	preambleLines: string[];
	declarations: HybridDecl[];
	/** True once declaration/step boundaries have been populated from Lean's `Distill.inspect` RPC. */
	structuredFromLean: boolean;
}

export interface ViewLineOwner {
	kind: 'preamble' | 'header' | 'step' | 'detail' | 'trailing';
	declIdx?: number;
	stepIdx?: number;
	detailIdx?: number;
	detailId?: string;
	detailDepth?: number;
	/** 0-based line index in the serialized hybrid .lean document. */
	hybridLine: number;
	/** Exact step ID when kind === 'step' or 'detail'. */
	stepId?: string;
}

export interface ProjectedView {
	view: StepLanguage;
	text: string;
	lines: string[];
	owners: ViewLineOwner[];
	/** Map from 0-based view line -> 0-based hybrid line. */
	viewToHybridLine: number[];
	/** Map from 0-based hybrid line -> 0-based view line(s). */
	hybridToViewLines: Map<number, number[]>;
}

export interface HybridHistory {
	past: HybridDocument[];
	present: HybridDocument;
	future: HybridDocument[];
}

let nextStepUid = 1;
function makeStepId(prefix = 's'): string {
	return `${prefix}_${nextStepUid++}`;
}

function leadingWhitespace(line: string): string {
	let i = 0;
	while (i < line.length && (line[i] === ' ' || line[i] === '\t')) i++;
	return line.slice(0, i);
}

/** Deep-clone a HybridDocument so undo snapshots are completely immutable. */
export function cloneHybrid(doc: HybridDocument): HybridDocument {
	return {
		preambleLines: [...doc.preambleLines],
		structuredFromLean: doc.structuredFromLean,
		declarations: doc.declarations.map((d) => ({
			...d,
			rawHeaderLines: [...d.rawHeaderLines],
			englishHeaderLines: d.englishHeaderLines ? [...d.englishHeaderLines] : null,
			leanHeaderLines: d.leanHeaderLines ? [...d.leanHeaderLines] : null,
			statementRichText: d.statementRichText ? [...d.statementRichText] : undefined,
			inlineTermEnglishLines: d.inlineTermEnglishLines ? [...d.inlineTermEnglishLines] : undefined,
			inlineTermRichText: d.inlineTermRichText ? [...d.inlineTermRichText] : undefined,
			steps: d.steps.map((s) => ({
				...s,
				rawLines: [...s.rawLines],
				englishLines: s.englishLines ? [...s.englishLines] : null,
				leanLines: s.leanLines ? [...s.leanLines] : null,
				details: s.details.map((det) => ({ ...det })),
				richText: s.richText ? [...s.richText] : undefined,
				verifiedGivenAdmitted: s.verifiedGivenAdmitted ? [...s.verifiedGivenAdmitted] : undefined,
				hybridSpan: s.hybridSpan ? { ...s.hybridSpan } : undefined
			})),
			trailingLines: [...d.trailingLines]
		}))
	};
}

export function createHybridHistory(initial: HybridDocument): HybridHistory {
	return { past: [], present: cloneHybrid(initial), future: [] };
}

export function pushHybridHistory(history: HybridHistory, next: HybridDocument): HybridHistory {
	const past = [...history.past, cloneHybrid(history.present)];
	if (past.length > 200) past.shift();
	return { past, present: cloneHybrid(next), future: [] };
}

export function undoHybridHistory(history: HybridHistory): HybridHistory | null {
	if (history.past.length === 0) return null;
	const previous = history.past[history.past.length - 1];
	return {
		past: history.past.slice(0, -1),
		present: cloneHybrid(previous),
		future: [cloneHybrid(history.present), ...history.future]
	};
}

export function redoHybridHistory(history: HybridHistory): HybridHistory | null {
	if (history.future.length === 0) return null;
	const next = history.future[0];
	return {
		past: [...history.past, cloneHybrid(history.present)],
		present: cloneHybrid(next),
		future: history.future.slice(1)
	};
}

/**
 * Create an initial `HybridDocument` from raw source text before Lean's `Distill.inspect` RPC
 * has returned. Zero regex parsing: declaration boundaries, step boundaries, nesting, and
 * step languages are populated authoritatively by `reconcileInspection` from Lean's syntax tree.
 */
export function parseHybridDocument(source: string): HybridDocument {
	return {
		preambleLines: source.split('\n'),
		declarations: [],
		structuredFromLean: false
	};
}


const LEAN_CMD_RE = /^(?:import|open|namespace|end|section|variable|universe|attribute|infixl?|infixr|prefix|postfix|notation|syntax|macro|set_option|export|mutual|deriving|private|protected|noncomputable|distill|theorem|lemma|example|def|inductive|structure|class|instance|axiom|abbrev|proof|where)\b|^(?:@\[|#[a-zA-Z]|--|\/-|-\/|\|)/;
const DECL_HDR_RE = /^(?:@\[[^\]]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)?(?:distill\s+)?(?:theorem|lemma|example|def|inductive|structure|class|instance|axiom|abbrev)\b/;

export function isTopLevelProseLine(line: string): boolean {
	const t = line.trim();
	if (!t) return false;
	if (/^\s/.test(line)) return false;
	return !LEAN_CMD_RE.test(t);
}

function wrapProseLinesForLean(lines: string[], trackDecls = false): string[] {
	const out: string[] = [];
	let inBlockComment = false;
	let inDecl = false;
	for (const line of lines) {
		const t = line.trim();
		if (inBlockComment) {
			out.push(line);
			if (t.includes('-/')) inBlockComment = false;
			continue;
		}
		if (t.startsWith('/-')) {
			out.push(line);
			if (!t.includes('-/')) inBlockComment = true;
			continue;
		}
		if (trackDecls) {
			if (inDecl) {
				if (!t || /^\s/.test(line) || /^(?:proof|where|\|)/.test(t)) {
					out.push(line);
					continue;
				}
				inDecl = false;
			}
			if (DECL_HDR_RE.test(t)) {
				inDecl = true;
				out.push(line);
				continue;
			}
		}
		if (t && !/^\s/.test(line) && !LEAN_CMD_RE.test(t)) {
			out.push(`/-! ${line.replace(/-\//g, '- /')} -/`);
		} else {
			out.push(line);
		}
	}
	return out;
}

function unwrapDocCommentLines(lines: string[]): string[] {
	return lines.map((line) => {
		const m = line.match(/^\s*\/-!? ?(.*?) -\/$/);
		return m ? m[1] : line;
	});
}

function hasActiveDistillEnglishOpen(lines: string[]): boolean {
	let inBlockComment = false;
	for (const rawLine of lines) {
		let line = rawLine;
		if (inBlockComment) {
			const endIdx = line.indexOf('-/');
			if (endIdx < 0) continue;
			line = line.slice(endIdx + 2);
			inBlockComment = false;
		}
		// Strip inline block comments and detect unclosed block comments
		while (true) {
			const startIdx = line.indexOf('/-');
			if (startIdx < 0) break;
			const endIdx = line.indexOf('-/', startIdx + 2);
			if (endIdx < 0) {
				line = line.slice(0, startIdx);
				inBlockComment = true;
				break;
			}
			line = line.slice(0, startIdx) + line.slice(endIdx + 2);
		}
		const commentIdx = line.indexOf('--');
		if (commentIdx >= 0) line = line.slice(0, commentIdx);
		if (/^\s*open\b.*\bDistill\.English\b/.test(line)) return true;
	}
	return false;
}

/** Serialize the hybrid document into the single authoritative `.lean` file sent to Lean 4. */
export function serializeHybrid(doc: HybridDocument): string {
	if (!doc.structuredFromLean || doc.declarations.length === 0) {
		const raw = wrapProseLinesForLean(doc.preambleLines, true).join('\n');
		const hasDistillDecl = /^\s*distill\s+(theorem|lemma|example|def|structure|inductive)\b/m.test(raw);
		if (hasDistillDecl && !/^\s*import\s+Distill\b/m.test(raw)) {
			const needsOpen = !/^\s*open\s+.*Distill\.English\b/m.test(raw);
			const prefix = needsOpen ? 'import Distill\nopen Distill Distill.English\n\n' : 'import Distill\n\n';
			return prefix + raw;
		}
		if (hasDistillDecl && !/^\s*open\s+.*Distill\.English\b/m.test(raw)) {
			return raw.replace(/^(\s*import\s+Distill\b[^\n]*)/m, '$1\nopen Distill Distill.English');
		}
		return raw;
	}

	const out: string[] = [];
	const needsEnglishOpen = doc.declarations.some(
		(d) => d.headerOrigin === 'english' || d.steps.some((s) => s.origin === 'english')
	);

	const wrappedPreamble = wrapProseLinesForLean(doc.preambleLines, false);
	const hasDistillEnglishOpen = hasActiveDistillEnglishOpen(wrappedPreamble);
	for (const line of wrappedPreamble) {
		out.push(line);
	}

	// Ensure `open Distill.English` is active when hybrid contains English steps/headers
	if (needsEnglishOpen && !hasDistillEnglishOpen) {
		let injected = false;
		for (let idx = 0; idx < out.length; idx++) {
			if (out[idx].trim() === 'open Distill') {
				const ind = leadingWhitespace(out[idx]);
				out[idx] = `${ind}open Distill Distill.English`;
				injected = true;
				break;
			}
		}
		if (!injected) {
			const insertAt = out.findIndex((l) => l.trim().startsWith('import '));
			if (insertAt >= 0) {
				out.splice(insertAt + 1, 0, 'open Distill Distill.English');
			} else if (out.length > 0 || doc.declarations.length > 0) {
				out.unshift('import Distill', 'open Distill Distill.English', '');
			}
		}
	}

	for (const decl of doc.declarations) {
		for (const l of decl.rawHeaderLines) out.push(l);
		for (const st of decl.steps) {
			for (const l of st.rawLines) out.push(l);
		}
		for (const l of wrapProseLinesForLean(decl.trailingLines, false)) out.push(l);
	}

	return out.join('\n');
}

/** Compute 0-based hybrid line numbers for every declaration and step. */
export function computeHybridLineSpans(doc: HybridDocument): {
	preambleCount: number;
	declSpans: Array<{
		headerStart: number;
		headerEnd: number;
		stepSpans: Array<{ start: number; end: number }>;
	}>;
} {
	if (!doc.structuredFromLean || doc.declarations.length === 0) {
		return { preambleCount: doc.preambleLines.length, declSpans: [] };
	}

	const needsEnglishOpen = doc.declarations.some(
		(d) => d.headerOrigin === 'english' || d.steps.some((s) => s.origin === 'english')
	);
	const hasDistillEnglishOpen = hasActiveDistillEnglishOpen(doc.preambleLines);
	const hasPlainOpen = doc.preambleLines.some((l) => l.trim() === 'open Distill');
	const hasImport = doc.preambleLines.some((l) => l.trim().startsWith('import '));
	let extraPreamble = 0;
	if (needsEnglishOpen && !hasDistillEnglishOpen && !hasPlainOpen) {
		extraPreamble = hasImport ? 1 : doc.preambleLines.length > 0 || doc.declarations.length > 0 ? 3 : 0;
	}

	let cursor = doc.preambleLines.length + extraPreamble;
	const declSpans = doc.declarations.map((decl) => {
		const headerStart = cursor;
		cursor += decl.rawHeaderLines.length;
		const headerEnd = cursor;
		const stepSpans = decl.steps.map((st) => {
			const start = cursor;
			cursor += st.rawLines.length;
			return { start, end: cursor };
		});
		cursor += decl.trailingLines.length;
		return { headerStart, headerEnd, stepSpans };
	});

	return { preambleCount: doc.preambleLines.length + extraPreamble, declSpans };
}

/** Flatten branch containers (`·`, `case`) into leaf steps while preserving nesting depth. */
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

function sanitizeEnglishText(s: string): string {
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

/** Generate either the Distill ('english') or Lean ('lean') view strictly from `HybridDocument`. */
export function projectView(doc: HybridDocument, view: StepLanguage): ProjectedView {
	const lines: string[] = [];
	const owners: ViewLineOwner[] = [];
	const viewToHybridLine: number[] = [];
	const hybridToViewLines = new Map<number, number[]>();

	const pushLine = (text: string, owner: ViewLineOwner) => {
		const viewLine = lines.length;
		lines.push(text);
		owners.push(owner);
		viewToHybridLine.push(owner.hybridLine);
		const arr = hybridToViewLines.get(owner.hybridLine) ?? [];
		arr.push(viewLine);
		hybridToViewLines.set(owner.hybridLine, arr);
	};

	if (!doc.structuredFromLean || doc.declarations.length === 0) {
		const preLines = view === 'lean' ? wrapProseLinesForLean(doc.preambleLines, true) : unwrapDocCommentLines(doc.preambleLines);
		for (let p = 0; p < preLines.length; p++) {
			pushLine(preLines[p], { kind: 'preamble', hybridLine: p });
		}
		return { view, text: lines.join('\n'), lines, owners, viewToHybridLine, hybridToViewLines };
	}

	const spans = computeHybridLineSpans(doc);

	// Preamble lines
	const preLines = view === 'lean' ? wrapProseLinesForLean(doc.preambleLines, false) : unwrapDocCommentLines(doc.preambleLines);
	for (let p = 0; p < preLines.length; p++) {
		pushLine(preLines[p], { kind: 'preamble', hybridLine: p });
	}

	// Declarations
	for (let di = 0; di < doc.declarations.length; di++) {
		const decl = doc.declarations[di];
		const dSpan = spans.declSpans[di];
		const headerLines =
			decl.headerOrigin === view
				? decl.rawHeaderLines
				: view === 'english'
					? (decl.englishHeaderLines ?? decl.rawHeaderLines)
					: (decl.leanHeaderLines ?? decl.rawHeaderLines);
		for (let hi = 0; hi < headerLines.length; hi++) {
			pushLine(headerLines[hi], { kind: 'header', declIdx: di, hybridLine: dSpan.headerStart });
		}
		// Single-line term proof English body (e.g. `:= rfl`)
		if (
			view === 'english' &&
			decl.steps.length === 0 &&
			decl.inlineTermEnglishLines &&
			decl.inlineTermEnglishLines.length > 0
		) {
			for (const line of decl.inlineTermEnglishLines) {
				pushLine(line, {
					kind: 'step',
					declIdx: di,
					hybridLine: Math.max(dSpan.headerStart, dSpan.headerEnd - 1)
				});
			}
		}
		// Steps
		for (let si = 0; si < decl.steps.length; si++) {
			const st = decl.steps[si];
			const stSpan = dSpan.stepSpans[si];
			let stepLines: string[];
			if (st.origin === view) {
				// ALWAYS verbatim for authored text!
				stepLines = st.rawLines;
			} else if (st.unresolved) {
				const snippet = (st.rawLines[0] ?? '').trim();
				stepLines =
					view === 'lean'
						? st.leanLines && st.leanLines.length > 0
							? st.leanLines
							: [`${st.indent}sorry -- [unresolved] ${snippet}`]
						: [`${st.indent}⋯ [unresolved] ${snippet}`];
			} else if (view === 'english') {
				stepLines =
					st.englishLines && st.englishLines.length > 0
						? st.englishLines
						: [`${st.indent}⋯ ${(st.rawLines[0] ?? '').trim()}`];
			} else {
				// view === 'lean', st.origin === 'english'
				if (st.leanLines !== null) {
					stepLines = st.leanLines; // may be [] for definitional implicit steps
				} else {
					stepLines = [`${st.indent}-- [translating] ${(st.rawLines[0] ?? '').trim()}`];
				}
			}
			for (let li = 0; li < stepLines.length; li++) {
				const hLine = Math.min(stSpan.start + li, Math.max(stSpan.start, stSpan.end - 1));
				const outLine = view === 'english' ? sanitizeEnglishText(stepLines[li]) : stepLines[li];
				pushLine(outLine, {
					kind: 'step',
					declIdx: di,
					stepIdx: si,
					hybridLine: hLine,
					stepId: st.id
				});
			}
			// Expanded detail lines in Distill view (recursive arbitrary depth)
			if (view === 'english' && st.expanded && st.details.length > 0) {
				const emitDetails = (details: HybridDetail[], depth: number) => {
					const detailIndent = `${st.indent}${'  '.repeat(depth)}`;
					for (let deti = 0; deti < details.length; deti++) {
						const det = details[deti];
						const isUnavail = det.kind === 'explanation_unavailable';
						const detailLine = isUnavail
							? `${detailIndent}-- [explanation unavailable] ${det.leanTactic ? `Lean evidence: ${det.leanTactic}` : det.summary}`
							: `${detailIndent}-- [detail] ${det.englishText}`;
						pushLine(detailLine, {
							kind: 'detail',
							declIdx: di,
							stepIdx: si,
							detailIdx: deti,
							detailId: det.id,
							detailDepth: depth,
							hybridLine: stSpan.start,
							stepId: st.id
						});
						if (det.expanded && det.children && det.children.length > 0) {
							emitDetails(det.children, depth + 1);
						}
					}
				};
				emitDetails(st.details, 1);
			}
		}
		// Trailing lines
		const trailStart =
			dSpan.stepSpans.length > 0
				? dSpan.stepSpans[dSpan.stepSpans.length - 1].end
				: dSpan.headerEnd;
		const trailLines = view === 'lean' ? wrapProseLinesForLean(decl.trailingLines, false) : unwrapDocCommentLines(decl.trailingLines);
		for (let ti = 0; ti < trailLines.length; ti++) {
			pushLine(trailLines[ti], {
				kind: 'trailing',
				declIdx: di,
				hybridLine: trailStart + ti
			});
		}
	}

	return {
		view,
		text: lines.join('\n'),
		lines,
		owners,
		viewToHybridLine,
		hybridToViewLines
	};
}

/** Toggle a specific step's expanded detail state in the hybrid document. */
export function toggleStepExpanded(doc: HybridDocument, stepId: string): HybridDocument {
	const next = cloneHybrid(doc);
	for (const decl of next.declarations) {
		for (const st of decl.steps) {
			if (st.id === stepId) {
				st.expanded = !st.expanded;
				return next;
			}
		}
	}
	return next;
}

function updateDetailTree(
	details: HybridDetail[],
	detailId: string,
	fn: (d: HybridDetail) => void
): boolean {
	for (const d of details) {
		if (d.id === detailId) {
			fn(d);
			return true;
		}
		if (d.children && updateDetailTree(d.children, detailId, fn)) return true;
	}
	return false;
}

/** Toggle a nested detail node's expanded state. */
export function toggleDetailExpanded(doc: HybridDocument, stepId: string, detailId: string): HybridDocument {
	const next = cloneHybrid(doc);
	for (const decl of next.declarations) {
		for (const st of decl.steps) {
			if (st.id === stepId) {
				updateDetailTree(st.details, detailId, (d) => {
					d.expanded = !d.expanded;
				});
				return next;
			}
		}
	}
	return next;
}

/** Attach lazily-fetched hierarchical expansion children from `Distill.expandStep`. */
export function setStepExpansionDetails(
	doc: HybridDocument,
	stepId: string,
	children: HybridDetail[],
	detailId?: string
): HybridDocument {
	const next = cloneHybrid(doc);
	for (const decl of next.declarations) {
		for (const st of decl.steps) {
			if (st.id === stepId) {
				if (!detailId) {
					if (children.length > 0) st.details = children;
					st.expanded = true;
				} else {
					updateDetailTree(st.details, detailId, (d) => {
						d.children = children;
						d.expanded = true;
					});
				}
				return next;
			}
		}
	}
	return next;
}

/**
 * Apply a user edit made in `view` ('english' or 'lean') to `doc`, replacing ONLY the
 * affected steps in the hybrid document in `view`'s language.
 */
export function applyViewEdit(
	doc: HybridDocument,
	view: StepLanguage,
	prevProj: ProjectedView,
	nextText: string
): HybridDocument {
	const oldLines = prevProj.lines;
	const newLines = nextText.split('\n');

	// If completely unchanged, return as-is
	if (oldLines.length === newLines.length && oldLines.every((l, idx) => l === newLines[idx])) {
		return doc;
	}

	// If user cleared the entire editor (e.g. Ctrl+A + Backspace), reset cleanly
	if (nextText.trim().length === 0) {
		return {
			preambleLines: [''],
			declarations: [],
			structuredFromLean: false
		};
	}

	// If the document has not been structured by Lean yet (e.g. blank doc or initial load),
	// pass the raw lines straight through and let Lean's next `Distill.inspect` structure them.
	if (!doc.structuredFromLean || doc.declarations.length === 0) {
		return {
			preambleLines: newLines,
			declarations: [],
			structuredFromLean: false
		};
	}

	// Compute minimal changed line window [prefix, oldEnd) -> [prefix, newEnd)
	let prefix = 0;
	const minLen = Math.min(oldLines.length, newLines.length);
	while (prefix < minLen && oldLines[prefix] === newLines[prefix]) {
		prefix++;
	}
	let suffix = 0;
	while (
		suffix < oldLines.length - prefix &&
		suffix < newLines.length - prefix &&
		oldLines[oldLines.length - 1 - suffix] === newLines[newLines.length - 1 - suffix]
	) {
		suffix++;
	}
	const oldEnd = oldLines.length - suffix;
	const newEnd = newLines.length - suffix;

	const next = cloneHybrid(doc);
	if (prefix >= oldLines.length && next.declarations.length > 0) {
		next.declarations[next.declarations.length - 1].trailingLines.push(...newLines.slice(oldLines.length));
		return next;
	}
	const touchedOwners =
		oldEnd > prefix
			? prevProj.owners.slice(prefix, oldEnd)
			: prefix < prevProj.owners.length
				? [prevProj.owners[prefix]]
				: prefix > 0
					? [prevProj.owners[prefix - 1]]
					: [];

	if (touchedOwners.length === 0) {
		return {
			preambleLines: newLines,
			declarations: [],
			structuredFromLean: false
		};
	}

	// Case 1: User edited expanded detail line(s) of a single parent step -> promote expanded details to English steps!
	const detailOwner = touchedOwners.find((o) => o.kind === 'detail');
	const allSameDetail =
		detailOwner !== undefined &&
		touchedOwners.every(
			(o) =>
				o.kind === 'detail' &&
				o.declIdx === detailOwner.declIdx &&
				o.stepIdx === detailOwner.stepIdx
		);
	if (allSameDetail && detailOwner.declIdx !== undefined && detailOwner.stepIdx !== undefined) {
		const decl = next.declarations[detailOwner.declIdx];
		const parentStep = decl?.steps[detailOwner.stepIdx];
		if (decl && parentStep && parentStep.details.length > 0) {
			const firstDetLine = prevProj.owners.findIndex(
				(o) =>
					o.kind === 'detail' &&
					o.declIdx === detailOwner.declIdx &&
					o.stepIdx === detailOwner.stepIdx
			);
			if (firstDetLine >= 0) {
				let lastDetLine = firstDetLine;
				while (
					lastDetLine + 1 < prevProj.owners.length &&
					prevProj.owners[lastDetLine + 1].kind === 'detail' &&
					prevProj.owners[lastDetLine + 1].declIdx === detailOwner.declIdx &&
					prevProj.owners[lastDetLine + 1].stepIdx === detailOwner.stepIdx
				) {
					lastDetLine++;
				}
				const deltaLines = newLines.length - oldLines.length;
				const sliceEnd = Math.min(
					newLines.length,
					Math.max(firstDetLine, lastDetLine + 1 + deltaLines)
				);
				const editedBlock = newLines.slice(firstDetLine, sliceEnd);
				const replacementSteps: HybridStep[] = editedBlock
					.map((l) => l.replace(/^\s*--\s*\[detail\]\s*/i, '').trim())
					.filter((l) => l.length > 0)
					.map((lineText) => ({
						id: makeStepId('exp'),
						origin: 'english',
						rawLines: [`${parentStep.indent}${lineText}`],
						indent: parentStep.indent,
						nestingDepth: parentStep.nestingDepth,
						englishLines: null,
						leanLines: null,
						unresolved: false,
						details: [],
						expanded: false
					}));
				if (replacementSteps.length === 0) {
					parentStep.expanded = false;
				} else {
					decl.steps.splice(detailOwner.stepIdx, 1, ...replacementSteps);
				}
				return next;
			}
		}
	}

	// Case 2: All touched lines belong to proof steps inside a single declaration
	const declIndices = new Set(
		touchedOwners.map((o) => o.declIdx).filter((idx): idx is number => idx !== undefined)
	);
	const DECL_START_RE = /^(?:@\[[^\]]+\]\s*)?(?:distill\s+)?(?:theorem|lemma|example|def|inductive|structure|class|instance)\b/;
	const editedSliceHasNewDecl = newLines
		.slice(prefix, newEnd)
		.some((l) => l.length > 0 && leadingWhitespace(l).length === 0 && DECL_START_RE.test(l.trim()));
	const allStepsOrInsertion =
		!editedSliceHasNewDecl && touchedOwners.every((o) => o.kind === 'step' || o.kind === 'trailing');

	if (declIndices.size === 1 && allStepsOrInsertion) {
		const declIdx = [...declIndices][0];
		const decl = next.declarations[declIdx];
		// Pure insertion (oldEnd === prefix)
		if (oldEnd === prefix) {
			const insertedLines = newLines.slice(prefix, newEnd);
			let insertAt = decl.steps.length;
			if (prefix < prevProj.owners.length) {
				const atOwner = prevProj.owners[prefix];
				if (atOwner.declIdx === declIdx && atOwner.stepIdx !== undefined) {
					insertAt = atOwner.stepIdx;
				}
			} else if (prefix > 0) {
				const prevOwner = prevProj.owners[prefix - 1];
				if (prevOwner.declIdx === declIdx && prevOwner.stepIdx !== undefined) {
					insertAt = prevOwner.stepIdx + 1;
				}
			}
			if (insertAt === decl.steps.length && insertedLines.every((l) => l.trim().length === 0)) {
				decl.trailingLines.push(...insertedLines);
				return next;
			}
			const newSteps: HybridStep[] = insertedLines
				.filter((l) => l.trim().length > 0)
				.map((l) => {
					const ind = leadingWhitespace(l) || '  ';
					return {
						id: makeStepId('ins'),
						origin: view,
						rawLines: [l.startsWith(' ') || l.startsWith('\t') ? l : `  ${l}`],
						indent: ind,
						nestingDepth: 0,
						englishLines: null,
						leanLines: null,
						unresolved: false,
						details: [],
						expanded: false
					};
				});
			decl.steps.splice(insertAt, 0, ...newSteps);
			return next;
		}
		// Replacement or deletion overlapping step(s)
		const stepOwners = touchedOwners.filter(
			(o) => o.kind === 'step' && o.stepIdx !== undefined
		);
		if (stepOwners.length > 0) {
			const minStepIdx = Math.min(...stepOwners.map((o) => o.stepIdx!));
			const maxStepIdx = Math.max(...stepOwners.map((o) => o.stepIdx!));
			let fullOldStart = prefix;
			while (
				fullOldStart > 0 &&
				prevProj.owners[fullOldStart - 1].kind === 'step' &&
				prevProj.owners[fullOldStart - 1].declIdx === declIdx &&
				prevProj.owners[fullOldStart - 1].stepIdx! >= minStepIdx
			) {
				fullOldStart--;
			}
			let fullOldEnd = oldEnd;
			while (
				fullOldEnd < prevProj.owners.length &&
				prevProj.owners[fullOldEnd].kind === 'step' &&
				prevProj.owners[fullOldEnd].declIdx === declIdx &&
				prevProj.owners[fullOldEnd].stepIdx! <= maxStepIdx
			) {
				fullOldEnd++;
			}
			const deltaLines = newLines.length - oldLines.length;
			const fullNewStart = fullOldStart;
			const fullNewEnd = Math.min(
				newLines.length,
				Math.max(fullNewStart, fullOldEnd + deltaLines)
			);
			const replacementRawLines = newLines
				.slice(fullNewStart, fullNewEnd)
				.filter((l) => l.trim().length > 0);
			const replacementSteps: HybridStep[] = replacementRawLines.map((l) => {
				const ind = leadingWhitespace(l) || '  ';
				return {
					id: makeStepId('ed'),
					origin: view,
					rawLines: [l.startsWith(' ') || l.startsWith('\t') ? l : `  ${l}`],
					indent: ind,
					nestingDepth: 0,
					englishLines: null,
					leanLines: null,
					unresolved: false,
					details: [],
					expanded: false
				};
			});
			// Preserve leading/trailing zero-line hidden steps outside the edited visible steps,
			// without hoisting interior hidden steps out of order.
			const isHiddenInLean = (st: HybridStep) =>
				view === 'lean' && st.origin === 'english' && st.leanLines !== null && st.leanLines.length === 0;
			const sliceSteps = decl.steps.slice(minStepIdx, maxStepIdx + 1);
			let leadCount = 0;
			while (leadCount < sliceSteps.length && isHiddenInLean(sliceSteps[leadCount])) leadCount++;
			let trailCount = 0;
			while (
				trailCount < sliceSteps.length - leadCount &&
				isHiddenInLean(sliceSteps[sliceSteps.length - 1 - trailCount])
			) {
				trailCount++;
			}
			const leadingHidden = sliceSteps.slice(0, leadCount);
			const trailingHidden = trailCount > 0 ? sliceSteps.slice(sliceSteps.length - trailCount) : [];
			decl.steps.splice(
				minStepIdx,
				maxStepIdx - minStepIdx + 1,
				...leadingHidden,
				...replacementSteps,
				...trailingHidden
			);
			return next;
		}
	}

	// Case 3: Edit touched preamble
	if (touchedOwners.every((o) => o.kind === 'preamble')) {
		const deltaLines = newLines.length - oldLines.length;
		const newPreambleLen = Math.min(newLines.length, Math.max(0, doc.preambleLines.length + deltaLines));
		next.preambleLines = newLines.slice(0, newPreambleLen);
		return next;
	}

	// Case 4: Edit touched a single declaration's header
	if (declIndices.size === 1 && touchedOwners.every((o) => o.kind === 'header')) {
		const declIdx = [...declIndices][0];
		const decl = next.declarations[declIdx];
		let hStart = prefix;
		while (
			hStart > 0 &&
			prevProj.owners[hStart - 1].kind === 'header' &&
			prevProj.owners[hStart - 1].declIdx === declIdx
		) {
			hStart--;
		}
		let hEnd = oldEnd;
		while (
			hEnd < prevProj.owners.length &&
			prevProj.owners[hEnd].kind === 'header' &&
			prevProj.owners[hEnd].declIdx === declIdx
		) {
			hEnd++;
		}
		const deltaLines = newLines.length - oldLines.length;
		decl.headerOrigin = view;
		decl.rawHeaderLines = newLines.slice(
			hStart,
			Math.min(newLines.length, Math.max(hStart, hEnd + deltaLines))
		);
		decl.englishHeaderLines = null;
		decl.leanHeaderLines = null;
		return next;
	}

		// Case 5: Edit inside a single declaration's trailing lines -> keep all declarations intact!
	if (declIndices.size === 1 && touchedOwners.every((o) => o.kind === 'trailing')) {
		const declIdx = [...declIndices][0];
		const decl = next.declarations[declIdx];
		let tStart = prefix;
		while (tStart > 0 && prevProj.owners[tStart - 1].kind === 'trailing' && prevProj.owners[tStart - 1].declIdx === declIdx) tStart--;
		let tEnd = oldEnd;
		while (tEnd < prevProj.owners.length && prevProj.owners[tEnd].kind === 'trailing' && prevProj.owners[tEnd].declIdx === declIdx) tEnd++;
		const deltaLines = newLines.length - oldLines.length;
		decl.trailingLines = newLines.slice(tStart, Math.min(newLines.length, Math.max(tStart, tEnd + deltaLines)));
		return next;
	}

	// Fallback: multi-declaration or structural edit -> send raw edited text to Lean so its next
	// `Distill.inspect` RPC re-derives the exact declaration & step structure from the syntax tree.
	return {
		preambleLines: newLines,
		declarations: [],
		structuredFromLean: false
	};
}

// --- Anchor-Preserving LCS Step Reconciliation (merged from reconcile.ts) ---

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
