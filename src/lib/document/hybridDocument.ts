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
}

export interface HybridStep {
	id: string;
	/** The language this step was last authored in. Never overwritten by regeneration. */
	origin: StepLanguage;
	/** Exact authored lines stored in the hybrid .lean source. */
	rawLines: string[];
	/** Indentation prefix in the hybrid source (default "  "). */
	indent: string;
	/** Generated English lines (populated from Lean inspect when origin === 'lean'). */
	englishLines: string[] | null;
	/** Generated Lean lines (populated from Lean inspect when origin === 'english').
	 *  An empty array `[]` means the step is definitionally implicit in Lean (no tactic needed). */
	leanLines: string[] | null;
	/** True when the authored text failed to parse or elaborate cleanly. */
	unresolved: boolean;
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
}

export interface HybridDecl {
	id: string;
	declName: string;
	title?: string;
	headerOrigin: StepLanguage;
	/** Exact authored header lines in the hybrid .lean source (up to and including `proof` or `:= by`). */
	rawHeaderLines: string[];
	/** Generated English header lines (when headerOrigin === 'lean'). */
	englishHeaderLines: string[] | null;
	/** Generated Lean header lines (when headerOrigin === 'english'). */
	leanHeaderLines: string[] | null;
	/** Whether this declaration is a term-mode proof (no `by` / `proof` block). */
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
}

export interface ViewLineOwner {
	kind: 'preamble' | 'header' | 'step' | 'detail' | 'trailing';
	declIdx?: number;
	stepIdx?: number;
	detailIdx?: number;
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

/** Deep-clone a HybridDocument so undo snapshots are completely immutable. */
export function cloneHybrid(doc: HybridDocument): HybridDocument {
	return {
		preambleLines: [...doc.preambleLines],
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

const ENGLISH_SENTENCE_RE =
	/^\s*(By\b|Let\b|Suppose\b|Assume\b|Fix\b|Take\b|Choose\b|Because\b|Since\b|Similarly\b|Therefore\b|Thus\b|Hence\b|So\b|Then\b|We\b|Note\b|Notice\b|Observe\b|Recall\b|Clearly\b|It\s+suffices\b|To\s+show\b|Indeed\b|In\s+particular\b|First\b|Next\b|Case\b|For\s+the\b|Combining\b|Applying\b|Unfolding\b|This\s+holds\b|Which\b)/;

/** Heuristic to classify a proof line when parsing an existing hybrid .lean file. */
export function detectStepLanguage(line: string): StepLanguage {
	const t = line.trim();
	if (!t) return 'lean';
	if (ENGLISH_SENTENCE_RE.test(t) && t.endsWith('.')) return 'english';
	return 'lean';
}

const DECL_START_RE =
	/^\s*(?:@\[[^\]]+\]\s*)*(?:private\s+|protected\s+)?(distill\s+theorem|theorem|lemma|example)\b/;

/** Parse a raw `.lean` (or hybrid) source string into a structured `HybridDocument`. */
export function parseHybridDocument(source: string): HybridDocument {
	const lines = source.split('\n');
	const preambleLines: string[] = [];
	const declarations: HybridDecl[] = [];

	let i = 0;
	while (i < lines.length) {
		const trimmed = lines[i].trim();
		// Check if an attribute line precedes a declaration
		const isAttrBeforeDecl =
			trimmed.startsWith('@[') &&
			i + 1 < lines.length &&
			DECL_START_RE.test(lines[i + 1]);

		if (!isAttrBeforeDecl && !DECL_START_RE.test(lines[i])) {
			if (declarations.length === 0) {
				preambleLines.push(lines[i]);
			} else {
				declarations[declarations.length - 1].trailingLines.push(lines[i]);
			}
			i++;
			continue;
		}

		// Collect header lines
		const headerLines: string[] = [];
		let headerOrigin: StepLanguage = 'lean';
		let isTermProof = false;
		let declName = `decl_${declarations.length}`;
		let title: string | undefined;

		while (i < lines.length && lines[i].trim().startsWith('@[')) {
			const m = lines[i].match(/@\[distill_name\s+([^\]]+)\]/);
			if (m) title = m[1].trim();
			headerLines.push(lines[i]);
			i++;
		}

		if (i < lines.length && /^\s*distill\s+theorem\b/.test(lines[i])) {
			headerOrigin = 'english';
			title = lines[i].replace(/^\s*distill\s+theorem\s+/, '').trim();
			declName = title.toLowerCase().replace(/[^a-z0-9]+/g, '_').replace(/^_|_$/g, '') || declName;
			headerLines.push(lines[i]);
			i++;
			while (i < lines.length) {
				headerLines.push(lines[i]);
				const t = lines[i].trim();
				i++;
				if (t === 'proof') break;
			}
		} else if (i < lines.length) {
			headerOrigin = 'lean';
			const m = lines[i].match(/\b(?:theorem|lemma|example)\s+([A-Za-z0-9_'.]+)/);
			if (m) declName = m[1];
			// Accumulate header until `:= by` or `:=`
			while (i < lines.length) {
				headerLines.push(lines[i]);
				const lineText = lines[i];
				i++;
				if (/:=\s*by\s*$/.test(lineText)) {
					isTermProof = false;
					break;
				}
				if (/:=/.test(lineText)) {
					isTermProof = true;
					break;
				}
			}
		}

		// Collect proof body steps until next top-level declaration or EOF
		const steps: HybridStep[] = [];
		const trailingLines: string[] = [];
		while (i < lines.length) {
			const line = lines[i];
			const t = line.trim();
			const nextIsAttrDecl =
				t.startsWith('@[') && i + 1 < lines.length && DECL_START_RE.test(lines[i + 1]);
			if (nextIsAttrDecl || DECL_START_RE.test(line)) {
				break;
			}
			// Top-level non-indented non-empty line (e.g. `end`, `#check`, `open`) ends proof
			if (t.length > 0 && !/^\s/.test(line) && !t.startsWith('--')) {
				trailingLines.push(line);
				i++;
				continue;
			}
			if (t === '') {
				// Keep trailing blank lines outside steps
				trailingLines.push(line);
				i++;
				continue;
			}
			// If we had accumulated blank lines before another indented step, flush them as blank separator
			if (trailingLines.length > 0 && trailingLines.every((l) => l.trim() === '')) {
				trailingLines.length = 0;
			}
			const indentMatch = line.match(/^(\s*)/);
			const indent = indentMatch ? indentMatch[1] : '  ';
			if (isTermProof) {
				// Term proof body is a single Lean step
				const termLines = [line];
				i++;
				while (i < lines.length) {
					const nl = lines[i];
					const nt = nl.trim();
					if (nt === '' || (!/^\s/.test(nl) && !nt.startsWith('--'))) break;
					termLines.push(nl);
					i++;
				}
				steps.push({
					id: makeStepId('term'),
					origin: 'lean',
					rawLines: termLines,
					indent,
					englishLines: null,
					leanLines: null,
					unresolved: false,
					details: [],
					expanded: false
				});
			} else {
				const origin = detectStepLanguage(line);
				steps.push({
					id: makeStepId('step'),
					origin,
					rawLines: [line],
					indent,
					englishLines: null,
					leanLines: null,
					unresolved: false,
					details: [],
					expanded: false
				});
				i++;
			}
		}

		declarations.push({
			id: `decl_${declarations.length}_${declName}`,
			declName,
			title,
			headerOrigin,
			rawHeaderLines: headerLines,
			englishHeaderLines: null,
			leanHeaderLines: null,
			isTermProof,
			steps,
			trailingLines
		});
	}

	return { preambleLines, declarations };
}

/** Serialize the hybrid document into the single authoritative `.lean` file sent to Lean 4. */
export function serializeHybrid(doc: HybridDocument): string {
	const out: string[] = [];
	const needsEnglishOpen = doc.declarations.some(
		(d) => d.headerOrigin === 'english' || d.steps.some((s) => s.origin === 'english')
	);

	let hasDistillEnglishOpen = false;
	for (const line of doc.preambleLines) {
		if (/open\s+.*Distill\.English/.test(line)) hasDistillEnglishOpen = true;
		out.push(line);
	}

	// Ensure `open Distill.English` is active when hybrid contains English steps/headers
	if (needsEnglishOpen && !hasDistillEnglishOpen) {
		let injected = false;
		for (let idx = 0; idx < out.length; idx++) {
			if (/^\s*open\s+Distill\s*$/.test(out[idx])) {
				out[idx] = out[idx].replace(/open\s+Distill\s*$/, 'open Distill Distill.English');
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
		for (const l of decl.trailingLines) out.push(l);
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
	const serialized = serializeHybrid(doc);
	const totalLines = serialized.split('\n');
	// Recompute exact line offsets matching serializeHybrid
	const needsEnglishOpen = doc.declarations.some(
		(d) => d.headerOrigin === 'english' || d.steps.some((s) => s.origin === 'english')
	);
	const hasDistillEnglishOpen = doc.preambleLines.some((l) => /open\s+.*Distill\.English/.test(l));
	const hasPlainOpen = doc.preambleLines.some((l) => /^\s*open\s+Distill\s*$/.test(l));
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

	void totalLines;
	return { preambleCount: doc.preambleLines.length + extraPreamble, declSpans };
}

/** Reconcile Lean `Distill.inspect` + `diagnostics` into `HybridDocument` WITHOUT touching authored text. */
export function reconcileInspection(
	doc: HybridDocument,
	inspection: DocumentInspection | null,
	diagnostics: Diagnostic[]
): HybridDocument {
	const next = cloneHybrid(doc);
	const spans = computeHybridLineSpans(next);
	const errorDiags = diagnostics.filter((d) => d.severity === 1);

	const findErrorForRange = (startLine: number, endLine: number): string | undefined => {
		for (const d of errorDiags) {
			const l = d.range.start.line;
			if (l >= startLine && l < Math.max(startLine + 1, endLine)) {
				return d.message;
			}
		}
		return undefined;
	};

	const declsFromInspect = inspection?.declarations ?? [];

	for (let di = 0; di < next.declarations.length; di++) {
		const hDecl = next.declarations[di];
		const dSpan = spans.declSpans[di];
		const iDecl: InteractiveDecl | undefined =
			declsFromInspect.find((id) => id.declName === hDecl.declName) ??
			declsFromInspect.find((id) => id.declName.endsWith(`.${hDecl.declName}`)) ??
			declsFromInspect.find((id) =>
				id.steps.some((st) => st.leanSpans.some((sp) => sp.startLine >= dSpan.headerStart && sp.startLine < (dSpan.stepSpans[dSpan.stepSpans.length - 1]?.end ?? dSpan.headerEnd)))
			) ??
			declsFromInspect[di];

		if (iDecl) {
			hDecl.declName = iDecl.declName || hDecl.declName;
			hDecl.title = iDecl.title ?? hDecl.title;
			hDecl.statementRichText = iDecl.statement ?? undefined;
			if (hDecl.headerOrigin === 'lean' && iDecl.englishHeader) {
				hDecl.englishHeaderLines = [...iDecl.englishHeader.split('\n'), 'proof'];
			}
			if (hDecl.headerOrigin === 'english' && iDecl.leanHeader) {
				hDecl.leanHeaderLines = iDecl.leanHeader.split('\n');
			}
		}

		// Flatten branch containers (`·`, `case`) into their leaf English steps so bulleted Lean proofs
		// render each tactic step in English at top level instead of hiding them inside collapsed detail drawers.
		const flattenBranchSteps = (arr: InteractiveStep[]): InteractiveStep[] => {
			const flat: InteractiveStep[] = [];
			for (const s of arr) {
				if (s.kind === 'branch' && s.children && s.children.length > 0) {
					flat.push(...flattenBranchSteps(s.children));
				} else {
					flat.push(s);
					if (s.children && s.children.length > 0) {
						const sLine = s.leanSpans[0]?.startLine;
						const distinctChildren = s.children.filter(
							(c) => c.leanSpans.length > 0 && c.leanSpans[0].startLine !== sLine
						);
						if (distinctChildren.length > 0) {
							flat.push(...flattenBranchSteps(distinctChildren));
						}
					}
				}
			}
			return flat;
		};
		const inspectedSteps: InteractiveStep[] = flattenBranchSteps(iDecl?.steps ?? []);

		// Handle single-line term proofs (e.g. `theorem add_zero_eq (n : Nat) : n + 0 = n := rfl`)
		if (hDecl.isTermProof && hDecl.steps.length === 0 && inspectedSteps.length > 0) {
			hDecl.inlineTermEnglishLines = inspectedSteps.flatMap((is) =>
				(is.englishSource ?? '')
					.split('\n')
					.filter((l) => l.trim().length > 0)
					.map((l) => `  ${l.trim()}`)
			);
			hDecl.inlineTermRichText = inspectedSteps[0]?.text;
		}

		for (let si = 0; si < hDecl.steps.length; si++) {
			const st = hDecl.steps[si];
			const stSpan = dSpan.stepSpans[si];
			st.hybridSpan = {
				startLine: stSpan.start,
				startChar: 0,
				endLine: Math.max(stSpan.start, stSpan.end - 1),
				endChar: (st.rawLines[st.rawLines.length - 1] ?? '').length
			};

			const errMsg = findErrorForRange(stSpan.start, stSpan.end);
			if (errMsg) {
				st.unresolved = true;
				st.errorMessage = errMsg;
				continue;
			}

			// Find matching InteractiveStep(s) overlapping [stSpan.start, stSpan.end)
			const matching = inspectedSteps.filter((is) =>
				is.leanSpans.some((sp) => sp.startLine >= stSpan.start && sp.startLine < stSpan.end)
			);

			if (matching.length === 0) {
				// Term-mode proofs may map all steps to the single term step
				if (hDecl.isTermProof && inspectedSteps.length > 0 && hDecl.steps.length === 1) {
					st.unresolved = false;
					st.errorMessage = undefined;
					st.englishLines = inspectedSteps.flatMap((is) =>
						(is.englishSource ?? '').split('\n').filter((l) => l.trim().length > 0).map((l) => `${st.indent}${l.trim()}`)
					);
					st.details = buildDetailsFromSteps(inspectedSteps, st.id);
				}
				continue;
			}

			st.unresolved = false;
			st.errorMessage = undefined;
			st.kind = matching[0].kind;
			st.richText = matching[0].text;
			st.details = buildDetailsFromSteps(matching, st.id);

			if (st.origin === 'english') {
				const leanSources = matching
					.map((m) => m.leanSource)
					.filter((ls): ls is string => typeof ls === 'string' && ls.trim().length > 0);
				if (leanSources.length > 0) {
					st.leanLines = leanSources.flatMap((ls) =>
						ls.split('\n').map((l) => `${st.indent}${l.trim()}`)
					);
				} else if (matching.every((m) => m.kind === 'step' && (m.implicitDetails?.length ?? 0) > 0 && m.implicitDetails!.every((d) => d.kind === 'unfold'))) {
					// Definitional step with no Lean tactic needed (e.g. "By the definition of subset, it suffices...")
					st.leanLines = [];
				} else {
					const rawLine = (st.rawLines[0] ?? '').trim();
					st.leanLines = rawLine ? [`${st.indent}-- ${rawLine}`] : [];
				}
			} else {
				const engSources = matching
					.map((m) => m.englishSource)
					.filter((es): es is string => typeof es === 'string' && es.trim().length > 0);
				if (engSources.length > 0) {
					st.englishLines = engSources.flatMap((es) =>
						es.split('\n').map((l) => `${st.indent}${l.trim()}`)
					);
				}
			}
		}
	}

	return next;
}

function buildDetailsFromSteps(steps: InteractiveStep[], parentId: string): HybridDetail[] {
	const out: HybridDetail[] = [];
	for (const st of steps) {
		if (st.implicitDetails && st.implicitDetails.length > 0) {
			st.implicitDetails.forEach((d: ImplicitDetail, idx: number) => {
				out.push({
					id: `${parentId}:imp:${idx}`,
					kind: d.kind,
					summary: d.summary,
					englishText: d.summary,
					leanTactic: d.leanTactic
				});
			});
		}
		if (st.children && st.children.length > 0) {
			st.children.forEach((child, idx) => {
				const eng =
					child.englishSource ??
					(function flatten(parts: TextPart[]): string {
						return parts.map((p) => (p.kind === 'atom' ? flatten(p.children) : p.text)).join('');
					})(child.text);
				if (eng.trim()) {
					out.push({
						id: `${parentId}:child:${idx}`,
						kind: child.kind,
						summary: eng.trim(),
						englishText: eng.trim(),
						leanTactic: child.leanSource ?? child.tactic ?? ''
					});
				}
			});
		}
	}
	return out;
}

/** Generate either the Distill ('english') or Lean ('lean') view strictly from `HybridDocument`. */
export function projectView(doc: HybridDocument, view: StepLanguage): ProjectedView {
	const spans = computeHybridLineSpans(doc);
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

	// Preamble lines
	for (let p = 0; p < doc.preambleLines.length; p++) {
		pushLine(doc.preambleLines[p], { kind: 'preamble', hybridLine: p });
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
			const hLine = Math.min(dSpan.headerStart + hi, Math.max(dSpan.headerStart, dSpan.headerEnd - 1));
			pushLine(headerLines[hi], { kind: 'header', declIdx: di, hybridLine: hLine });
		}

		// Single-line term proof English body (e.g. `:= rfl`)
		if (view === 'english' && decl.steps.length === 0 && decl.inlineTermEnglishLines && decl.inlineTermEnglishLines.length > 0) {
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
						? [`${st.indent}-- [unresolved] ${snippet}`]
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
				pushLine(stepLines[li], {
					kind: 'step',
					declIdx: di,
					stepIdx: si,
					hybridLine: hLine,
					stepId: st.id
				});
			}

			// Expanded detail lines in Distill view (indented 2 extra spaces under parent step)
			if (view === 'english' && st.expanded && st.details.length > 0) {
				const detailIndent = `${st.indent}  `;
				for (let deti = 0; deti < st.details.length; deti++) {
					const det = st.details[deti];
					pushLine(`${detailIndent}-- [detail] ${det.englishText}`, {
						kind: 'detail',
						declIdx: di,
						stepIdx: si,
						detailIdx: deti,
						hybridLine: stSpan.start,
						stepId: st.id
					});
				}
			}
		}

		// Trailing lines
		const trailStart =
			dSpan.stepSpans.length > 0
				? dSpan.stepSpans[dSpan.stepSpans.length - 1].end
				: dSpan.headerEnd;
		for (let ti = 0; ti < decl.trailingLines.length; ti++) {
			pushLine(decl.trailingLines[ti], {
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

/**
 * Apply a user edit made in `view` ('english' or 'lean') to `doc`, replacing ONLY the
 * affected steps in the hybrid document in `view`'s language.
 *
 * Guarantees:
 * - Unaffected steps keep their exact `origin` and `rawLines` byte-for-byte.
 * - Inserted lines become new steps with `origin: view`.
 * - Deleted lines remove the steps they covered.
 * - Partial overlap with a multi-line step replaces the whole step.
 * - Editing a detail line in Distill view replaces the parent step in the hybrid with its
 *   expanded detail steps written as English.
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

	// If the document has no declarations yet (e.g. blank document), parse directly
	if (doc.declarations.length === 0) {
		const parsed = parseHybridDocument(nextText);
		for (const d of parsed.declarations) {
			d.headerOrigin = view;
			for (const st of d.steps) st.origin = view;
		}
		return parsed;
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
	const touchedOwners =
		oldEnd > prefix
			? prevProj.owners.slice(prefix, oldEnd)
			: prefix < prevProj.owners.length
				? [prevProj.owners[prefix]]
				: prefix > 0
					? [prevProj.owners[prefix - 1]]
					: [];

	if (touchedOwners.length === 0) {
		return parseHybridDocument(nextText);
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
		const parentStep = decl.steps[detailOwner.stepIdx];
		if (parentStep && parentStep.details.length > 0) {
			// Build replacement English steps from all detail lines of this parent, preserving multi-line inserts
			const firstDetLine = prevProj.owners.findIndex(
				(o) =>
					o.kind === 'detail' &&
					o.declIdx === detailOwner.declIdx &&
					o.stepIdx === detailOwner.stepIdx
			);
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
			const editedBlock =
				firstDetLine >= 0
					? newLines.slice(firstDetLine, Math.max(firstDetLine, lastDetLine + 1 + deltaLines))
					: parentStep.details.map((d) => d.englishText);
			const replacementSteps: HybridStep[] = editedBlock
				.map((l) => l.replace(/^\s*--\s*\[detail\]\s*/i, '').trim())
				.filter((l) => l.length > 0)
				.map((lineText) => ({
					id: makeStepId('exp'),
					origin: 'english',
					rawLines: [`${parentStep.indent}${lineText}`],
					indent: parentStep.indent,
					englishLines: null,
					leanLines: null,
					unresolved: false,
					details: [],
					expanded: false
				}));
			if (replacementSteps.length === 0) {
				// Deleting all detail lines collapses the drawer instead of deleting the parent step
				parentStep.expanded = false;
			} else {
				decl.steps.splice(detailOwner.stepIdx, 1, ...replacementSteps);
			}
			return next;
		}
	}

	// Case 2: All touched lines belong to proof steps inside a single declaration (the common editing path!)
	const declIndices = new Set(
		touchedOwners.map((o) => o.declIdx).filter((idx): idx is number => idx !== undefined)
	);
	const allStepsOrInsertion = touchedOwners.every((o) => o.kind === 'step' || o.kind === 'trailing');

	if (declIndices.size === 1 && allStepsOrInsertion) {
		const declIdx = [...declIndices][0];
		const decl = next.declarations[declIdx];

		// Pure insertion (oldEnd === prefix)
		if (oldEnd === prefix) {
			const insertedLines = newLines.slice(prefix, newEnd);
			// Find insertion index in decl.steps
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
			const newSteps: HybridStep[] = insertedLines
				.filter((l) => l.trim().length > 0)
				.map((l) => {
					const ind = l.match(/^(\s*)/)?.[1] || '  ';
					return {
						id: makeStepId('ins'),
						origin: view,
						rawLines: [l.startsWith(' ') || l.startsWith('\t') ? l : `  ${l}`],
						indent: ind.length > 0 ? ind : '  ',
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

			// Expand [prefix, oldEnd) to cover whole steps if partially overlapped!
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
			const fullNewEnd = Math.max(fullNewStart, fullOldEnd + deltaLines);
			const replacementRawLines = newLines
				.slice(fullNewStart, fullNewEnd)
				.filter((l) => l.trim().length > 0);

			const replacementSteps: HybridStep[] = replacementRawLines.map((l) => {
				const ind = l.match(/^(\s*)/)?.[1] || '  ';
				return {
					id: makeStepId('ed'),
					origin: view,
					rawLines: [l.startsWith(' ') || l.startsWith('\t') ? l : `  ${l}`],
					indent: ind.length > 0 ? ind : '  ',
					englishLines: null,
					leanLines: null,
					unresolved: false,
					details: [],
					expanded: false
				};
			});

			const isHiddenInLean = (st: HybridStep) =>
				view === 'lean' && st.origin === 'english' && st.leanLines !== null && st.leanLines.length === 0;
			const sliceSteps = decl.steps.slice(minStepIdx, maxStepIdx + 1);
			let leadCount = 0;
			while (leadCount < sliceSteps.length && isHiddenInLean(sliceSteps[leadCount])) leadCount++;
			let trailCount = 0;
			while (trailCount < sliceSteps.length - leadCount && isHiddenInLean(sliceSteps[sliceSteps.length - 1 - trailCount])) trailCount++;
			const leadingHidden = sliceSteps.slice(0, leadCount);
			const midHidden = sliceSteps.slice(leadCount, sliceSteps.length - trailCount).filter(isHiddenInLean);
			const trailingHidden = trailCount > 0 ? sliceSteps.slice(sliceSteps.length - trailCount) : [];
			decl.steps.splice(
				minStepIdx,
				maxStepIdx - minStepIdx + 1,
				...leadingHidden,
				...midHidden,
				...replacementSteps,
				...trailingHidden
			);
			return next;
		}
	}

	// Case 3: Edit touched preamble
	if (touchedOwners.every((o) => o.kind === 'preamble')) {
		const deltaLines = newLines.length - oldLines.length;
		const newPreambleLen = Math.max(0, doc.preambleLines.length + deltaLines);
		next.preambleLines = newLines.slice(0, newPreambleLen);
		return next;
	}

	// Case 4: Edit touched a single declaration's header
	if (declIndices.size === 1 && touchedOwners.every((o) => o.kind === 'header')) {
		const declIdx = [...declIndices][0];
		const decl = next.declarations[declIdx];
		let hStart = prefix;
		while (hStart > 0 && prevProj.owners[hStart - 1].kind === 'header' && prevProj.owners[hStart - 1].declIdx === declIdx) {
			hStart--;
		}
		let hEnd = oldEnd;
		while (hEnd < prevProj.owners.length && prevProj.owners[hEnd].kind === 'header' && prevProj.owners[hEnd].declIdx === declIdx) {
			hEnd++;
		}
		const deltaLines = newLines.length - oldLines.length;
		decl.headerOrigin = view;
		decl.rawHeaderLines = newLines.slice(hStart, Math.max(hStart, hEnd + deltaLines));
		decl.englishHeaderLines = null;
		decl.leanHeaderLines = null;
		return next;
	}

	// Fallback: multi-declaration or structural edit -> re-parse, preserving unaffected authored declarations/steps
	const reparsed = parseHybridDocument(nextText);
	const oldByName = new Map(doc.declarations.map((d) => [d.declName, d]));
	for (const nd of reparsed.declarations) {
		const prevD = oldByName.get(nd.declName);
		if (!prevD) {
			nd.headerOrigin = view;
			for (const st of nd.steps) st.origin = view;
			continue;
		}
		const prevStepByText = new Map<string, HybridStep[]>();
		for (const ps of prevD.steps) {
			const projLines =
				ps.origin === view
					? ps.rawLines
					: view === 'english'
						? (ps.englishLines ?? ps.rawLines)
						: (ps.leanLines ?? ps.rawLines);
			const k = projLines.join('\n');
			const q = prevStepByText.get(k) ?? [];
			q.push(ps);
			prevStepByText.set(k, q);
		}
		nd.steps = nd.steps.map((nst) => {
			const key = nst.rawLines.join('\n');
			const q = prevStepByText.get(key);
			const match = q && q.length > 0 ? q.shift() : undefined;
			if (match) {
				return {
					...match,
					rawLines: [...match.rawLines],
					englishLines: match.englishLines ? [...match.englishLines] : null,
					leanLines: match.leanLines ? [...match.leanLines] : null,
					details: match.details.map((d) => ({ ...d }))
				};
			}
			return { ...nst, origin: view };
		});
	}
	return reparsed;
}
