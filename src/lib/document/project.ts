import {
	cloneHybrid,
	leadingWhitespace,
	makeStepId,
	type HybridDetail,
	type HybridDocument,
	type HybridStep,
	type ProjectedView,
	type StepLanguage,
	type ViewLineOwner
} from './types.ts';
import { unwrapDocCommentLines, wrapProseLinesForLean } from './prose.ts';
import { computeHybridLineSpans } from './serialize.ts';
import { sanitizeEnglishText } from './reconcile.ts';

const unstructuredDoc = (preambleLines: string[]): HybridDocument => ({
	preambleLines,
	declarations: [],
	structuredFromLean: false
});

const makeAuthoredStep = (
	prefix: string,
	origin: StepLanguage,
	rawLine: string,
	indent: string,
	nestingDepth = 0
): HybridStep => ({
	id: makeStepId(prefix),
	origin,
	rawLines: [rawLine],
	indent,
	nestingDepth,
	englishLines: null,
	leanLines: null,
	unresolved: false,
	details: [],
	expanded: false
});

const linesToAuthoredSteps = (lines: string[], prefix: string, origin: StepLanguage): HybridStep[] =>
	lines
		.filter((l) => l.trim().length > 0)
		.map((l) =>
			makeAuthoredStep(
				prefix,
				origin,
				l.startsWith(' ') || l.startsWith('\t') ? l : `  ${l}`,
				leadingWhitespace(l) || '  '
			)
		);

function expandOwnerRange(
	owners: ViewLineOwner[],
	start: number,
	end: number,
	pred: (o: ViewLineOwner) => boolean
): [number, number] {
	let s = start;
	while (s > 0 && pred(owners[s - 1])) s--;
	let e = end;
	while (e < owners.length && pred(owners[e])) e++;
	return [s, e];
}

function mutateStep(doc: HybridDocument, stepId: string, fn: (st: HybridStep) => void): HybridDocument {
	const next = cloneHybrid(doc);
	for (const decl of next.declarations) {
		for (const st of decl.steps) {
			if (st.id === stepId) {
				fn(st);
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

	const isUnstructured = !doc.structuredFromLean || doc.declarations.length === 0;
	const preLines =
		view === 'lean'
			? wrapProseLinesForLean(doc.preambleLines, isUnstructured)
			: unwrapDocCommentLines(doc.preambleLines);
	for (let p = 0; p < preLines.length; p++) {
		pushLine(preLines[p], { kind: 'preamble', hybridLine: p });
	}
	if (isUnstructured) {
		return { view, text: lines.join('\n'), lines, owners, viewToHybridLine, hybridToViewLines };
	}

	const spans = computeHybridLineSpans(doc);
	for (let di = 0; di < doc.declarations.length; di++) {
		const decl = doc.declarations[di];
		const dSpan = spans.declSpans[di];
		const headerLines =
			decl.headerOrigin === view
				? decl.rawHeaderLines
				: view === 'english'
					? (decl.englishHeaderLines ?? decl.rawHeaderLines)
					: (decl.leanHeaderLines ?? decl.rawHeaderLines);
		for (const line of headerLines) {
			pushLine(line, { kind: 'header', declIdx: di, hybridLine: dSpan.headerStart });
		}
		if (view === 'english' && decl.steps.length === 0 && decl.inlineTermEnglishLines?.length) {
			const hLine = Math.max(dSpan.headerStart, dSpan.headerEnd - 1);
			for (const line of decl.inlineTermEnglishLines) {
				pushLine(line, { kind: 'step', declIdx: di, hybridLine: hLine });
			}
		}
		for (let si = 0; si < decl.steps.length; si++) {
			const st = decl.steps[si];
			const stSpan = dSpan.stepSpans[si];
			const snippet = (st.rawLines[0] ?? '').trim();
			let stepLines: string[];
			if (st.origin === view) {
				stepLines = st.rawLines;
			} else if (st.unresolved) {
				stepLines =
					view === 'lean'
						? st.leanLines?.length
							? st.leanLines
							: [`${st.indent}sorry -- [unresolved] ${snippet}`]
						: [`${st.indent}⋯ [unresolved] ${snippet}`];
			} else if (view === 'english') {
				stepLines = st.englishLines?.length ? st.englishLines : [`${st.indent}⋯ ${snippet}`];
			} else {
				stepLines = st.leanLines ?? [`${st.indent}-- [translating] ${snippet}`];
			}
			for (let li = 0; li < stepLines.length; li++) {
				const hLine = Math.min(stSpan.start + li, Math.max(stSpan.start, stSpan.end - 1));
				const outLine = view === 'english' ? sanitizeEnglishText(stepLines[li]) : stepLines[li];
				pushLine(outLine, { kind: 'step', declIdx: di, stepIdx: si, hybridLine: hLine, stepId: st.id });
			}
			if (view === 'english' && st.expanded && st.details.length > 0) {
				const emitDetails = (details: HybridDetail[], depth: number) => {
					const detailIndent = `${st.indent}${'  '.repeat(depth)}`;
					for (let deti = 0; deti < details.length; deti++) {
						const det = details[deti];
						const detailLine =
							det.kind === 'explanation_unavailable'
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
						if (det.expanded && det.children?.length) emitDetails(det.children, depth + 1);
					}
				};
				emitDetails(st.details, 1);
			}
		}
		const trailStart =
			dSpan.stepSpans.length > 0 ? dSpan.stepSpans[dSpan.stepSpans.length - 1].end : dSpan.headerEnd;
		const trailLines =
			view === 'lean'
				? wrapProseLinesForLean(decl.trailingLines, false)
				: unwrapDocCommentLines(decl.trailingLines);
		for (let ti = 0; ti < trailLines.length; ti++) {
			pushLine(trailLines[ti], { kind: 'trailing', declIdx: di, hybridLine: trailStart + ti });
		}
	}

	return { view, text: lines.join('\n'), lines, owners, viewToHybridLine, hybridToViewLines };
}

/** Toggle a specific step's expanded detail state in the hybrid document. */
export const toggleStepExpanded = (doc: HybridDocument, stepId: string): HybridDocument =>
	mutateStep(doc, stepId, (st) => {
		st.expanded = !st.expanded;
	});

/** Toggle a nested detail node's expanded state. */
export const toggleDetailExpanded = (
	doc: HybridDocument,
	stepId: string,
	detailId: string
): HybridDocument =>
	mutateStep(doc, stepId, (st) => {
		updateDetailTree(st.details, detailId, (d) => {
			d.expanded = !d.expanded;
		});
	});

/** Attach lazily-fetched hierarchical expansion children from `Distill.expandStep`. */
export const setStepExpansionDetails = (
	doc: HybridDocument,
	stepId: string,
	children: HybridDetail[],
	detailId?: string
): HybridDocument =>
	mutateStep(doc, stepId, (st) => {
		if (!detailId) {
			if (children.length > 0) st.details = children;
			st.expanded = true;
		} else {
			updateDetailTree(st.details, detailId, (d) => {
				d.children = children;
				d.expanded = true;
			});
		}
	});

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
	if (oldLines.length === newLines.length && oldLines.every((l, idx) => l === newLines[idx])) {
		return doc;
	}
	if (nextText.trim().length === 0) return unstructuredDoc(['']);
	if (!doc.structuredFromLean || doc.declarations.length === 0) return unstructuredDoc(newLines);

	let prefix = 0;
	const minLen = Math.min(oldLines.length, newLines.length);
	while (prefix < minLen && oldLines[prefix] === newLines[prefix]) prefix++;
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
	const deltaLines = newLines.length - oldLines.length;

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
	if (touchedOwners.length === 0) return unstructuredDoc(newLines);

	// Case 1: User edited expanded detail line(s) of a single parent step -> promote to English steps
	const detailOwner = touchedOwners.find((o) => o.kind === 'detail');
	const isSameDetail = (o: ViewLineOwner) =>
		detailOwner !== undefined &&
		o.kind === 'detail' &&
		o.declIdx === detailOwner.declIdx &&
		o.stepIdx === detailOwner.stepIdx;
	if (detailOwner?.declIdx !== undefined && detailOwner.stepIdx !== undefined && touchedOwners.every(isSameDetail)) {
		const decl = next.declarations[detailOwner.declIdx];
		const parentStep = decl?.steps[detailOwner.stepIdx];
		if (decl && parentStep && parentStep.details.length > 0) {
			const [detStart, detEnd] = expandOwnerRange(prevProj.owners, prefix, Math.max(prefix + 1, oldEnd), isSameDetail);
			const sliceEnd = Math.min(newLines.length, Math.max(detStart, detEnd + deltaLines));
			const replacementSteps = newLines
				.slice(detStart, sliceEnd)
				.map((l) => l.replace(/^\s*--\s*\[(?:detail|explanation unavailable)\]\s*/i, '').trim())
				.filter((l) => l.length > 0 && !/^Lean evidence:/i.test(l))
				.map((lineText) =>
					makeAuthoredStep('exp', 'english', `${parentStep.indent}${lineText}`, parentStep.indent, parentStep.nestingDepth)
				);
			if (replacementSteps.length === 0) parentStep.expanded = false;
			else decl.steps.splice(detailOwner.stepIdx, 1, ...replacementSteps);
			return next;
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
		if (oldEnd === prefix) {
			const insertedLines = newLines.slice(prefix, newEnd);
			let insertAt = decl.steps.length;
			const atOwner = prevProj.owners[prefix];
			const prevOwner = prefix > 0 ? prevProj.owners[prefix - 1] : undefined;
			if (atOwner?.declIdx === declIdx && atOwner.stepIdx !== undefined) insertAt = atOwner.stepIdx;
			else if (prevOwner?.declIdx === declIdx && prevOwner.stepIdx !== undefined) insertAt = prevOwner.stepIdx + 1;
			if (insertAt === decl.steps.length && insertedLines.every((l) => l.trim().length === 0)) {
				decl.trailingLines.push(...insertedLines);
				return next;
			}
			decl.steps.splice(insertAt, 0, ...linesToAuthoredSteps(insertedLines, 'ins', view));
			return next;
		}
		const stepOwners = touchedOwners.filter((o) => o.kind === 'step' && o.stepIdx !== undefined);
		if (stepOwners.length > 0) {
			const minStepIdx = Math.min(...stepOwners.map((o) => o.stepIdx!));
			const maxStepIdx = Math.max(...stepOwners.map((o) => o.stepIdx!));
			const [fullOldStart, fullOldEnd] = expandOwnerRange(
				prevProj.owners,
				prefix,
				oldEnd,
				(o) => o.kind === 'step' && o.declIdx === declIdx && o.stepIdx! >= minStepIdx && o.stepIdx! <= maxStepIdx
			);
			const fullNewEnd = Math.min(newLines.length, Math.max(fullOldStart, fullOldEnd + deltaLines));
			const replacementSteps = linesToAuthoredSteps(newLines.slice(fullOldStart, fullNewEnd), 'ed', view);
			const isHiddenInLean = (st: HybridStep) =>
				view === 'lean' && st.origin === 'english' && st.leanLines !== null && st.leanLines.length === 0;
			const sliceSteps = decl.steps.slice(minStepIdx, maxStepIdx + 1);
			let leadCount = 0;
			while (leadCount < sliceSteps.length && isHiddenInLean(sliceSteps[leadCount])) leadCount++;
			let trailCount = 0;
			while (trailCount < sliceSteps.length - leadCount && isHiddenInLean(sliceSteps[sliceSteps.length - 1 - trailCount])) {
				trailCount++;
			}
			decl.steps.splice(
				minStepIdx,
				maxStepIdx - minStepIdx + 1,
				...sliceSteps.slice(0, leadCount),
				...replacementSteps,
				...(trailCount > 0 ? sliceSteps.slice(sliceSteps.length - trailCount) : [])
			);
			return next;
		}
	}

	// Case 3: Edit touched preamble — splice only the edited slice so untouched `/-! ... -/` lines stay intact
	if (touchedOwners.every((o) => o.kind === 'preamble')) {
		next.preambleLines.splice(prefix, Math.max(0, oldEnd - prefix), ...newLines.slice(prefix, newEnd));
		return next;
	}

	// Case 4 & 5: Edit touched a single declaration's header or trailing lines
	if (declIndices.size === 1) {
		const declIdx = [...declIndices][0];
		const decl = next.declarations[declIdx];
		if (touchedOwners.every((o) => o.kind === 'header')) {
			const [hStart, hEnd] = expandOwnerRange(prevProj.owners, prefix, oldEnd, (o) => o.kind === 'header' && o.declIdx === declIdx);
			decl.headerOrigin = view;
			decl.rawHeaderLines = newLines.slice(hStart, Math.min(newLines.length, Math.max(hStart, hEnd + deltaLines)));
			decl.englishHeaderLines = null;
			decl.leanHeaderLines = null;
			return next;
		}
		if (touchedOwners.every((o) => o.kind === 'trailing')) {
			const [tStart, tEnd] = expandOwnerRange(prevProj.owners, prefix, oldEnd, (o) => o.kind === 'trailing' && o.declIdx === declIdx);
			decl.trailingLines = newLines.slice(tStart, Math.min(newLines.length, Math.max(tStart, tEnd + deltaLines)));
			return next;
		}
	}

	return unstructuredDoc(newLines);
}
