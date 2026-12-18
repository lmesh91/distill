/**
 * Condition 5: 3-Pass Anchor-Preserving LCS `DocumentId` Reconciliation
 *
 * Keeps stable opaque `DocumentId`s and UI state (expand/collapse, selection, active language)
 * anchored to the logical proof step across insertions, deletions, in-place edits, and
 * English <-> Lean conversions.
 */

export interface ReconcilableStep {
	/** Server-emitted positional ID (may shift on insert/delete). */
	id: string;
	/** Deterministic structural anchor hash (`computeAnchorHash` in Lean). */
	anchorHash?: string;
	/** Parent branch/goal identifier (disambiguates identical steps in different subgoals). */
	parentGoalAnchor?: string;
	/** Step kind (`intro`, `have`, `split`, `close`, `step`, `gap`). */
	kind: string;
	/** Source text or tactic string for similarity scoring on in-place edits. */
	sourceText?: string;
	/** Goal type fingerprint before this step. */
	goalFingerprint?: string;
}

export interface ReconciledStep<T extends ReconcilableStep> {
	/** Stable client-side `DocumentId` preserved across edits. */
	stableId: string;
	/** Original step payload. */
	step: T;
	/** How this step was matched (`exact`, `edited`, or `inserted`). */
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

function exactKey(s: ReconcilableStep): string {
	const parent = s.parentGoalAnchor ?? '';
	const anchor = s.anchorHash && s.anchorHash.length > 0 ? s.anchorHash : `${s.kind}:${s.sourceText ?? ''}`;
	return `${parent}::${anchor}`;
}

function tokenize(text: string | undefined): Set<string> {
	if (!text) return new Set();
	const tokens = text
		.toLowerCase()
		.split(/[^a-z0-9_∈⊆∩∪∧∨→∀∃]+/u)
		.filter((t) => t.length > 0);
	return new Set(tokens);
}

function jaccardSimilarity(a: Set<string>, b: Set<string>): number {
	if (a.size === 0 && b.size === 0) return 1;
	if (a.size === 0 || b.size === 0) return 0;
	let intersection = 0;
	for (const tok of a) {
		if (b.has(tok)) intersection++;
	}
	const union = a.size + b.size - intersection;
	return union === 0 ? 0 : intersection / union;
}

function editSimilarity(prev: ReconcilableStep, next: ReconcilableStep): number {
	let score = 0;
	let weight = 0;

	// Parent branch agreement (weight 0.25)
	weight += 0.25;
	if ((prev.parentGoalAnchor ?? '') === (next.parentGoalAnchor ?? '')) {
		score += 0.25;
	}

	// Goal fingerprint agreement (weight 0.35)
	if (prev.goalFingerprint || next.goalFingerprint) {
		weight += 0.35;
		if (prev.goalFingerprint && prev.goalFingerprint === next.goalFingerprint) {
			score += 0.35;
		}
	}

	// Kind agreement (weight 0.15)
	weight += 0.15;
	if (prev.kind === next.kind) {
		score += 0.15;
	}

	// Source token Jaccard similarity (weight 0.25)
	weight += 0.25;
	score += 0.25 * jaccardSimilarity(tokenize(prev.sourceText), tokenize(next.sourceText));

	return weight === 0 ? 0 : score / weight;
}

/**
 * Compute index pairs `(prevIdx, nextIdx)` forming the Longest Common Subsequence
 * matched by exact `(parentGoalAnchor, anchorHash)` key.
 */
function computeExactAnchorLCS<T extends ReconcilableStep>(
	prev: ReconciledStep<T>[],
	next: T[]
): Array<[number, number]> {
	const m = prev.length;
	const n = next.length;
	const prevKeys = prev.map((p) => exactKey(p.step));
	const nextKeys = next.map((x) => exactKey(x));

	// Standard O(m*n) DP table (proof step lists are small, typically < 100 steps)
	const dp: number[][] = Array.from({ length: m + 1 }, () => new Array<number>(n + 1).fill(0));
	for (let i = m - 1; i >= 0; i--) {
		for (let j = n - 1; j >= 0; j--) {
			if (prevKeys[i] === nextKeys[j]) {
				dp[i][j] = 1 + dp[i + 1][j + 1];
			} else {
				dp[i][j] = Math.max(dp[i + 1][j], dp[i][j + 1]);
			}
		}
	}

	const pairs: Array<[number, number]> = [];
	let i = 0;
	let j = 0;
	while (i < m && j < n) {
		if (prevKeys[i] === nextKeys[j]) {
			pairs.push([i, j]);
			i++;
			j++;
		} else if (dp[i + 1][j] >= dp[i][j + 1]) {
			i++;
		} else {
			j++;
		}
	}
	return pairs;
}

/**
 * Reconcile `nextSteps` against `prevSteps` using the 3-pass anchor-preserving LCS algorithm,
 * pruning deleted steps from `uiState` while keeping all surviving steps' UI state intact.
 */
export function reconcileSteps<T extends ReconcilableStep>(
	declName: string,
	prevSteps: ReconciledStep<T>[],
	nextSteps: T[],
	prevUIState: StepUIState = { expanded: new Set(), selectedId: null },
	initialCounter = 1,
	editThreshold = 0.45
): ReconciliationResult<T> {
	let counter = initialCounter;
	const assigned: Array<ReconciledStep<T> | null> = new Array(nextSteps.length).fill(null);

	// Pass 1: Exact Anchor LCS
	const anchors = computeExactAnchorLCS(prevSteps, nextSteps);
	for (const [pi, nj] of anchors) {
		assigned[nj] = {
			stableId: prevSteps[pi].stableId,
			step: nextSteps[nj],
			matchKind: 'exact'
		};
	}

	// Pass 2: Bounded Gap Edit-in-Place Pairing (never crossing an anchored boundary)
	const boundaries: Array<[number, number]> = [
		[-1, -1],
		...anchors,
		[prevSteps.length, nextSteps.length]
	];

	for (let b = 0; b < boundaries.length - 1; b++) {
		const [pStart, nStart] = boundaries[b];
		const [pEnd, nEnd] = boundaries[b + 1];

		const unmatchedPrev: number[] = [];
		for (let pi = pStart + 1; pi < pEnd; pi++) unmatchedPrev.push(pi);
		const unmatchedNext: number[] = [];
		for (let nj = nStart + 1; nj < nEnd; nj++) unmatchedNext.push(nj);

		if (unmatchedPrev.length === 0 || unmatchedNext.length === 0) continue;

		// Score all pairs inside this gap and greedily match highest-scoring pairs >= threshold
		const candidates: Array<{ pi: number; nj: number; score: number }> = [];
		for (const pi of unmatchedPrev) {
			for (const nj of unmatchedNext) {
				const score = editSimilarity(prevSteps[pi].step, nextSteps[nj]);
				if (score >= editThreshold) {
					candidates.push({ pi, nj, score });
				}
			}
		}
		candidates.sort((a, c) => c.score - a.score);

		const usedPrev = new Set<number>();
		const usedNext = new Set<number>();
		for (const cand of candidates) {
			if (usedPrev.has(cand.pi) || usedNext.has(cand.nj)) continue;
			usedPrev.add(cand.pi);
			usedNext.add(cand.nj);
			assigned[cand.nj] = {
				stableId: prevSteps[cand.pi].stableId,
				step: nextSteps[cand.nj],
				matchKind: 'edited'
			};
		}
	}

	// Pass 3: Fresh IDs for genuine insertions & orphan UI cleanup
	const finalSteps: ReconciledStep<T>[] = nextSteps.map((step, nj) => {
		const existing = assigned[nj];
		if (existing) return existing;
		const freshId = `step:${declName}:r${counter++}`;
		return {
			stableId: freshId,
			step,
			matchKind: 'inserted'
		};
	});

	const survivingIds = new Set(finalSteps.map((s) => s.stableId));
	const nextExpanded = new Set<string>();
	for (const id of prevUIState.expanded) {
		if (survivingIds.has(id)) nextExpanded.add(id);
	}
	const nextSelected =
		prevUIState.selectedId && survivingIds.has(prevUIState.selectedId)
			? prevUIState.selectedId
			: null;

	return {
		steps: finalSteps,
		uiState: { expanded: nextExpanded, selectedId: nextSelected },
		nextCounter: counter
	};
}
