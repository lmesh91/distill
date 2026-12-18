<script lang="ts">
	import { onDestroy, onMount, tick, untrack } from 'svelte';
	import { subtreeLineRange } from '$lib/components/ProofStepNode.svelte';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import LeanResults from '$lib/components/LeanResults.svelte';
	import ProjectExplorer from '$lib/components/ProjectExplorer.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import ProofContextPopover, {
		type ContextHoverRequest
	} from '$lib/components/ProofContextPopover.svelte';
	import ProofView from '$lib/components/ProofView.svelte';
	import ResizeHandle from '$lib/components/ResizeHandle.svelte';
	import type {
		ApplyEnglishStepResult,
		ComposeDeclParams,
		ComposedDeclKind,
		Diagnostic,
		DocumentInspection,
		GoalAtResult,
		InteractiveDecl,
		InteractiveStep,
		LineTranslation,
		RpcSpan
	} from '$lib/lean/client';
	import {
		BLANK_DEMO_DOCUMENT,
		applyProvenanceToCorrespondence,
		cloneCorrespondenceMap,
		composeAuthoritativeDecl,
		createHistory,
		createNodeId,
		deleteDeclRange,
		deriveAuthoredOverlays,
		findCorrespondenceAtLine,
		insertBlockAtLine,
		insertStepAtLineWithCorrespondence,
		loadDocumentFromStorage,
		nextNodeSequence,
		pushHistory,
		reconcileCorrespondenceOnRangeEdit,
		redoHistory,
		renameSymbolInDocument,
		replaceDeclHeaderOrPassage,
		sanitizeNoticeForEnglishUi,
		saveDocumentToStorage,
		slugifyTitleToIdent,
		undoHistory,
		upsertCorrespondence,
		type CorrespondenceMap,
		type DocumentRevision,
		type DocumentSnapshot,
		type HistoryState,
		type LangMode,
		type NodeId
	} from '$lib/lean/englishDocument';
	import type { ActiveLineRange } from '$lib/lean/results';

	type Sample = {
		id: string;
		label: string;
		code: string;
	};

	const SAMPLES: Sample[] = [
		{
			id: 'demo-english-authoring',
			label: 'Demo levels (inline English editing)',
			code: `import Distill
open Distill

/-!
Set Intersection and Subsets.

Type a proof step in plain English (with $LaTeX$ math like $x \\in A \\cap B$) right below any proof,
or edit Lean directly in Split view.
-/

theorem inter_subset_left {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  sorry

theorem subset_inter {α : Type} (A B C : Set α) (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  sorry

theorem inter_comm {α : Type} (A B : Set α) : A ∩ B = B ∩ A := by
  ext
  · sorry
  · sorry
`
		},
		{
			id: 'textbook-concepts',
			label: 'Textbook & Concepts showcase',
			code: `import Distill
open Distill

/-!
Sets, Structures, and Distill Concepts.

Top-level comments, definitions, structures, inductive types, axioms, and \`distill_concept\`
declarations render together as a cohesive mathematical textbook passage.
-/

/-- A pair of subsets of a common ambient type. -/
structure SetPair (α : Type) where
  left : Set α
  right : Set α

/-- A two-sided branch tag for set membership arguments. -/
inductive Side where
  | left
  | right

/-- Two sets are disjoint if no element belongs to both. -/
def DisjointSets {α : Type} (A B : Set α) : Prop :=
  ∀ x, x ∈ A → x ∉ B

distill_concept DisjointSets where
  name := "disjoint"
  notation := "\\\\perp"
  definition := "two sets are disjoint when no element belongs to both"
  phrases := ["are disjoint", "disjoint"]

-- Hovering over DisjointSets or SetPair automatically shows its definition or fields.
theorem subset_rfl {α : Type} (A : Set α) : A ⊆ A := by
  intro x hx
  exact hx
`
		},
		{
			id: 'set-union',
			label: 'Set theory: union & subset',
			code: `import Distill
open Distill

theorem subset_union_left {α : Type} (A B : Set α) : A ⊆ A ∪ B := by
  intro x hx
  left
  exact hx

theorem union_comm {α : Type} (A B : Set α) : A ∪ B = B ∪ A := by
  apply Set.ext
  · intro x h
    cases h with
    | inl ha => right; exact ha
    | inr hb => left; exact hb
  · intro x h
    cases h with
    | inl hb => right; exact hb
    | inr ha => left; exact ha
`
		},
		{
			id: 'nested-have',
			label: 'Nested claims (have)',
			code: `import Distill

theorem nested_claims (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R := by
  intro hp
  have hq : Q := by
    exact hpq hp
  exact hqr hq
`
		},
		{
			id: 'arithmetic',
			label: 'Arithmetic & term proof',
			code: `import Distill

theorem add_zero_eq (n : Nat) : n + 0 = n := rfl

theorem two_plus_two : 2 + 2 = 4 := by
  rfl
`
		}
	];

	const NON_PROOF_ROLES = new Set([
		'Passage',
		'Note',
		'Definition',
		'Structure',
		'Inductive',
		'Axiom',
		'Concept',
		'Notation'
	]);

	// Document & view mode state (default: calm Write mode with Inspector collapsed)
	let selectedSample = $state(SAMPLES[0].id);
	let code = $state(SAMPLES[0].code);
	let docTitle = $state('Demo levels');
	let editingTitle = $state(false);
	let titleDraft = $state('');
	let langMode = $state<LangMode>('english');
	let explorerOpen = $state(false);
	let inspectorOpen = $state(false);
	let inspectorTab = $state<'context' | 'diagnostics' | 'provenance'>('context');
	let docMenuOpen = $state(false);
	let paletteOpen = $state(false);
	let paletteQuery = $state('');
	let paletteIndex = $state(0);

	let activeProjectPath = $state<string | null>(null);
	let status = $state('Connecting…');
	let diagnostics = $state<Diagnostic[]>([]);
	let inspection = $state<DocumentInspection | null>(null);
	let translatedLines = $state<LineTranslation[]>([]);
	let translationError = $state(false);
	let goalAt = $state<GoalAtResult | null>(null);
	let goalLoading = $state(false);
	let cursorPos = $state<{ line: number; character: number }>({ line: 0, character: 0 });
	let hoveredSpans = $state<RpcSpan[]>([]);
	let selectedStep = $state<InteractiveStep | null>(null);
	let selectedGapTarget = $state<{ declId: string; line: number; character: number } | null>(null);
	let syncScroll = $state(true);
	let loadedFileName = $state<string | null>(null);

	// ProofContextPopover state (active when Inspector is collapsed, matching /app/levels)
	let hoverPopoverOpen = $state(false);
	let hoverAnchorRect = $state<ContextHoverRequest['anchorRect'] | null>(null);
	let hoverInitialPhase = $state<'before' | 'after'>('after');
	let hoverGoalAt = $state<GoalAtResult | null>(null);
	let hoverGoalLoading = $state(false);
	let hoverLeaveTimer: ReturnType<typeof setTimeout> | undefined;
	let hoverReqSeq = 0;

	// Single authoritative correspondence & overlay store
	let typewriterBusy = $state(false);
	let lastEnglishResult = $state<ApplyEnglishStepResult | null>(null);
	let permissionDeclId = $state<string | null>(null);
	let correspondenceMap = $state<CorrespondenceMap>({});
	let documentRevision = $state<DocumentRevision>(1);
	let nextNodeSeq = 1;
	let syncConflictNotice = $state<string | null>(null);

	const authoredOverlays = $derived(deriveAuthoredOverlays(correspondenceMap));
	const provenanceEntries = $derived(
		Object.values(correspondenceMap).sort(
			(a, b) => a.leanRange.startLine - b.leanRange.startLine || a.nodeId.localeCompare(b.nodeId)
		)
	);

	function allocateNodeId(kind: 'decl' | 'step'): NodeId {
		const seq = Math.max(nextNodeSeq, nextNodeSequence(correspondenceMap));
		nextNodeSeq = seq + 1;
		return createNodeId(kind, seq);
	}

	// Persistence & undo/redo history state
	let hydrated = $state(false);
	let saveIndicator = $state<'idle' | 'saving' | 'saved'>('idle');
	let autoSaveTimer: ReturnType<typeof setTimeout> | undefined;
	let suppressHistoryPush = false;

	function currentSnapshot(): DocumentSnapshot {
		return {
			code,
			title: docTitle,
			documentRevision,
			correspondence: cloneCorrespondenceMap(correspondenceMap)
		};
	}

	let history = $state<HistoryState>(
		createHistory({
			code: SAMPLES[0].code,
			title: 'Demo levels',
			documentRevision: 1,
			correspondence: {}
		})
	);

	const canUndo = $derived(history.past.length > 0);
	const canRedo = $derived(history.future.length > 0);

	// Verification summary pill derived from diagnostics & inspection
	const errorCount = $derived(diagnostics.filter((d) => d.severity === 1).length);
	const incompleteCount = $derived.by(() => {
		if (!inspection) return 0;
		return inspection.declarations.filter(
			(d) =>
				!NON_PROOF_ROLES.has(d.role) &&
				(d.verification.hasSorry ||
					d.verification.hasGaps ||
					d.verification.status === 'partial')
		).length;
	});
	const verificationPill = $derived.by<{ label: string; kind: 'ok' | 'partial' | 'error' | 'busy' }>(() => {
		if (status === 'Checking…' || status === 'Connecting…') {
			return { label: status, kind: 'busy' };
		}
		if (errorCount > 0) {
			return {
				label: `✕ ${errorCount} ${errorCount === 1 ? 'error' : 'errors'}`,
				kind: 'error'
			};
		}
		if (incompleteCount > 0) {
			return {
				label: `● ${incompleteCount} incomplete`,
				kind: 'partial'
			};
		}
		if (status === 'Done') {
			return { label: '✓ Verified', kind: 'ok' };
		}
		return { label: status, kind: 'busy' };
	});

	function recordSnapshot() {
		if (suppressHistoryPush) return;
		history = pushHistory(history, currentSnapshot());
		documentRevision = history.revision;
	}

	function applySnapshot(snap: DocumentSnapshot) {
		suppressHistoryPush = true;
		correspondenceMap = cloneCorrespondenceMap(snap.correspondence);
		nextNodeSeq = nextNodeSequence(correspondenceMap);
		documentRevision = history.revision;
		docTitle = snap.title;
		code = snap.code;
		selectedStep = null;
		selectedGapTarget = null;
		lastEnglishResult = null;
		permissionDeclId = null;
		pendingEditTarget = null;
		pendingEnglishRevision = null;
		proofView?.resetViewState();
		suppressHistoryPush = false;
	}

	function handleUndo() {
		if (!canUndo) return;
		history = undoHistory(history);
		applySnapshot(history.present);
	}

	function handleRedo() {
		if (!canRedo) return;
		history = redoHistory(history);
		applySnapshot(history.present);
	}

	function persistNow() {
		clearTimeout(autoSaveTimer);
		const saved = saveDocumentToStorage({
			code,
			title: docTitle,
			langMode,
			documentRevision,
			correspondence: cloneCorrespondenceMap(correspondenceMap)
		});
		saveIndicator = saved ? 'saved' : 'idle';
	}

	function setLangMode(nextMode: LangMode) {
		langMode = nextMode;
		if (nextMode === 'english') {
			hoverPopoverOpen = false;
		}
	}

	function resetDocumentState(nextTitle: string, nextCode: string) {
		selectedStep = null;
		selectedGapTarget = null;
		hoveredSpans = [];
		lastEnglishResult = null;
		permissionDeclId = null;
		pendingEditTarget = null;
		pendingEnglishRevision = null;
		syncConflictNotice = null;
		correspondenceMap = {};
		nextNodeSeq = 1;
		docTitle = nextTitle;
		code = nextCode;
		proofView?.resetViewState();
		recordSnapshot();
	}

	function handleNewDocument() {
		loadedFileName = null;
		activeProjectPath = null;
		docMenuOpen = false;
		resetDocumentState('Untitled Document', BLANK_DEMO_DOCUMENT);
	}

	function handleExportLean() {
		docMenuOpen = false;
		const baseName = loadedFileName
			? loadedFileName.replace(/\.lean$/i, '')
			: slugifyTitleToIdent(docTitle, 'document');
		const filename = `${baseName || 'document'}.lean`;
		const blob = new Blob([code], { type: 'text/plain;charset=utf-8' });
		const url = URL.createObjectURL(blob);
		const link = document.createElement('a');
		link.href = url;
		link.download = filename;
		document.body.appendChild(link);
		link.click();
		document.body.removeChild(link);
		URL.revokeObjectURL(url);
	}

	function handleDirectLeanEdit(
		ranges: Array<{ startLine: number; endLine: number; newLineCount: number }>
	) {
		const nextRev = documentRevision + 1;
		let nextCorr = correspondenceMap;
		let totalInvalidated = 0;
		const sorted = [...ranges].sort((a, b) => b.startLine - a.startLine);
		for (const r of sorted) {
			const rec = reconcileCorrespondenceOnRangeEdit(
				nextCorr,
				r.startLine,
				r.endLine,
				r.newLineCount,
				nextRev,
				{ removeIntersecting: false, markDownstreamStale: true }
			);
			nextCorr = rec.correspondence;
			totalInvalidated += rec.invalidatedIds.length;
		}
		correspondenceMap = nextCorr;
		documentRevision = nextRev;
		if (totalInvalidated > 0) {
			syncConflictNotice =
				'Direct Lean edits marked affected authored steps for re-verification.';
		}
	}

	function findDeclForLine(line: number): InteractiveDecl | null {
		return (
			inspection?.declarations.find((d) => line >= d.span.startLine && line <= d.span.endLine) ??
			null
		);
	}

	function roleToComposedKind(role: string): ComposedDeclKind {
		const low = role.toLowerCase();
		if (low === 'lemma') return 'lemma';
		if (low === 'definition' || low === 'structure' || low === 'inductive') return 'definition';
		if (low === 'concept') return 'concept';
		if (low === 'passage' || low === 'note') return 'note';
		return 'theorem';
	}

	// Plain non-reactive revision counters
	let leanRevision = 0;
	let pendingEnglishRevision: number | null = null;
	let pendingEditTarget: {
		mode: 'insert' | 'replace';
		line: number;
		endLine?: number;
		character: number;
		relativePosition?: 'before' | 'after';
	} | null = null;

	let leanEditor = $state<LeanEditor>();
	let proofView = $state<ProofView>();
	let fileInput = $state<HTMLInputElement>();
	let paletteInput = $state<HTMLInputElement>();
	let titleInput = $state<HTMLInputElement>();

	// Resizable panels
	const minExplorerRem = 11;
	const minMainRem = 20;
	const minPaneRem = 12;
	const minInspectorRem = 15;
	let workspaceElWidth = $state(0);
	let explorerSize = $state(0);
	let mainAreaSize = $state(0);
	let inspectorSize = $state(0);
	let editorPaneSize = $state(0);
	let proofPaneSize = $state(0);

	let explorerWidth = $state<number>();
	let inspectorWidth = $state<number>();
	let editorSplitWidth = $state<number>();

	let colStart = { explorer: 0, main: 0, inspector: 0 };
	let splitStart = { editor: 0, total: 0 };

	function remPx(value: number) {
		return value * parseFloat(getComputedStyle(document.documentElement).fontSize);
	}
	function clampVal(v: number, min: number, max: number) {
		return Math.max(min, Math.min(v, max));
	}
	function pct(part: number, whole: number) {
		return whole ? (part / whole) * 100 : 0;
	}

	const workspaceColumns = $derived.by(() => {
		const cols: string[] = [];
		if (explorerOpen) {
			cols.push(`minmax(${minExplorerRem}rem, ${explorerWidth ? `${explorerWidth}px` : '15rem'})`);
			cols.push('auto');
		}
		cols.push(`minmax(${minMainRem}rem, 1fr)`);
		if (inspectorOpen) {
			cols.push('auto');
			cols.push(
				`minmax(${minInspectorRem}rem, ${inspectorWidth ? `${inspectorWidth}px` : '22rem'})`
			);
		}
		return cols.join(' ');
	});

	const mainAreaColumns = $derived.by(() => {
		if (langMode !== 'both') return 'minmax(0, 1fr)';
		if (editorSplitWidth !== undefined) return `${editorSplitWidth}px auto minmax(0, 1fr)`;
		return 'minmax(0, 1fr) auto minmax(0, 1fr)';
	});

	function startColResize() {
		colStart = { explorer: explorerSize, main: mainAreaSize, inspector: inspectorSize };
		if (explorerOpen) explorerWidth = explorerSize;
		if (inspectorOpen) inspectorWidth = inspectorSize;
	}
	function resizeExplorer(delta: number) {
		const max = colStart.explorer + colStart.main - remPx(minMainRem);
		explorerWidth = clampVal(
			colStart.explorer + delta,
			remPx(minExplorerRem),
			Math.max(remPx(minExplorerRem), max)
		);
	}
	function resizeInspector(delta: number) {
		const max = colStart.inspector + colStart.main - remPx(minMainRem);
		const next = colStart.inspector - delta;
		if (next < remPx(5)) {
			inspectorOpen = false;
			inspectorWidth = undefined;
		} else {
			inspectorWidth = clampVal(
				next,
				remPx(minInspectorRem),
				Math.max(remPx(minInspectorRem), max)
			);
		}
	}
	function startSplitResize() {
		splitStart = { editor: editorPaneSize, total: editorPaneSize + proofPaneSize };
	}
	function resizeSplit(delta: number) {
		const total = splitStart.total || mainAreaSize;
		const minPx = Math.min(remPx(minPaneRem), total / 3);
		editorSplitWidth = clampVal(splitStart.editor + delta, minPx, total - minPx);
	}

	const highlightedSpans = $derived(
		hoveredSpans.length > 0 ? hoveredSpans : (selectedStep?.leanSpans ?? [])
	);

	const activeDiagRange = $derived.by<ActiveLineRange | null>(() => {
		if (!inspection || inspection.declarations.length === 0) return null;
		const atCursor = inspection.declarations.find(
			(d) => cursorPos.line >= d.span.startLine && cursorPos.line <= d.span.endLine
		);
		if (atCursor) {
			return { startLine: atCursor.span.startLine, endLine: atCursor.span.endLine };
		}
		const firstIncomplete = inspection.declarations.find(
			(d) => d.verification.hasSorry || d.verification.hasGaps || d.verification.status === 'error'
		);
		if (firstIncomplete) {
			return { startLine: firstIncomplete.span.startLine, endLine: firstIncomplete.span.endLine };
		}
		return null;
	});

	let goalTimer: ReturnType<typeof setTimeout> | undefined;
	let goalReqSeq = 0;

	function targetLineForDecl(decl: InteractiveDecl): {
		line: number;
		character: number;
		isSorry: boolean;
	} {
		const lines = code.split('\n');
		const start = Math.max(0, decl.span.startLine);
		const end = Math.min(lines.length - 1, decl.span.endLine);

		if (
			selectedGapTarget &&
			selectedGapTarget.declId === decl.id &&
			selectedGapTarget.line >= start &&
			selectedGapTarget.line <= end
		) {
			const gapLineText = lines[selectedGapTarget.line] ?? '';
			const col = gapLineText.search(/\bsorry\b/);
			if (col >= 0) {
				return { line: selectedGapTarget.line, character: col, isSorry: true };
			}
		}

		for (let i = start; i <= end; i++) {
			const col = lines[i].search(/\bsorry\b/);
			if (col >= 0) {
				return { line: i, character: col, isSorry: true };
			}
		}
		if (cursorPos.line >= start && cursorPos.line <= end) {
			return { line: cursorPos.line, character: cursorPos.character, isSorry: false };
		}
		return { line: end, character: 2, isSorry: false };
	}

	function refreshGoalAt(line: number, character: number, immediate = false) {
		clearTimeout(goalTimer);
		const run = async () => {
			if (!leanEditor) return;
			const seq = ++goalReqSeq;
			goalLoading = true;
			const res = await leanEditor.goalAt(line, character);
			if (seq !== goalReqSeq) return;
			goalLoading = false;
			if (res) goalAt = res;
		};
		if (immediate) void run();
		else goalTimer = setTimeout(() => void run(), 120);
	}

	// Hover popover handlers (active when Inspector is collapsed)
	function handleHoverContext(req: ContextHoverRequest) {
		clearTimeout(hoverLeaveTimer);
		hoverAnchorRect = req.anchorRect;
		hoverInitialPhase = req.phase;
		hoverPopoverOpen = true;
		const seq = ++hoverReqSeq;
		hoverGoalLoading = true;
		void leanEditor?.goalAt(req.line, req.character).then((res) => {
			if (seq !== hoverReqSeq) return;
			hoverGoalLoading = false;
			if (res) hoverGoalAt = res;
		});
	}

	function handleLeaveContext() {
		clearTimeout(hoverLeaveTimer);
		hoverLeaveTimer = setTimeout(() => {
			hoverPopoverOpen = false;
		}, 160);
	}

	function handleCursor(pos: { line: number; character: number }) {
		cursorPos = pos;
		selectedStep = null;
		refreshGoalAt(pos.line, pos.character);
	}

	function handleSelectStep(step: InteractiveStep) {
		selectedStep = step;
		const span = step.leanSpans[0];
		if (span) {
			cursorPos = { line: span.startLine, character: span.startChar };
			if (langMode !== 'english') {
				leanEditor?.goTo(span.startLine, span.startChar);
			}
			refreshGoalAt(span.startLine, span.startChar, true);
		}
	}

	function handlePeekLean(step: InteractiveStep) {
		const span = step.leanSpans[0];
		langMode = 'both';
		selectedStep = step;
		if (span) {
			cursorPos = { line: span.startLine, character: span.startChar };
			void tick().then(() => {
				leanEditor?.goTo(span.startLine, span.startChar);
			});
		}
	}

	function handleSelectGapTarget(decl: InteractiveDecl, line: number, character: number) {
		selectedGapTarget = { declId: decl.id, line, character };
		cursorPos = { line, character };
		lastEnglishResult = null;
		pendingEditTarget = null;
		if (langMode !== 'english') {
			leanEditor?.goTo(line, character);
		}
		refreshGoalAt(line, character, true);
	}

	function handleFocusDecl(decl: InteractiveDecl) {
		selectedGapTarget = null;
		const target = targetLineForDecl(decl);
		cursorPos = { line: target.line, character: target.character };
		lastEnglishResult = null;
		pendingEditTarget = null;
		if (langMode !== 'english') {
			leanEditor?.goTo(target.line, target.character);
		}
		refreshGoalAt(target.line, target.character, true);
	}

	async function handleSubmitEnglishStep(
		decl: InteractiveDecl,
		english: string,
		chosenCandidateId?: string,
		allowHoles = false
	): Promise<boolean> {
		if (!leanEditor || typewriterBusy) return false;
		const fallbackTarget = targetLineForDecl(decl);
		const useEditTarget =
			(chosenCandidateId !== undefined || allowHoles) && pendingEditTarget !== null;
		const targetLine = useEditTarget ? pendingEditTarget!.line : fallbackTarget.line;
		const targetEndLine = useEditTarget ? pendingEditTarget!.endLine : undefined;
		const targetChar = useEditTarget ? pendingEditTarget!.character : fallbackTarget.character;
		const targetMode = useEditTarget ? pendingEditTarget!.mode : 'insert';
		const relativePosition = useEditTarget ? pendingEditTarget!.relativePosition : undefined;

		typewriterBusy = true;
		syncConflictNotice = null;
		const startRev = leanRevision;
		const stepNodeId =
			targetMode === 'replace'
				? (findCorrespondenceAtLine(correspondenceMap, targetLine, decl.declName)?.nodeId ??
					allocateNodeId('step'))
				: allocateNodeId('step');
		try {
			const res = await leanEditor.applyEnglishStep({
				english,
				line: targetLine,
				endLine: targetEndLine,
				character: targetChar,
				mode: targetMode,
				selectedCandidateId: chosenCandidateId,
				nodeId: stepNodeId,
				documentRevision,
				allowHoles
			});
			if (!res) return false;
			if (leanRevision !== startRev) {
				syncConflictNotice =
					'Document changed while checking your step. Review and try again if needed.';
				return false;
			}
			lastEnglishResult = res.ambiguity
				? { ...res, ambiguity: sanitizeNoticeForEnglishUi(res.ambiguity) }
				: res;
			if (res.needsPermission || res.intent.elaboration.kind === 'ambiguous' || res.ambiguity) {
				pendingEnglishRevision = leanRevision;
				permissionDeclId = decl.id;
				if (res.ambiguity) {
					syncConflictNotice = sanitizeNoticeForEnglishUi(res.ambiguity);
				}
				if (res.provenance) {
					correspondenceMap = applyProvenanceToCorrespondence(
						correspondenceMap,
						res.provenance,
						english,
						decl.declName
					);
				}
				if (!useEditTarget) pendingEditTarget = null;
				return false;
			}
			pendingEnglishRevision = null;
			pendingEditTarget = null;
			permissionDeclId = null;

			if (relativePosition && res.leanSnippet) {
				const inserted = insertStepAtLineWithCorrespondence(
					code,
					targetLine,
					res.leanSnippet,
					relativePosition,
					{ correspondence: correspondenceMap, documentRevision }
				);
				correspondenceMap = res.provenance
					? applyProvenanceToCorrespondence(
							inserted.correspondence,
							{
								...res.provenance,
								leanStartLine: inserted.insertedLine,
								leanEndLine: inserted.insertedLine + Math.max(0, inserted.addedLines - 1),
								documentRevision: inserted.documentRevision
							},
							english,
							decl.declName
						)
					: upsertCorrespondence(inserted.correspondence, {
							nodeId: stepNodeId,
							documentRevision: inserted.documentRevision,
							authoredText: english,
							authoredSpan: { start: 0, end: english.length },
							leanRange: {
								startLine: inserted.insertedLine,
								endLine: inserted.insertedLine + Math.max(0, inserted.addedLines - 1)
							},
							parsedKind: 'step',
							status: res.intent.elaboration.kind === 'elaborated' ? 'verified' : 'pending',
							declName: decl.declName
						});
				documentRevision = inserted.documentRevision;
				code = inserted.code;
				recordSnapshot();
				cursorPos = { line: inserted.insertedLine, character: 2 };
				if (res.intent.elaboration.kind === 'elaborated') {
					lastEnglishResult = null;
					return true;
				}
				return false;
			}

			if (res.updatedLean !== null) {
				const oldLineCount = code.split('\n').length;
				const totalLines = res.updatedLean.split('\n').length;
				const insertedAt =
					fallbackTarget.isSorry || targetMode === 'replace' ? targetLine : targetLine + 1;
				const replacedEnd =
					targetEndLine ??
					(fallbackTarget.isSorry || targetMode === 'replace' ? targetLine : targetLine);
				const addedLines =
					totalLines -
					oldLineCount +
					(fallbackTarget.isSorry || targetMode === 'replace' ? replacedEnd - targetLine + 1 : 0);
				const nextRev = documentRevision + 1;
				let reconciled = correspondenceMap;
				if (fallbackTarget.isSorry || targetMode === 'replace') {
					reconciled = reconcileCorrespondenceOnRangeEdit(
						reconciled,
						targetLine,
						replacedEnd,
						Math.max(1, addedLines),
						nextRev,
						{ removeIntersecting: false, markDownstreamStale: false }
					).correspondence;
				} else if (totalLines !== oldLineCount) {
					reconciled = reconcileCorrespondenceOnRangeEdit(
						reconciled,
						targetLine + 1,
						targetLine,
						Math.max(0, totalLines - oldLineCount),
						nextRev,
						{ markDownstreamStale: false }
					).correspondence;
				}
				correspondenceMap = res.provenance
					? applyProvenanceToCorrespondence(
							reconciled,
							{ ...res.provenance, documentRevision: nextRev },
							english,
							decl.declName
						)
					: upsertCorrespondence(reconciled, {
							nodeId: stepNodeId,
							documentRevision: nextRev,
							authoredText: english,
							authoredSpan: { start: 0, end: english.length },
							leanRange: {
								startLine: insertedAt,
								endLine: insertedAt + Math.max(0, addedLines - 1)
							},
							parsedKind: 'step',
							status: res.intent.elaboration.kind === 'elaborated' ? 'verified' : 'pending',
							declName: decl.declName
						});
				documentRevision = nextRev;
				code = res.updatedLean;
				selectedGapTarget = null;
				recordSnapshot();
				const nextLine = Math.min(insertedAt, totalLines - 1);
				cursorPos = { line: nextLine, character: 2 };
				if (res.intent.elaboration.kind === 'elaborated') {
					lastEnglishResult = null;
					return true;
				}
			}
			if (res.conflicts.length > 0 || res.intent.elaboration.kind === 'rejected') {
				permissionDeclId = decl.id;
			}
			return false;
		} finally {
			typewriterBusy = false;
		}
	}

	async function handleAllowHole(decl: InteractiveDecl, english: string) {
		await handleSubmitEnglishStep(decl, english, undefined, true);
	}

	function handleRewordStep(step: InteractiveStep, declName: string, newEnglish: string) {
		const sp = step.leanSpans[0];
		const endSp = step.leanSpans[step.leanSpans.length - 1] ?? sp;
		if (!sp) return;
		const nextRev = documentRevision + 1;
		const existingNodeId =
			step.authoredNodeId ??
			findCorrespondenceAtLine(correspondenceMap, sp.startLine, declName)?.nodeId ??
			allocateNodeId('step');
		correspondenceMap = upsertCorrespondence(correspondenceMap, {
			nodeId: existingNodeId,
			documentRevision: nextRev,
			authoredText: newEnglish,
			authoredSpan: { start: 0, end: newEnglish.length },
			leanRange: { startLine: sp.startLine, endLine: endSp.endLine },
			parsedKind: 'step',
			status: 'unverified_reword',
			declName
		});
		documentRevision = nextRev;
		recordSnapshot();
	}

	async function handleInsertGap(decl: InteractiveDecl) {
		await handleSubmitEnglishStep(decl, 'TODO', undefined, true);
	}

	async function handleEditStep(step: InteractiveStep, newEnglish: string) {
		if (!leanEditor || typewriterBusy) return;
		const span = step.leanSpans[0];
		const endSpan = step.leanSpans[step.leanSpans.length - 1] ?? span;
		if (!span) return;
		typewriterBusy = true;
		syncConflictNotice = null;
		const startRev = leanRevision;
		const ownerDecl = findDeclForLine(span.startLine);
		const stepNodeId =
			step.authoredNodeId ??
			findCorrespondenceAtLine(correspondenceMap, span.startLine, ownerDecl?.declName)?.nodeId ??
			allocateNodeId('step');
		try {
			const res = await leanEditor.applyEnglishStep({
				english: newEnglish,
				line: span.startLine,
				endLine: endSpan.endLine,
				character: span.startChar,
				mode: 'replace',
				nodeId: stepNodeId,
				documentRevision
			});
			if (!res) return;
			if (leanRevision !== startRev) {
				syncConflictNotice =
					'Document changed while checking your edited step. Review and try again if needed.';
				return;
			}
			lastEnglishResult = res.ambiguity
				? { ...res, ambiguity: sanitizeNoticeForEnglishUi(res.ambiguity) }
				: res;
			if (res.needsPermission || res.intent.elaboration.kind === 'ambiguous' || res.ambiguity) {
				pendingEnglishRevision = leanRevision;
				permissionDeclId = ownerDecl?.id ?? null;
				if (res.ambiguity) {
					syncConflictNotice = sanitizeNoticeForEnglishUi(res.ambiguity);
				}
				pendingEditTarget = {
					mode: 'replace',
					line: span.startLine,
					endLine: endSpan.endLine,
					character: span.startChar
				};
			} else if (res.updatedLean !== null) {
				pendingEnglishRevision = null;
				pendingEditTarget = null;
				permissionDeclId = null;
				const oldLineCount = code.split('\n').length;
				const newLineCount = res.updatedLean.split('\n').length;
				const replacedSpan = endSpan.endLine - span.startLine + 1;
				const replacementLineCount = Math.max(1, newLineCount - oldLineCount + replacedSpan);
				const nextRev = documentRevision + 1;
				const reconciled = reconcileCorrespondenceOnRangeEdit(
					correspondenceMap,
					span.startLine,
					endSpan.endLine,
					replacementLineCount,
					nextRev,
					{ removeIntersecting: false, markDownstreamStale: true }
				).correspondence;
				correspondenceMap = res.provenance
					? applyProvenanceToCorrespondence(
							reconciled,
							{ ...res.provenance, documentRevision: nextRev },
							newEnglish,
							ownerDecl?.declName
						)
					: upsertCorrespondence(reconciled, {
							nodeId: stepNodeId,
							documentRevision: nextRev,
							authoredText: newEnglish,
							authoredSpan: { start: 0, end: newEnglish.length },
							leanRange: {
								startLine: span.startLine,
								endLine: span.startLine + replacementLineCount - 1
							},
							parsedKind: 'step',
							status: res.intent.elaboration.kind === 'elaborated' ? 'verified' : 'pending',
							declName: ownerDecl?.declName
						});
				documentRevision = nextRev;
				code = res.updatedLean;
				recordSnapshot();
				cursorPos = { line: span.startLine, character: span.startChar };
				if (res.intent.elaboration.kind === 'elaborated') {
					lastEnglishResult = null;
				}
			} else if (res.conflicts.length > 0 || res.intent.elaboration.kind === 'rejected') {
				permissionDeclId = ownerDecl?.id ?? null;
			}
		} finally {
			typewriterBusy = false;
		}
	}

	async function handleInsertStepRelative(
		step: InteractiveStep,
		english: string,
		position: 'before' | 'after'
	): Promise<boolean> {
		if (!leanEditor || typewriterBusy) return false;
		const span = step.leanSpans[0];
		const endSpan = step.leanSpans[step.leanSpans.length - 1] ?? span;
		if (!span) return false;
		const targetLine = position === 'before' ? span.startLine : endSpan.endLine;
		const ownerDecl = findDeclForLine(span.startLine);
		typewriterBusy = true;
		syncConflictNotice = null;
		const startRev = leanRevision;
		const stepNodeId = allocateNodeId('step');
		try {
			const res = await leanEditor.applyEnglishStep({
				english,
				line: targetLine,
				character: span.startChar,
				mode: 'insert',
				nodeId: stepNodeId,
				documentRevision
			});
			if (!res) return false;
			if (leanRevision !== startRev) {
				syncConflictNotice =
					'Document changed while checking your inserted step. Review and try again if needed.';
				return false;
			}
			lastEnglishResult = res.ambiguity
				? { ...res, ambiguity: sanitizeNoticeForEnglishUi(res.ambiguity) }
				: res;
			if (res.needsPermission || res.intent.elaboration.kind === 'ambiguous' || res.ambiguity) {
				pendingEnglishRevision = leanRevision;
				permissionDeclId = ownerDecl?.id ?? null;
				if (res.ambiguity) {
					syncConflictNotice = sanitizeNoticeForEnglishUi(res.ambiguity);
				}
				pendingEditTarget = {
					mode: 'insert',
					line: targetLine,
					character: span.startChar,
					relativePosition: position
				};
				return false;
			}
			if (res.leanSnippet) {
				const inserted = insertStepAtLineWithCorrespondence(
					code,
					targetLine,
					res.leanSnippet,
					position,
					{ correspondence: correspondenceMap, documentRevision }
				);
				correspondenceMap = res.provenance
					? applyProvenanceToCorrespondence(
							inserted.correspondence,
							{
								...res.provenance,
								leanStartLine: inserted.insertedLine,
								leanEndLine: inserted.insertedLine + Math.max(0, inserted.addedLines - 1),
								documentRevision: inserted.documentRevision
							},
							english,
							ownerDecl?.declName
						)
					: upsertCorrespondence(inserted.correspondence, {
							nodeId: stepNodeId,
							documentRevision: inserted.documentRevision,
							authoredText: english,
							authoredSpan: { start: 0, end: english.length },
							leanRange: {
								startLine: inserted.insertedLine,
								endLine: inserted.insertedLine + Math.max(0, inserted.addedLines - 1)
							},
							parsedKind: 'step',
							status: res.intent.elaboration.kind === 'elaborated' ? 'verified' : 'pending',
							declName: ownerDecl?.declName
						});
				documentRevision = inserted.documentRevision;
				code = inserted.code;
				recordSnapshot();
				cursorPos = { line: inserted.insertedLine, character: span.startChar };
				if (res.intent.elaboration.kind === 'elaborated') {
					lastEnglishResult = null;
					return true;
				}
			}
			if (res.conflicts.length > 0 || res.intent.elaboration.kind === 'rejected') {
				permissionDeclId = ownerDecl?.id ?? null;
			}
			return false;
		} finally {
			typewriterBusy = false;
		}
	}

	function handleDeleteStep(step: InteractiveStep) {
		const range = subtreeLineRange(step);
		if (!range) return;
		const lines = code.split('\n');
		const start = Math.max(0, range.startLine);
		const end = Math.min(lines.length - 1, range.endLine);
		const curLine = lines[start] ?? '';
		const prevLine = lines[start - 1] ?? '';
		const nextLine = lines[end + 1] ?? '';
		const curIndent = (curLine.match(/^(\s*)/)?.[1] ?? '').length;
		const prevIndent = (prevLine.match(/^(\s*)/)?.[1] ?? '').length;
		const nextIndent = nextLine.trim() === '' ? -1 : (nextLine.match(/^(\s*)/)?.[1] ?? '').length;
		const bulletMatch = curLine.match(/^(\s*)([·.])\s*/);
		const armMatch = curLine.match(/^(\s*\|[^=]+=>)/);
		const wouldEmptyBy =
			/\bby\s*$/.test(prevLine.trimEnd()) && (nextLine.trim() === '' || nextIndent <= prevIndent);
		let replacementCount: number;
		if (bulletMatch) {
			lines.splice(start, end - start + 1, `${bulletMatch[1]}${bulletMatch[2]} sorry`);
			replacementCount = 1;
		} else if (armMatch) {
			lines.splice(start, end - start + 1, `${armMatch[1]} sorry`);
			replacementCount = 1;
		} else if (wouldEmptyBy) {
			const pad = ' '.repeat(Math.max(2, curIndent));
			lines.splice(start, end - start + 1, `${pad}sorry`);
			replacementCount = 1;
		} else {
			lines.splice(start, end - start + 1);
			replacementCount = 0;
		}
		const nextRev = documentRevision + 1;
		correspondenceMap = reconcileCorrespondenceOnRangeEdit(
			correspondenceMap,
			start,
			end,
			replacementCount,
			nextRev,
			{ removeIntersecting: true, markDownstreamStale: true }
		).correspondence;
		documentRevision = nextRev;
		code = lines.join('\n');
		selectedStep = null;
		recordSnapshot();
	}

	async function composeLeanBlock(
		kind: ComposedDeclKind,
		name: string,
		statement: string,
		extra: string,
		nodeId: NodeId
	): Promise<{ leanCode: string; leanName?: string } | null> {
		syncConflictNotice = null;
		const rpc = leanEditor
			? (params: ComposeDeclParams) => leanEditor!.composeEnglishDecl(params)
			: null;
		const res = await composeAuthoritativeDecl(
			{ kind, name, statement, extra, nodeId, documentRevision, existingCode: code },
			rpc
		);
		if (!res) {
			syncConflictNotice =
				'Could not interpret that statement. Please check the mathematical phrasing and try again.';
			return null;
		}
		if (res.error) {
			syncConflictNotice = sanitizeNoticeForEnglishUi(res.error);
			return null;
		}
		if (!res.leanCode.trim()) {
			syncConflictNotice =
				'Could not interpret that statement. Please check the mathematical phrasing and try again.';
			return null;
		}
		return { leanCode: res.leanCode, leanName: res.leanName };
	}

	async function handleComposeDecl(
		kind: ComposedDeclKind,
		name: string,
		statement: string,
		extra: string,
		insertAfterLine: number | null = null
	): Promise<boolean> {
		let finalName = name.trim();
		if (!finalName && kind !== 'note' && kind !== 'passage') {
			const titleSource = extra.trim() || statement.slice(0, 48);
			finalName = slugifyTitleToIdent(titleSource, kind, code);
		}
		const declNodeId = allocateNodeId('decl');
		const composed = await composeLeanBlock(kind, finalName, statement, extra, declNodeId);
		if (!composed) return false;

		const inserted = insertBlockAtLine(code, insertAfterLine, composed.leanCode, {
			correspondence: correspondenceMap,
			documentRevision
		});
		const snippetLineCount = composed.leanCode.trim().split('\n').length;
		correspondenceMap = upsertCorrespondence(inserted.correspondence, {
			nodeId: declNodeId,
			documentRevision: inserted.documentRevision,
			authoredText: statement,
			authoredSpan: { start: 0, end: statement.length },
			leanRange: {
				startLine: inserted.insertedStartLine,
				endLine: inserted.insertedStartLine + Math.max(0, snippetLineCount - 1)
			},
			parsedKind: kind,
			status: 'pending',
			declName: composed.leanName || finalName || undefined
		});
		documentRevision = inserted.documentRevision;
		code = inserted.code;
		recordSnapshot();
		const targetLine = Math.max(0, inserted.insertedStartLine);
		cursorPos = { line: targetLine, character: 2 };
		if (langMode !== 'english') {
			leanEditor?.goTo(targetLine, 2);
		} else {
			void tick().then(() => proofView?.focusLine(targetLine));
		}
		return true;
	}

	async function handleEditDecl(
		decl: InteractiveDecl,
		newStatement: string,
		newTitle: string
	): Promise<boolean> {
		const kind = roleToComposedKind(decl.role);
		const declNodeId =
			findCorrespondenceAtLine(correspondenceMap, decl.span.startLine, decl.declName)?.nodeId ??
			allocateNodeId('decl');
		const composed = await composeLeanBlock(kind, decl.declName, newStatement, newTitle, declNodeId);
		if (!composed) return false;

		const oldLineCount = code.split('\n').length;
		const replaced = replaceDeclHeaderOrPassage(
			code,
			decl.role,
			decl.span.startLine,
			decl.span.endLine,
			composed.leanCode,
			{ correspondence: correspondenceMap, documentRevision }
		);
		const newLineCount = replaced.code.split('\n').length;
		const delta = newLineCount - oldLineCount;
		correspondenceMap = upsertCorrespondence(replaced.correspondence, {
			nodeId: declNodeId,
			documentRevision: replaced.documentRevision,
			authoredText: newStatement,
			authoredSpan: { start: 0, end: newStatement.length },
			leanRange: {
				startLine: decl.span.startLine,
				endLine: Math.max(decl.span.startLine, decl.span.endLine + delta)
			},
			parsedKind: kind,
			status: 'pending',
			declName: composed.leanName || decl.declName
		});
		documentRevision = replaced.documentRevision;
		code = replaced.code;
		selectedGapTarget = null;
		recordSnapshot();
		cursorPos = { line: decl.span.startLine, character: 0 };
		return true;
	}

	function handleDeleteDecl(decl: InteractiveDecl) {
		const deleted = deleteDeclRange(code, decl.span.startLine, decl.span.endLine, {
			correspondence: correspondenceMap,
			documentRevision
		});
		correspondenceMap = deleted.correspondence;
		documentRevision = deleted.documentRevision;
		code = deleted.code;
		selectedStep = null;
		selectedGapTarget = null;
		recordSnapshot();
	}

	function handleRenameDecl(decl: InteractiveDecl, rawNewName: string) {
		const trimmed = rawNewName.trim();
		if (!trimmed || trimmed === decl.declName) return;
		const validIdent = /^[A-Za-z_][A-Za-z0-9_']*$/.test(trimmed)
			? trimmed
			: slugifyTitleToIdent(trimmed, decl.declName, code);
		if (!validIdent || validIdent === decl.declName) return;

		const renamed = renameSymbolInDocument(code, decl.declName, validIdent, {
			correspondence: correspondenceMap,
			documentRevision
		});
		if (renamed.replacements === 0) return;

		correspondenceMap = renamed.correspondence;
		documentRevision = renamed.documentRevision;
		code = renamed.code;
		recordSnapshot();
	}

	function applySample(id: string) {
		selectedSample = id;
		const sample = SAMPLES.find((s) => s.id === id);
		if (!sample) return;
		loadedFileName = null;
		activeProjectPath = null;
		docMenuOpen = false;
		resetDocumentState(sample.label, sample.code);
	}

	function handleSelectProjectFile(path: string, content: string) {
		activeProjectPath = path;
		loadedFileName = path;
		resetDocumentState(path.split('/').pop() ?? path, content);
	}

	async function handleFileUpload(event: Event) {
		const input = event.currentTarget as HTMLInputElement;
		const file = input.files?.[0];
		if (!file) return;
		const text = await file.text();
		loadedFileName = file.name;
		activeProjectPath = null;
		docMenuOpen = false;
		resetDocumentState(file.name.replace(/\.lean$/i, ''), text);
		input.value = '';
	}

	function startTitleEdit() {
		titleDraft = docTitle;
		editingTitle = true;
		void tick().then(() => titleInput?.select());
	}

	function commitTitleEdit() {
		editingTitle = false;
		const trimmed = titleDraft.trim();
		if (trimmed && trimmed !== docTitle) {
			docTitle = trimmed;
			recordSnapshot();
		}
	}

	// Command Palette items
	type PaletteCommand = {
		id: string;
		label: string;
		category: string;
		shortcut?: string;
		run: () => void;
	};

	const allPaletteCommands = $derived.by<PaletteCommand[]>(() => [
		{
			id: 'add-block',
			label: 'Insert Theorem, Lemma, Definition, Concept, or Passage',
			category: 'Author',
			run: () => {
				if (langMode === 'lean') langMode = 'english';
				void tick().then(() => proofView?.openComposer(null, null));
			}
		},
		{
			id: 'mode-write',
			label: 'Switch to Write view (focused English canvas)',
			category: 'View',
			shortcut: '⌘\\',
			run: () => setLangMode('english')
		},
		{
			id: 'mode-split',
			label: 'Switch to Split view (Lean + English)',
			category: 'View',
			shortcut: '⌘\\',
			run: () => setLangMode('both')
		},
		{
			id: 'mode-lean',
			label: 'Switch to Lean editor view',
			category: 'View',
			run: () => setLangMode('lean')
		},
		{
			id: 'toggle-inspector',
			label: inspectorOpen ? 'Hide Inspector drawer' : 'Show Inspector drawer (Context & Diagnostics)',
			category: 'View',
			shortcut: '⌘I',
			run: () => (inspectorOpen = !inspectorOpen)
		},
		{
			id: 'toggle-files',
			label: explorerOpen ? 'Hide Project Files drawer' : 'Show Project Files drawer',
			category: 'View',
			shortcut: '⌘B',
			run: () => (explorerOpen = !explorerOpen)
		},
		{
			id: 'new-doc',
			label: 'New blank document',
			category: 'Document',
			run: handleNewDocument
		},
		{
			id: 'save-doc',
			label: 'Save document now',
			category: 'Document',
			shortcut: '⌘S',
			run: persistNow
		},
		{
			id: 'export-lean',
			label: 'Export .lean file',
			category: 'Document',
			run: handleExportLean
		},
		{
			id: 'load-lean',
			label: 'Load local .lean file…',
			category: 'Document',
			run: () => fileInput?.click()
		},
		...(canUndo
			? [{ id: 'undo', label: 'Undo last edit', category: 'Edit', shortcut: '⌘Z', run: handleUndo }]
			: []),
		...(canRedo
			? [{ id: 'redo', label: 'Redo edit', category: 'Edit', shortcut: '⌘⇧Z', run: handleRedo }]
			: []),
		...SAMPLES.map((sample) => ({
			id: `sample-${sample.id}`,
			label: `Sample: ${sample.label}`,
			category: 'Samples',
			run: () => applySample(sample.id)
		}))
	]);

	const filteredCommands = $derived.by(() => {
		const q = paletteQuery.trim().toLowerCase();
		if (!q) return allPaletteCommands;
		return allPaletteCommands.filter(
			(cmd) =>
				cmd.label.toLowerCase().includes(q) || cmd.category.toLowerCase().includes(q)
		);
	});

	function openPalette() {
		docMenuOpen = false;
		paletteQuery = '';
		paletteIndex = 0;
		paletteOpen = true;
		void tick().then(() => paletteInput?.focus());
	}

	function runPaletteCommand(cmd: PaletteCommand) {
		paletteOpen = false;
		cmd.run();
	}

	function handleGlobalKeydown(event: KeyboardEvent) {
		if (event.key === 'Escape') {
			if (paletteOpen) {
				event.preventDefault();
				paletteOpen = false;
				return;
			}
			if (docMenuOpen) {
				docMenuOpen = false;
				return;
			}
		}

		if (!(event.metaKey || event.ctrlKey)) return;
		const key = event.key.toLowerCase();

		// Global workspace shortcuts work even inside inputs
		if (key === 'k') {
			event.preventDefault();
			if (paletteOpen) paletteOpen = false;
			else openPalette();
			return;
		}
		if (event.key === '\\') {
			event.preventDefault();
			setLangMode(langMode === 'both' ? 'english' : 'both');
			return;
		}
		if (key === 'i') {
			event.preventDefault();
			inspectorOpen = !inspectorOpen;
			return;
		}
		if (key === 'b') {
			event.preventDefault();
			explorerOpen = !explorerOpen;
			return;
		}
		if (key === 's') {
			event.preventDefault();
			persistNow();
			return;
		}

		const target = event.target as HTMLElement | null;
		if (
			target &&
			(target.tagName === 'INPUT' ||
				target.tagName === 'TEXTAREA' ||
				target.isContentEditable ||
				target.closest('math-field') ||
				target.closest('.cm-editor'))
		) {
			return;
		}
		if (key === 'z') {
			event.preventDefault();
			if (event.shiftKey) handleRedo();
			else handleUndo();
		} else if (key === 'y') {
			event.preventDefault();
			handleRedo();
		}
	}

	onMount(() => {
		const params = new URLSearchParams(window.location.search);
		const modeParam = params.get('mode');
		const urlMode: LangMode | null =
			modeParam === 'both' || modeParam === 'english' || modeParam === 'lean'
				? modeParam
				: null;

		const saved = loadDocumentFromStorage();
		if (saved) {
			suppressHistoryPush = true;
			correspondenceMap = cloneCorrespondenceMap(saved.correspondence);
			nextNodeSeq = nextNodeSequence(correspondenceMap);
			documentRevision = saved.documentRevision || 1;
			code = saved.code;
			docTitle = saved.title || 'Untitled Document';
			langMode = urlMode ?? saved.langMode;
			inspectorOpen = langMode !== 'english';
			history = createHistory(currentSnapshot());
			saveIndicator = 'saved';
			suppressHistoryPush = false;
		} else {
			langMode = urlMode ?? 'english';
			inspectorOpen = langMode !== 'english';
		}
		hydrated = true;
	});

	// Debounced automatic persistence to localStorage
	$effect(() => {
		void code;
		void docTitle;
		void langMode;
		void documentRevision;
		if (!hydrated) return;
		untrack(() => {
			saveIndicator = 'saving';
			clearTimeout(autoSaveTimer);
			autoSaveTimer = setTimeout(() => {
				persistNow();
			}, 500);
		});
	});

	// Track Lean document revisions without reactive self-dependency loops
	$effect(() => {
		void code;
		untrack(() => {
			leanRevision += 1;
			if (pendingEnglishRevision !== null && leanRevision !== pendingEnglishRevision) {
				lastEnglishResult = null;
				permissionDeclId = null;
				pendingEnglishRevision = null;
				pendingEditTarget = null;
				syncConflictNotice = 'Document updated; cleared pending disambiguation.';
			}
		});
	});

	onDestroy(() => {
		clearTimeout(goalTimer);
		clearTimeout(autoSaveTimer);
		clearTimeout(hoverLeaveTimer);
	});
</script>

<svelte:window
	onkeydown={handleGlobalKeydown}
	onclick={(e) => {
		if (docMenuOpen && !(e.target as HTMLElement | null)?.closest('.doc-menu-wrap')) {
			docMenuOpen = false;
		}
	}}
/>
<svelte:head><title>{docTitle} · Distill</title></svelte:head>

<main class="editor-shell">
	<header class="command-bar">
		<div class="bar-left">
			{#if editingTitle}
				<input
					bind:this={titleInput}
					type="text"
					class="title-input"
					bind:value={titleDraft}
					aria-label="Document title"
					onblur={commitTitleEdit}
					onkeydown={(e) => {
						if (e.key === 'Enter') {
							e.preventDefault();
							commitTitleEdit();
						} else if (e.key === 'Escape') {
							editingTitle = false;
						}
					}}
				/>
			{:else}
				<button
					type="button"
					class="title-btn"
					title="Click to rename document"
					onclick={startTitleEdit}
				>
					<span class="doc-title">{docTitle}</span>
				</button>
			{/if}

			{#if saveIndicator === 'saved'}
				<span class="save-dot saved" role="status" title="Saved locally">Saved</span>
			{:else if saveIndicator === 'saving'}
				<span class="save-dot saving" role="status" title="Saving changes">Saving…</span>
			{/if}
		</div>

		<div class="bar-center">
			<div class="mode-pill" role="group" aria-label="Editor view mode">
				<button
					type="button"
					class:active={langMode === 'english'}
					aria-pressed={langMode === 'english'}
					aria-label="Write (English)"
					onclick={() => setLangMode('english')}
				>
					Write
				</button>
				<button
					type="button"
					class:active={langMode === 'both'}
					aria-pressed={langMode === 'both'}
					aria-label="Split (Lean and English)"
					onclick={() => setLangMode('both')}
				>
					Split
				</button>
				<button
					type="button"
					class:active={langMode === 'lean'}
					aria-pressed={langMode === 'lean'}
					aria-label="Lean"
					onclick={() => setLangMode('lean')}
				>
					Lean
				</button>
			</div>
		</div>

		<div class="bar-right">
			<button
				type="button"
				class="verify-pill kind-{verificationPill.kind}"
				title="Open Diagnostics in Inspector"
				onclick={() => {
					if (inspectorOpen && inspectorTab === 'diagnostics') {
						inspectorOpen = false;
					} else {
						inspectorTab = 'diagnostics';
						inspectorOpen = true;
					}
				}}
			>
				{verificationPill.label}
			</button>

			<button
				type="button"
				class="icon-btn"
				class:active={explorerOpen}
				aria-expanded={explorerOpen}
				title="Project files (⌘B)"
				aria-label="Toggle project files"
				onclick={() => (explorerOpen = !explorerOpen)}
			>
				Files
			</button>

			<button
				type="button"
				class="icon-btn"
				class:active={inspectorOpen}
				aria-expanded={inspectorOpen}
				title="Proof context & diagnostics (⌘I)"
				aria-label="Toggle inspector"
				onclick={() => (inspectorOpen = !inspectorOpen)}
			>
				Inspector
				{#if !inspectorOpen && errorCount > 0}
					<span class="badge-count">{errorCount}</span>
				{/if}
			</button>

			<div class="doc-menu-wrap">
				<button
					type="button"
					class="icon-btn menu-trigger"
					aria-expanded={docMenuOpen}
					aria-haspopup="menu"
					title="Document menu"
					aria-label="Document menu"
					onclick={() => (docMenuOpen = !docMenuOpen)}
				>
					⋯
				</button>

				{#if docMenuOpen}
					<div class="doc-menu" role="menu">
						<button type="button" role="menuitem" onclick={openPalette}>
							<span>Command palette…</span>
							<kbd>⌘K</kbd>
						</button>
						<button type="button" role="menuitem" onclick={handleNewDocument}>
							<span>New document</span>
						</button>
						<button
							type="button"
							role="menuitem"
							onclick={() => {
								docMenuOpen = false;
								persistNow();
							}}
						>
							<span>Save</span>
							<kbd>⌘S</kbd>
						</button>
						<div class="menu-sep" role="separator"></div>
						<button
							type="button"
							role="menuitem"
							disabled={!canUndo}
							onclick={() => {
								docMenuOpen = false;
								handleUndo();
							}}
						>
							<span>Undo</span>
							<kbd>⌘Z</kbd>
						</button>
						<button
							type="button"
							role="menuitem"
							disabled={!canRedo}
							onclick={() => {
								docMenuOpen = false;
								handleRedo();
							}}
						>
							<span>Redo</span>
							<kbd>⌘⇧Z</kbd>
						</button>
						<div class="menu-sep" role="separator"></div>
						<button
							type="button"
							role="menuitem"
							onclick={() => {
								docMenuOpen = false;
								fileInput?.click();
							}}
						>
							<span>Load .lean…</span>
						</button>
						<button type="button" role="menuitem" onclick={handleExportLean}>
							<span>Export .lean</span>
						</button>
						<div class="menu-sep" role="separator"></div>
						<div class="menu-label">Samples</div>
						{#each SAMPLES as sample (sample.id)}
							<button
								type="button"
								role="menuitem"
								class:selected={selectedSample === sample.id}
								onclick={() => applySample(sample.id)}
							>
								<span>{sample.label}</span>
							</button>
						{/each}
					</div>
				{/if}
			</div>

			<input
				bind:this={fileInput}
				type="file"
				accept=".lean,.txt"
				class="sr-only"
				onchange={handleFileUpload}
			/>
		</div>
	</header>

	{#if loadedFileName || syncConflictNotice}
		<div class="status-strip">
			{#if loadedFileName}
				<span class="file-banner">Viewing <code>{loadedFileName}</code></span>
			{/if}
			{#if syncConflictNotice}
				<span class="conflict-banner" role="status">
					{syncConflictNotice}
					<button type="button" class="dismiss-btn" onclick={() => (syncConflictNotice = null)}>
						×
					</button>
				</span>
			{/if}
		</div>
	{/if}

	<div
		class="workspace"
		style:--workspace-columns={workspaceColumns}
		bind:clientWidth={workspaceElWidth}
	>
		{#if explorerOpen}
			<aside
				class="drawer-pane explorer-pane"
				id="sandbox-explorer"
				aria-label="Lean project explorer"
				bind:offsetWidth={explorerSize}
			>
				<ProjectExplorer activePath={activeProjectPath} onselectFile={handleSelectProjectFile} />
			</aside>
			<ResizeHandle
				orientation="vertical"
				label="Resize project explorer"
				controls="sandbox-explorer"
				value={pct(explorerSize, workspaceElWidth)}
				onstart={startColResize}
				onmove={resizeExplorer}
			/>
		{/if}

		<div
			class="main-area mode-{langMode}"
			style:--main-columns={mainAreaColumns}
			bind:offsetWidth={mainAreaSize}
		>
			<!-- Keep LeanEditor mounted in Write mode (visually hidden) so the Lean RPC session stays live -->
			<div
				class="editor-pane"
				id="sandbox-editor"
				class:hidden={langMode === 'english'}
				bind:offsetWidth={editorPaneSize}
			>
				<LeanEditor
					bind:this={leanEditor}
					bind:value={code}
					{highlightedSpans}
					{authoredOverlays}
					showContextHover={!inspectorOpen}
					onhoverContext={handleHoverContext}
					onleaveContext={handleLeaveContext}
					onstatus={(nextStatus) => (status = nextStatus)}
					ondiagnostics={(nextDiags) => (diagnostics = nextDiags)}
					oninspection={(nextInspection) => {
						inspection = nextInspection;
						translationError = nextInspection === null;
						translatedLines = nextInspection?.lines ?? [];
						if (nextInspection) {
							const proofDecls = nextInspection.declarations.filter(
								(d) => !NON_PROOF_ROLES.has(d.role)
							);
							const focusDecl =
								proofDecls.find(
									(d) => cursorPos.line >= d.span.startLine && cursorPos.line <= d.span.endLine
								) ??
								proofDecls.find((d) => d.verification.hasSorry || d.verification.hasGaps) ??
								proofDecls[0];
							if (focusDecl) {
								const target = targetLineForDecl(focusDecl);
								refreshGoalAt(target.line, target.character, true);
							} else {
								refreshGoalAt(cursorPos.line, cursorPos.character, true);
							}
						}
					}}
					oncursor={handleCursor}
					onuseredit={handleDirectLeanEdit}
					onscrollline={(line) => {
						if (syncScroll && langMode === 'both') proofView?.scrollToLeanLine(line);
					}}
				/>
			</div>

			{#if langMode === 'both'}
				<ResizeHandle
					orientation="vertical"
					label="Resize Lean and English panels"
					controls="sandbox-editor"
					value={pct(editorPaneSize, mainAreaSize)}
					onstart={startSplitResize}
					onmove={resizeSplit}
				/>
			{/if}

			{#if langMode !== 'lean'}
				<section
					class="proof-pane"
					class:panel={langMode === 'both'}
					class:calm-page={langMode === 'english'}
					aria-label="Mathematical document"
					bind:offsetWidth={proofPaneSize}
				>
					<ProofView
						bind:this={proofView}
						bind:syncScroll
						showSyncScroll={langMode === 'both'}
						showContextHover={!inspectorOpen}
						editableEnglish={true}
						calmCanvas={langMode === 'english'}
						{documentRevision}
						{typewriterBusy}
						{lastEnglishResult}
						{permissionDeclId}
						heading={langMode === 'both' ? 'English proof' : ''}
						headingId="sandbox-proof"
						{inspection}
						fallbackLines={translatedLines}
						{translationError}
						activeLine={cursorPos.line}
						activeGapLine={selectedGapTarget?.line ?? null}
						selectedStepId={selectedStep?.id ?? null}
						onhoverSpans={(spans) => (hoveredSpans = spans)}
						onselectStep={handleSelectStep}
						onselectGapTarget={handleSelectGapTarget}
						onhoverContext={handleHoverContext}
						onleaveContext={handleLeaveContext}
						onscrollLine={(line) => {
							if (syncScroll && langMode === 'both') leanEditor?.scrollToLine(line);
						}}
						onsubmitEnglishStep={(decl, english) => handleSubmitEnglishStep(decl, english)}
						onselectCandidate={(decl, english, cid) => handleSubmitEnglishStep(decl, english, cid)}
						oninsertGap={handleInsertGap}
						{diagnostics}
						{code}
						oneditStep={handleEditStep}
						onrewordStep={handleRewordStep}
						ondeleteStep={handleDeleteStep}
						oninsertStepBefore={(step, english) =>
							handleInsertStepRelative(step, english, 'before')}
						oninsertStepAfter={(step, english) => handleInsertStepRelative(step, english, 'after')}
						onallowHole={handleAllowHole}
						ondismissPermission={() => {
							lastEnglishResult = null;
							permissionDeclId = null;
							pendingEditTarget = null;
							pendingEnglishRevision = null;
						}}
						oncomposeDecl={handleComposeDecl}
						oneditDecl={handleEditDecl}
						ondeleteDecl={handleDeleteDecl}
						onrenameDecl={handleRenameDecl}
						onfocusDecl={handleFocusDecl}
						onpeekLean={handlePeekLean}
						resolveAtom={(kind, leanName, title) =>
							leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
						expandStep={(decl, stepId) =>
							leanEditor?.expandStep(decl, stepId) ?? Promise.resolve([])}
					/>
				</section>
			{/if}
		</div>

		{#if inspectorOpen}
			<ResizeHandle
				orientation="vertical"
				label="Resize inspector drawer"
				controls="sandbox-inspector"
				value={pct(inspectorSize, workspaceElWidth)}
				onstart={startColResize}
				onmove={resizeInspector}
			/>

			<aside
				class="drawer-pane inspector-drawer"
				id="sandbox-inspector"
				aria-label="Proof context, diagnostics, and provenance"
				bind:offsetWidth={inspectorSize}
			>
				<div class="inspector-tabs" role="tablist">
					<button
						type="button"
						role="tab"
						aria-selected={inspectorTab === 'context'}
						class:active={inspectorTab === 'context'}
						onclick={() => (inspectorTab = 'context')}
					>
						Context
					</button>
					<button
						type="button"
						role="tab"
						aria-selected={inspectorTab === 'diagnostics'}
						class:active={inspectorTab === 'diagnostics'}
						onclick={() => (inspectorTab = 'diagnostics')}
					>
						Diagnostics
						{#if errorCount > 0}
							<span class="tab-badge">{errorCount}</span>
						{/if}
					</button>
					<button
						type="button"
						role="tab"
						aria-selected={inspectorTab === 'provenance'}
						class:active={inspectorTab === 'provenance'}
						onclick={() => (inspectorTab = 'provenance')}
					>
						Provenance
					</button>
				</div>

				<div class="inspector-body">
					{#if inspectorTab === 'context'}
						<ProofContext
							{goalAt}
							loading={goalLoading}
							{status}
							{langMode}
							showHeader={false}
							resolveAtom={(kind, leanName, title) =>
								leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
						/>
					{:else if inspectorTab === 'diagnostics'}
						<div class="diagnostics-scroll">
							<LeanResults
								{status}
								{diagnostics}
								englishOnly={langMode === 'english'}
								activeRange={activeDiagRange}
								onselect={(line, character) => {
									cursorPos = { line, character };
									if (langMode === 'english') {
										proofView?.focusLine(line);
									} else {
										leanEditor?.goTo(line, character);
									}
								}}
							/>
						</div>
					{:else}
						<div class="provenance-scroll">
							{#if provenanceEntries.length === 0}
								<p class="provenance-empty">
									No authored English steps or declarations recorded in this session yet.
								</p>
							{:else}
								<ul class="provenance-list">
									{#each provenanceEntries as entry (entry.nodeId)}
										<li>
											<button
												type="button"
												class="provenance-row"
												onclick={() => {
													cursorPos = { line: entry.leanRange.startLine, character: 0 };
													if (langMode === 'english') {
														proofView?.focusLine(entry.leanRange.startLine);
													} else {
														leanEditor?.goTo(entry.leanRange.startLine, 0);
													}
												}}
											>
												<div class="prov-top">
													<span class="prov-kind">{entry.parsedKind}</span>
													<span class="prov-status status-{entry.status}">{entry.status}</span>
													<span class="prov-lines">
														L{entry.leanRange.startLine + 1}
														{#if entry.leanRange.endLine > entry.leanRange.startLine}
															–{entry.leanRange.endLine + 1}
														{/if}
													</span>
												</div>
												<div class="prov-text">{entry.authoredText}</div>
											</button>
										</li>
									{/each}
								</ul>
							{/if}
						</div>
					{/if}
				</div>
			</aside>
		{/if}
	</div>

	<ProofContextPopover
		open={hoverPopoverOpen && !inspectorOpen}
		anchorRect={hoverAnchorRect}
		goalAt={hoverGoalAt}
		loading={hoverGoalLoading}
		initialPhase={hoverInitialPhase}
		onenter={() => clearTimeout(hoverLeaveTimer)}
		onleave={handleLeaveContext}
		onclose={() => (hoverPopoverOpen = false)}
		resolveAtom={(kind, leanName, title) =>
			leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
	/>

	{#if paletteOpen}
		<div
			class="palette-backdrop"
			role="presentation"
			onclick={(e) => {
				if (e.target === e.currentTarget) paletteOpen = false;
			}}
		>
			<div class="palette-modal" role="dialog" aria-label="Command palette">
				<input
					bind:this={paletteInput}
					type="text"
					class="palette-input"
					placeholder="Type a command or sample name…"
					aria-label="Filter commands"
					bind:value={paletteQuery}
					oninput={() => (paletteIndex = 0)}
					onkeydown={(e) => {
						if (e.key === 'ArrowDown') {
							e.preventDefault();
							if (filteredCommands.length > 0) {
								paletteIndex = (paletteIndex + 1) % filteredCommands.length;
							}
						} else if (e.key === 'ArrowUp') {
							e.preventDefault();
							if (filteredCommands.length > 0) {
								paletteIndex =
									(paletteIndex - 1 + filteredCommands.length) % filteredCommands.length;
							}
						} else if (e.key === 'Enter') {
							e.preventDefault();
							const chosen = filteredCommands[paletteIndex];
							if (chosen) runPaletteCommand(chosen);
						} else if (e.key === 'Escape') {
							e.preventDefault();
							paletteOpen = false;
						}
					}}
				/>
				<ul class="palette-list" role="listbox">
					{#if filteredCommands.length === 0}
						<li class="palette-empty">No matching commands.</li>
					{:else}
						{#each filteredCommands as cmd, idx (cmd.id)}
							<li>
								<button
									type="button"
									class="palette-item"
									class:active={idx === paletteIndex}
									role="option"
									aria-selected={idx === paletteIndex}
									onmouseenter={() => (paletteIndex = idx)}
									onclick={() => runPaletteCommand(cmd)}
								>
									<span class="palette-cat">{cmd.category}</span>
									<span class="palette-label">{cmd.label}</span>
									{#if cmd.shortcut}
										<kbd>{cmd.shortcut}</kbd>
									{/if}
								</button>
							</li>
						{/each}
					{/if}
				</ul>
			</div>
		</div>
	{/if}
</main>

<style>
	.editor-shell {
		display: flex;
		flex-direction: column;
		height: calc(100vh - 3.5rem);
		width: 100%;
		background: var(--color-page);
		color: var(--color-text);
	}

	/* Slim 44px single-row command bar */
	.command-bar {
		flex: none;
		height: 44px;
		display: grid;
		grid-template-columns: 1fr auto 1fr;
		align-items: center;
		gap: var(--space-3);
		padding: 0 var(--space-4);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface);
	}

	.bar-left {
		display: flex;
		align-items: center;
		gap: var(--space-2);
		min-width: 0;
	}

	.bar-center {
		display: flex;
		justify-content: center;
	}

	.bar-right {
		display: flex;
		align-items: center;
		justify-content: flex-end;
		gap: var(--space-2);
		min-width: 0;
	}

	.title-btn {
		display: inline-flex;
		align-items: center;
		max-width: 18rem;
		padding: 3px 7px;
		border: 1px solid transparent;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text);
		font-family: var(--font-body);
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
		cursor: text;
		text-align: left;
	}

	.title-btn:hover {
		border-color: var(--color-border-subtle);
		background: var(--color-surface-sunken);
	}

	.doc-title {
		overflow: hidden;
		text-overflow: ellipsis;
		white-space: nowrap;
	}

	.title-input {
		width: 14rem;
		padding: 2px 7px;
		border: 1px solid var(--color-brand);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: var(--font-body);
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
	}

	.save-dot {
		font-family: var(--font-body);
		font-size: 0.72rem;
		color: var(--color-text-subtle);
		white-space: nowrap;
	}

	.save-dot.saved {
		color: var(--color-text-subtle);
	}

	.mode-pill {
		display: inline-flex;
		padding: 2px;
		border: 1px solid var(--color-border-subtle);
		border-radius: 999px;
		background: var(--color-surface-sunken);
		gap: 2px;
	}

	.mode-pill button {
		padding: 3px 12px;
		border: none;
		border-radius: 999px;
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		font-weight: var(--weight-medium, 500);
		cursor: pointer;
		transition: background 120ms ease, color 120ms ease;
	}

	.mode-pill button:hover {
		color: var(--color-text);
	}

	.mode-pill button.active {
		background: var(--color-surface);
		color: var(--color-text);
		font-weight: var(--weight-bold);
		box-shadow: 0 1px 2px rgba(0, 0, 0, 0.08);
	}

	.verify-pill {
		padding: 3px 10px;
		border: 1px solid var(--color-border-subtle);
		border-radius: 999px;
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.74rem;
		font-weight: var(--weight-bold);
		cursor: pointer;
		white-space: nowrap;
	}

	.verify-pill.kind-ok {
		border-color: color-mix(in srgb, var(--color-success) 35%, transparent);
		background: var(--color-success-soft);
		color: var(--color-success);
	}

	.verify-pill.kind-partial {
		border-color: color-mix(in srgb, var(--color-warning) 35%, transparent);
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	.verify-pill.kind-error {
		border-color: color-mix(in srgb, var(--color-error) 35%, transparent);
		background: var(--color-error-soft);
		color: var(--color-error);
	}

	.icon-btn {
		display: inline-flex;
		align-items: center;
		gap: 5px;
		padding: 4px 9px;
		border: 1px solid transparent;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		font-weight: var(--weight-medium, 500);
		cursor: pointer;
		white-space: nowrap;
	}

	.icon-btn:hover {
		background: var(--color-surface-sunken);
		color: var(--color-text);
	}

	.icon-btn.active {
		border-color: color-mix(in srgb, var(--color-brand) 40%, transparent);
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}

	.menu-trigger {
		font-size: 1rem;
		padding: 2px 8px;
		line-height: 1;
	}

	.badge-count,
	.tab-badge {
		padding: 0 5px;
		border-radius: 999px;
		background: var(--color-error);
		color: var(--color-on-status, #fff);
		font-size: 0.66rem;
		font-weight: var(--weight-bold);
		line-height: 1.4;
	}

	.doc-menu-wrap {
		position: relative;
	}

	.doc-menu {
		position: absolute;
		top: calc(100% + 6px);
		right: 0;
		z-index: 200;
		width: 15.5rem;
		padding: 5px;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
		background: var(--color-surface);
		box-shadow: var(--shadow-popover, 0 8px 24px rgba(0, 0, 0, 0.16));
		display: flex;
		flex-direction: column;
		gap: 2px;
	}

	.doc-menu button {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		width: 100%;
		padding: 6px 8px;
		border: none;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		text-align: left;
		cursor: pointer;
	}

	.doc-menu button:hover:not(:disabled) {
		background: var(--color-surface-sunken);
	}

	.doc-menu button:disabled {
		opacity: 0.45;
		cursor: default;
	}

	.doc-menu button.selected {
		color: var(--color-brand);
		font-weight: var(--weight-bold);
	}

	.doc-menu kbd,
	.palette-item kbd {
		padding: 1px 5px;
		border: 1px solid var(--color-border-subtle);
		border-radius: 3px;
		background: var(--color-surface-sunken);
		color: var(--color-text-subtle);
		font-family: var(--font-body);
		font-size: 0.66rem;
	}

	.menu-sep {
		height: 1px;
		margin: 4px 2px;
		background: var(--color-border-subtle);
	}

	.menu-label {
		padding: 4px 8px 2px;
		font-size: 0.68rem;
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		letter-spacing: 0.04em;
		color: var(--color-text-subtle);
	}

	.status-strip {
		flex: none;
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		padding: 4px var(--space-4);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
		font-size: var(--text-xs);
	}

	.file-banner {
		color: var(--color-text-muted);
	}

	.conflict-banner {
		display: inline-flex;
		align-items: center;
		gap: var(--space-2);
		padding: 2px 8px;
		border-radius: var(--radius-sm);
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	.dismiss-btn {
		border: none;
		background: transparent;
		color: inherit;
		cursor: pointer;
		font-size: 0.9rem;
		line-height: 1;
	}

	.workspace {
		flex: 1 1 auto;
		min-height: 0;
		display: grid;
		grid-template-columns: var(--workspace-columns);
		gap: 0;
	}

	.drawer-pane {
		display: flex;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		background: var(--color-surface);
		overflow: hidden;
	}

	.explorer-pane {
		border-right: 1px solid var(--color-border-subtle);
	}

	.inspector-drawer {
		border-left: 1px solid var(--color-border-subtle);
	}

	.inspector-tabs {
		flex: none;
		display: flex;
		align-items: center;
		gap: 2px;
		padding: 6px var(--space-2) 0;
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
	}

	.inspector-tabs button {
		display: inline-flex;
		align-items: center;
		gap: 5px;
		padding: 6px 10px;
		border: none;
		border-bottom: 2px solid transparent;
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		font-weight: var(--weight-medium, 500);
		cursor: pointer;
	}

	.inspector-tabs button:hover {
		color: var(--color-text);
	}

	.inspector-tabs button.active {
		border-bottom-color: var(--color-brand);
		color: var(--color-text);
		font-weight: var(--weight-bold);
	}

	.inspector-body {
		flex: 1 1 auto;
		min-height: 0;
		display: flex;
		flex-direction: column;
		overflow: hidden;
	}

	.diagnostics-scroll,
	.provenance-scroll {
		flex: 1 1 auto;
		min-height: 0;
		overflow-y: auto;
		padding: var(--space-3);
	}

	.provenance-empty {
		margin: 0;
		color: var(--color-text-subtle);
		font-size: var(--text-xs);
	}

	.provenance-list {
		margin: 0;
		padding: 0;
		list-style: none;
		display: flex;
		flex-direction: column;
		gap: var(--space-2);
	}

	.provenance-row {
		width: 100%;
		padding: 8px 10px;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		text-align: left;
		cursor: pointer;
	}

	.provenance-row:hover {
		border-color: var(--color-brand);
		background: var(--color-surface-sunken);
	}

	.prov-top {
		display: flex;
		align-items: center;
		gap: 6px;
		margin-bottom: 4px;
		font-size: 0.7rem;
	}

	.prov-kind {
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		color: var(--color-text-muted);
	}

	.prov-status {
		padding: 0 5px;
		border-radius: 999px;
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
	}

	.prov-status.status-verified {
		background: var(--color-success-soft);
		color: var(--color-success);
	}

	.prov-status.status-stale,
	.prov-status.status-unverified_reword {
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	.prov-status.status-disputed,
	.prov-status.status-error {
		background: var(--color-error-soft);
		color: var(--color-error);
	}

	.prov-lines {
		margin-left: auto;
		font-family: var(--font-mono);
		color: var(--color-text-subtle);
	}

	.prov-text {
		font-size: var(--text-xs);
		color: var(--color-text);
		overflow: hidden;
		text-overflow: ellipsis;
		white-space: nowrap;
	}

	.main-area {
		min-width: 0;
		min-height: 0;
		display: grid;
		grid-template-rows: minmax(0, 1fr);
		grid-template-columns: var(--main-columns);
		gap: 0;
	}

	.main-area.mode-both {
		padding: var(--space-2);
		gap: 0;
	}

	.editor-pane {
		display: flex;
		min-width: 0;
		min-height: 0;
	}

	.editor-pane.hidden {
		position: absolute;
		width: 1px;
		height: 1px;
		overflow: hidden;
		opacity: 0;
		pointer-events: none;
	}

	.proof-pane {
		display: flex;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		overflow: hidden;
	}

	.proof-pane.calm-page {
		background: var(--color-page);
	}

	.proof-pane.panel {
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
		background: var(--color-surface);
	}

	/* Command Palette */
	.palette-backdrop {
		position: fixed;
		inset: 0;
		z-index: 1000;
		background: rgba(15, 16, 20, 0.42);
		display: flex;
		align-items: flex-start;
		justify-content: center;
		padding-top: min(14vh, 7rem);
	}

	.palette-modal {
		width: min(34rem, calc(100vw - 2rem));
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-lg, 10px);
		background: var(--color-surface);
		box-shadow: 0 20px 50px rgba(0, 0, 0, 0.28);
		overflow: hidden;
	}

	.palette-input {
		width: 100%;
		padding: 12px 14px;
		border: none;
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: var(--font-body);
		font-size: var(--text-sm);
		outline: none;
	}

	.palette-list {
		margin: 0;
		padding: 6px;
		list-style: none;
		max-height: 22rem;
		overflow-y: auto;
	}

	.palette-empty {
		padding: 12px;
		text-align: center;
		color: var(--color-text-subtle);
		font-size: var(--text-xs);
	}

	.palette-item {
		width: 100%;
		display: flex;
		align-items: center;
		gap: var(--space-2);
		padding: 8px 10px;
		border: none;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		text-align: left;
		cursor: pointer;
	}

	.palette-item.active {
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}

	.palette-cat {
		flex: none;
		min-width: 4.5rem;
		font-size: 0.68rem;
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		color: var(--color-text-subtle);
	}

	.palette-label {
		flex: 1 1 auto;
		min-width: 0;
		overflow: hidden;
		text-overflow: ellipsis;
		white-space: nowrap;
	}

	.sr-only {
		position: absolute;
		width: 1px;
		height: 1px;
		padding: 0;
		overflow: hidden;
		clip-path: inset(50%);
		white-space: nowrap;
	}

	@media (max-width: 900px) {
		.command-bar {
			grid-template-columns: auto 1fr auto;
			padding: 0 var(--space-2);
		}
		.title-btn {
			max-width: 8rem;
		}
		.workspace {
			grid-template-columns: 1fr;
		}
		.main-area.mode-both {
			grid-template-columns: 1fr;
		}
	}
</style>
