<script lang="ts">
	import { onDestroy, onMount, untrack, type Snippet } from 'svelte';
	import { SvelteMap } from 'svelte/reactivity';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import EnglishEditor from '$lib/components/EnglishEditor.svelte';
	import LeanResults from '$lib/components/LeanResults.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import StillToShow from '$lib/components/StillToShow.svelte';
	import ResizeHandle from '$lib/components/ResizeHandle.svelte';
	import { computeDocumentStatus, uncheckedNotes } from '$lib/document/status';
	import {
		anyAuthoredStep,
		findStepNode,
		flattenAuthoredSteps,
		getDeclBlocks,
		projectView,
		serializeBlocks,
		setStepExpansionDetails,
		toggleDetailExpanded,
		toggleStepExpanded,
		type StepNode,
		type ViewChange
	} from '$lib/document/hybridDocument';
	import {
		createEditorState,
		inspectionDeferRemainingMs,
		reduceEditorState,
		type EditAuthorView,
		type EditorEvent,
		type EditorState
	} from '$lib/editor/editorState';
	import { stepDetail, withStepDetail, type StepDetail } from '$lib/document/stepDetail';
	import {
		createDrafts,
		fileNameOf,
		keepDraft,
		readText,
		titleOf,
		writeText,
		type Draft,
		type Drafts,
		type OpenDocument
	} from '$lib/editor/drafts';
	import { createLeanViewCheck } from '$lib/editor/leanViewCheck';
	import { createGoalTracker } from '$lib/editor/goalTracker';
	import { createPause } from '$lib/editor/pause';
	import { createShownTexts } from '$lib/editor/viewText';
	import { outlinesOf } from '$lib/editor/outline';
	import { buildPreviewMeta, type LivePreviewMeta } from '$lib/editor/livePreview';
	import {
		getPlatform,
		type Command,
		type DraftProblem,
		type OpenedFile
	} from '$lib/platform/platform';
	import { isDisconnected, reasonIn, STOPPED } from '$lib/document/leanStatus';
	import type {
		AtomInfo,
		Diagnostic,
		DocumentInspection,
		GoalAtResult,
		LeanViewStatus,
		RpcSpan,
		Suggestion
	} from '$lib/lean/client';

	const SAMPLES: Record<string, { label: string; code: string }> = {
		'english-intersection': {
			label: 'English: subset property of intersection',
			code: `import Distill
open Distill Distill.English

distill theorem subset property of intersection
  Let A, B, and C be sets.
  Suppose that C ⊆ A and C ⊆ B.
  Then C ⊆ A ∩ B.
proof
  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.
`
		},
		'lean-subset-inter': {
			label: 'Lean: subset_inter',
			code: `import Distill
open Distill

@[distill_name subset property of intersection]
theorem subset_inter {α : Type _} {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) :
    C ⊆ A ∩ B := by
  intro x hx
  have hA : x ∈ A := hCA x hx
  have hB : x ∈ B := hCB x hx
  exact ⟨hA, hB⟩
`
		},
		'term-proof': {
			label: 'Lean: term-mode proof',
			code: `import Distill
open Distill

theorem inter_comm_subset {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A :=
  fun _ hx => ⟨hx.2, hx.1⟩

theorem add_zero_eq (n : Nat) : n + 0 = n := rfl
`
		},
		'syntax-guide-examples': {
			label: 'Guide: supported proof constructions',
			code: `import Distill
open Distill Distill.Set Distill.English

-- 1. Introductions, justified claims, & extensionality
distill theorem intersection commutativity
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  We show both inclusions.
  (⇒) Let x ∈ A ∩ B. Clearly, x ∈ A and x ∈ B, whence x ∈ B ∩ A (by the definition of intersection).
  Conversely, let x ∈ B ∩ A. Immediately, x ∈ B and x ∈ A, which means x ∈ A ∩ B.

-- 2. Intermediate local claim & applying it
distill theorem intersection symmetry
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  Observe that for any sets X and Y, X ∩ Y ⊆ Y ∩ X : let x ∈ X ∩ Y; then x ∈ X and x ∈ Y, so x ∈ Y ∩ X.
  Applying this inclusion to (A, B) gives A ∩ B ⊆ B ∩ A.
  Applying this inclusion to (B, A) gives B ∩ A ⊆ A ∩ B.
  By extensionality, A ∩ B = B ∩ A.

-- 3. Lean → English supported tactics (intro, have, exact, apply, ext)
theorem subset_inter_example {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A := by
  intro x hx
  have hA : x ∈ A := hx.left
  have hB : x ∈ B := hx.right
  exact ⟨hB, hA⟩
`
		},
		blank: {
			label: 'Blank document',
			code: `import Distill
open Distill Distill.English

-- Start a proof with:
-- distill theorem <title>
--   Let A and B be sets.
--   Suppose that ...
--   Then ...
-- proof
--   ...

`
		}
	};

	/** Drafts belong to the account that is signed in, if any. */
	let {
		account = null,
		barStart,
		barEnd
	}: {
		account?: string | null;
		/** What a page without a bar of its own puts first in this one, such as the logo. */
		barStart?: Snippet;
		/** The same for the end of the bar. */
		barEnd?: Snippet;
	} = $props();
	const platform = getPlatform();

	const initialSampleKey = 'english-intersection';

	// Default to fullscreen Obsidian-style Document view (Proof context hidden with hairline)
	let viewMode = $state<'document' | 'split' | 'code'>('document');
	let showContext = $state(false);
	let showGuide = $state(false);
	let syncScroll = $state(true);

	// Single source of truth: explicit editor state machine
	let editor = $state.raw<EditorState>(createEditorState(SAMPLES[initialSampleKey].code));
	function dispatch(event: EditorEvent) {
		editor = reduceEditorState(editor, event);
	}
	const drafts: Drafts = $derived(
		createDrafts(platform.drafts, platform.openDraft, account ?? 'guest')
	);
	let recentDrafts = $state<Draft[]>([]);
	/** What a draft said when it was written, and what is known of it later. */
	let problemNow = $state<DraftProblem | undefined>();
	let problemLater = $state<DraftProblem | undefined>();
	const draftProblem = $derived(problemNow ?? problemLater);
	onMount(() => platform.onDraftProblem?.((problem) => (problemLater = problem)));
	let restored = $state<Draft | null>(null);
	/** What another tab made of the open document. `isSeparate`: this tab has gone on, so there are two. */
	let elsewhere = $state<{ draft: Draft; isSeparate: boolean } | null>(null);
	let draftToDelete = $state('');
	let showFileMenu = $state(false);
	let draftTimer: ReturnType<typeof setTimeout> | undefined;

	/** What is open, by the name that undo knows it by. */
	const opened = new SvelteMap<string, OpenDocument>();
	const openDocument = $derived(
		opened.get(editor.openId) ?? { draftId: '', saved: SAMPLES[initialSampleKey].code }
	);

	/** Whether documents stay with their files here. */
	const isKept = platform.files.kept !== undefined;
	const isInFile = $derived(isKept && openDocument.fileName !== undefined);

	const history = $derived(editor.history);
	const hybrid = $derived(editor.history.present);
	const declBlocks = $derived(getDeclBlocks(hybrid));
	const hybridSource = $derived(serializeBlocks(hybrid));
	const englishProj = $derived(projectView(hybrid, 'english'));
	const leanProj = $derived(projectView(hybrid, 'lean'));

	const leanStatus = $derived(editor.leanStatus);
	const leanDiagnostics = $derived(editor.diagnostics);
	let leanViewStatus = $state<LeanViewStatus>('idle');
	let leanViewDiagnostics = $state<Diagnostic[]>([]);
	let leanViewInspection = $state.raw<DocumentInspection | null>(null);
	const inspection = $derived(editor.inspection);
	let goalAt = $state<GoalAtResult | null>(null);
	let goalLoading = $state(false);
	let cursorPos = $state<{ line: number; character: number }>({ line: 0, character: 0 });
	/** The same place, as the view that the cursor is in counts its lines. */
	let cursorView = $state<{ line: number; character: number }>({ line: 0, character: 0 });
	let hoveredHybridLine = $state<number | null>(null);

	let leanEditor = $state<LeanEditor>();
	let englishEditor = $state<EnglishEditor>();

	// Resizable pane widths (matching LevelLayout)
	let workspaceWidth = $state(0);
	let splitLeftWidth = $state<number>();
	let contextWidth = $state<number>();
	let splitStart = { left: 0, total: 0 };
	let ctxStart = { right: 0, total: 0 };
	let leftPaneEl = $state<HTMLDivElement>();
	let contextPaneEl = $state<HTMLElement>();

	/** Whether Lean may see the document. A document from a file can contain programs. */
	let isHeld = $state(false);
	/** Nobody knows whether something holds programs back. */
	let isUncertain = $state(false);
	let isHeldForPaste = $state(false);
	onMount(() =>
		platform.guard?.subscribe((state) => {
			isHeld = state.isHeld;
			isUncertain = state.protection === 'unknown';
			isHeldForPaste = state.isPasted === true;
		})
	);
	/** Lean has not answered for a while. */
	let isSlow = $state(false);

	const lastEditAt = $derived(editor.lastEditAt);
	const statusSummary = $derived(
		computeDocumentStatus({
			leanDiagnostics,
			leanViewDiagnostics,
			leanStatus,
			leanViewStatus,
			structuredFromLean: hybrid.structuredFromLean,
			inspection,
			inspectionIsCurrent: editor.inspectedVersion >= editor.docVersion,
			leanViewInspection,
			hybridSource,
			lastEditAt
		})
	);
	const docHasErrors = $derived(statusSummary.docHasErrors);
	const awaitingInitialInspection = $derived(
		statusSummary.awaitingInitialInspection && !isHeld && !isSlow
	);
	const docStatus = $derived(statusSummary.docStatus);
	const errorCount = $derived(statusSummary.errorCount);
	const hasErrors = $derived(statusSummary.hasErrors && !isHeld);
	const toolbarStatus = $derived(isHeld ? 'Not checked' : statusSummary.toolbarStatus);

	// Build always-on preview metadata (per-step fold buttons and hover) for Distill view
	const previewMeta = $derived.by((): LivePreviewMeta =>
		buildPreviewMeta(
			hybrid,
			englishProj,
			handleToggleExpand,
			handleToggleDetailExpand,
			handleResolveAtom
		)
	);

	// Bidirectional hover (or cursor in Split mode) highlight spans
	const activeHighlightLine = $derived(
		hoveredHybridLine !== null ? hoveredHybridLine : viewMode === 'split' ? cursorPos.line : null
	);
	const highlightedEnglishLines = $derived(
		activeHighlightLine !== null
			? (englishProj.hybridToViewLines.get(activeHighlightLine) ?? [])
			: []
	);
	const highlightedLeanSpans = $derived.by((): RpcSpan[] => {
		if (activeHighlightLine === null) return [];
		const vLines = leanProj.hybridToViewLines.get(activeHighlightLine) ?? [];
		return vLines.map((ln) => ({
			startLine: ln,
			startChar: 0,
			endLine: ln,
			endChar: (leanProj.lines[ln] ?? '').length
		}));
	});

	const goalTracker = createGoalTracker({
		ask: (place) =>
			leanEditor?.goalAt(place.line, place.character) ?? Promise.resolve<GoalAtResult | null>(null),
		version: () => editor.docVersion,
		onchange: ({ goal, loading }) => {
			// The place is said as the view that the cursor is in counts it.
			goalAt = goal && { ...goal, line: cursorView.line, character: cursorView.character };
			goalLoading = loading;
		}
	});

	/** Lean has said nothing final for a while. A document can keep it busy for ever, or end it without a word. */
	const isWaiting = $derived(!isHeld && /^(Connecting|Checking)/.test(leanStatus));
	$effect(() => {
		void editor.editSeq;
		isSlow = false;
		if (!isWaiting) return;
		const timer = setTimeout(() => (isSlow = true), 10_000);
		return () => clearTimeout(timer);
	});

	function startLeanAgain() {
		leanViewCheck.reset();
		sayWhatIsShown();
		const version = leanEditor?.restart(editor.lastSentSource);
		dispatch({ type: 'sourceSentToLean', version });
		goalTracker.edited();
	}

	/** What is left to show comes up when the author pauses. Closing it keeps it away until the page is loaded again. */
	let isPausing = $state(false);
	let isStillToShowClosed = $state(false);
	const pause = createPause({ onchange: (now) => (isPausing = now) });
	const goalsLeft = $derived(goalAt?.found && !goalLoading ? goalAt.goalsAfter : []);

	/** Says whose text goes to Lean next. This comes before every text that is another document's. */
	function sayWhatIsShown() {
		platform.guard?.show(openDocument.draftId, openDocument.isOwn === true);
	}

	function syncToLean(src: string) {
		sayWhatIsShown();
		const v = leanEditor?.sendToLean(src);
		dispatch({ type: 'sourceSentToLean', version: v });
		goalTracker.edited();
	}

	/** What was last copied here, and what was last pasted or dropped, wherever it came from. */
	let copied = { text: '', id: '' };
	let pasted = '';
	const textIn = (data: DataTransfer | null) =>
		(data?.getData('text/plain') ?? '').replaceAll('\r\n', '\n');
	function rememberCopy(data: DataTransfer | null) {
		copied = { text: textIn(data), id: openDocument.draftId };
	}

	function pushHybridAndSync(
		nextDoc: typeof hybrid,
		view: EditAuthorView,
		{ isPasted = false }: ViewChange
	) {
		clearTimeout(deferredInspectTimer);
		const prevSeq = editor.editSeq;
		const before = hybridSource;
		dispatch({ type: 'userEdited', view, nextDoc, now: Date.now() });
		if (isPasted)
			platform.guard?.pasted(
				openDocument.draftId,
				pasted && pasted === copied.text ? copied.id : undefined,
				before,
				serializeBlocks(editor.history.present)
			);
		if (editor.editSeq !== prevSeq) syncToLean(editor.lastSentSource);
		pause.edited();
	}

	// What each view can be showing: a new translation waits while the author types.
	const englishTexts = createShownTexts();
	const leanTexts = createShownTexts();
	$effect.pre(() => {
		englishTexts.remember(hybrid, englishProj, hybridSource);
		leanTexts.remember(hybrid, leanProj, hybridSource);
	});

	function handleEnglishUserEdit(_nextEnglishText: string, change: ViewChange) {
		const next = englishTexts.edit(change, hybridSource);
		if (next) pushHybridAndSync(next, 'english', change);
		else englishEditor?.setDisplayedCode(englishProj.text);
	}

	function handleLeanUserEdit(_nextLeanText: string, change: ViewChange) {
		const next = leanTexts.edit(change, hybridSource);
		if (next) pushHybridAndSync(next, 'lean', change);
		else leanEditor?.setDisplayedCode(leanProj.text);
	}

	function handleUndo() {
		const prevSeq = editor.editSeq;
		dispatch({ type: 'undo' });
		if (editor.editSeq === prevSeq) return;
		englishEditor?.setDisplayedCode(projectView(editor.history.present, 'english').text);
		syncToLean(editor.lastSentSource);
	}

	function handleRedo() {
		const prevSeq = editor.editSeq;
		dispatch({ type: 'redo' });
		if (editor.editSeq === prevSeq) return;
		englishEditor?.setDisplayedCode(projectView(editor.history.present, 'english').text);
		syncToLean(editor.lastSentSource);
	}

	function mapExpandedStepsToDetails(
		steps: import('$lib/lean/client').InteractiveStep[],
		prefix: string
	): StepNode[] {
		return steps.map((s, idx) => ({
			id: s.id || `${prefix}_exp_${idx}`,
			origin: 'generated',
			kind: s.kind,
			language: 'english',
			status: 'verified',
			rawLines: [],
			indent: '  ',
			nestingDepth: 1,
			englishLines: [(s.englishSource ?? '').trim() || s.leanSource || ''],
			leanLines: s.leanSource ? [s.leanSource] : null,
			children: [],
			hasExpansion: Boolean(s.hasExpansion),
			expanded: false,
			richText: s.text
		}));
	}

	/** Whether the text is still the same, for an answer that Lean gives later. */
	function sameText(): () => boolean {
		const asked = editor.editSeq;
		return () => editor.editSeq === asked;
	}

	function handleToggleExpand(stepId: string, line = 0) {
		let targetDeclName = '';
		let targetStep: StepNode | undefined;
		for (const d of getDeclBlocks(history.present)) {
			const found = findStepNode(d.steps, stepId);
			if (found) {
				targetDeclName = d.declName;
				targetStep = found;
				break;
			}
		}
		if (
			targetStep &&
			!targetStep.expanded &&
			targetStep.hasExpansion &&
			targetStep.children.length === 0 &&
			targetStep.leanStepId &&
			leanEditor
		) {
			const declName = targetDeclName;
			const leanStepId = targetStep.leanStepId;
			const isStillThis = sameText();
			void leanEditor.expandStep(declName, leanStepId).then((expandedSteps) => {
				if (isStillThis() && expandedSteps.length > 0) {
					dispatch({
						type: 'docMutatedLocally',
						nextDoc: setStepExpansionDetails(
							editor.history.present,
							stepId,
							mapExpandedStepsToDetails(expandedSteps, stepId)
						)
					});
				}
			});
		}
		const nextPresent = toggleStepExpanded(editor.history.present, stepId, line);
		dispatch({ type: 'docMutatedLocally', nextDoc: nextPresent });
		englishEditor?.setDisplayedCode(projectView(nextPresent, 'english').text);
	}

	function handleToggleDetailExpand(stepId: string, detailId: string) {
		let targetDeclName = '';
		let targetDet: StepNode | undefined;
		for (const d of getDeclBlocks(history.present)) {
			const st = findStepNode(d.steps, stepId);
			if (st) {
				targetDeclName = d.declName;
				targetDet = findStepNode(st.children, detailId);
				break;
			}
		}
		if (
			targetDet &&
			!targetDet.expanded &&
			targetDet.hasExpansion &&
			targetDet.children.length === 0 &&
			leanEditor
		) {
			const declName = targetDeclName;
			const isStillThis = sameText();
			void leanEditor.expandStep(declName, detailId).then((expandedSteps) => {
				if (isStillThis() && expandedSteps.length > 0) {
					dispatch({
						type: 'docMutatedLocally',
						nextDoc: setStepExpansionDetails(
							editor.history.present,
							stepId,
							mapExpandedStepsToDetails(expandedSteps, detailId),
							detailId
						)
					});
				}
			});
		}
		const nextPresent = toggleDetailExpanded(editor.history.present, stepId, detailId);
		dispatch({ type: 'docMutatedLocally', nextDoc: nextPresent });
		englishEditor?.setDisplayedCode(projectView(nextPresent, 'english').text);
	}

	async function handleResolveAtom(atom: AtomInfo): Promise<AtomInfo | null> {
		if (!leanEditor || !atom.leanName) return null;
		return leanEditor.resolveAtom(atom.kind, atom.leanName, atom.title);
	}

	/** What Lean suggests for a problem, for the lines that Document view shows as they are written. */
	async function suggestionsFor(diagnostic: Diagnostic): Promise<Suggestion[]> {
		if (!leanEditor || !diagnostic.sourceRange) return [];
		const isStillThis = sameText();
		const suggestions = await leanEditor.suggestionsFor(diagnostic.sourceRange);
		if (!isStillThis()) return [];
		const source = editor.lastSentSource.split('\n');
		return suggestions.flatMap((s) => {
			const first = englishProj.hybridToViewLines.get(s.range.start.line)?.[0];
			if (first === undefined) return [];
			const count = s.range.end.line - s.range.start.line;
			for (let i = 0; i <= count; i++)
				if (englishProj.lines[first + i] !== source[s.range.start.line + i]) return [];
			const toView = (p: Suggestion['range']['start']) => ({
				...p,
				line: p.line - s.range.start.line + first
			});
			return [{ ...s, range: { start: toView(s.range.start), end: toView(s.range.end) } }];
		});
	}

	function findNearestMappedViewLine(
		map: Map<number, number[]>,
		hLine: number
	): number | undefined {
		const exact = map.get(hLine)?.[0];
		if (exact !== undefined) return exact;
		for (let d = 1; d <= 12; d++) {
			const below = map.get(hLine + d)?.[0];
			if (below !== undefined) return below;
			const above = map.get(hLine - d)?.[0];
			if (above !== undefined) return above;
		}
		return undefined;
	}

	function handleEnglishScrollLine(viewLine: number) {
		if (!syncScroll || viewMode !== 'split' || !leanEditor) return;
		const hLine = englishProj.viewToHybridLine[viewLine];
		if (hLine === undefined) return;
		const target = findNearestMappedViewLine(leanProj.hybridToViewLines, hLine);
		if (target !== undefined) leanEditor.scrollToLine(target);
	}

	function handleLeanScrollLine(viewLine: number) {
		if (!syncScroll || viewMode !== 'split' || !englishEditor) return;
		const hLine = leanProj.viewToHybridLine[viewLine];
		if (hLine === undefined) return;
		const target = findNearestMappedViewLine(englishProj.hybridToViewLines, hLine);
		if (target !== undefined) englishEditor.scrollToLine(target);
	}

	let deferredInspectTimer: ReturnType<typeof setTimeout> | undefined;

	function handleInspection(nextInspection: DocumentInspection | null, version?: number) {
		clearTimeout(deferredInspectTimer);
		const deferMs = inspectionDeferRemainingMs(editor, Date.now());
		if (deferMs > 0) {
			deferredInspectTimer = setTimeout(() => handleInspection(nextInspection, version), deferMs);
			return;
		}
		const prevEditor = editor;
		dispatch({ type: 'inspectionArrived', inspection: nextInspection, version });
		if (editor !== prevEditor) {
			goalTracker.refresh();
		}
	}

	function handleDiagnostics(diags: Diagnostic[]) {
		dispatch({ type: 'diagnosticsArrived', diagnostics: diags });
	}

	function handleEnglishCursor(pos: { line: number; character: number }) {
		const hybridLine = englishProj.viewToHybridLine[pos.line] ?? pos.line;
		cursorPos = { line: hybridLine, character: pos.character };
		cursorView = pos;
		goalTracker.moved(cursorPos);
	}

	function handleLeanCursor(pos: { line: number; character: number }) {
		const hybridLine = leanProj.viewToHybridLine[pos.line] ?? pos.line;
		cursorPos = { line: hybridLine, character: pos.character };
		cursorView = pos;
		goalTracker.moved(cursorPos);
	}

	function handleHoverEnglishLine(viewLine: number | null) {
		hoveredHybridLine = viewLine === null ? null : (englishProj.viewToHybridLine[viewLine] ?? null);
	}

	function handleHoverLeanLine(viewLine: number | null) {
		hoveredHybridLine = viewLine === null ? null : (leanProj.viewToHybridLine[viewLine] ?? null);
	}

	/** The sample that is open as it is, if any. */
	const selectedSample = $derived(
		(!isInFile &&
			Object.entries(SAMPLES).find(([, sample]) => sample.code === hybridSource)?.[0]) ||
			'custom'
	);
	const isEdited = $derived(isInFile && hybridSource !== openDocument.saved);
	/** What to call a document that is no sample. */
	const documentName = $derived(
		isKept ? (openDocument.fileName ?? titleOf(hybridSource)) : 'Custom document'
	);
	/** The text as it is written to a file. */
	const fileText = () => writeText(hybridSource, openDocument.crlf, openDocument.details);

	/** Keep what the author has now, or forget the draft of a document that is as it was opened. */
	function saveDraft() {
		clearTimeout(draftTimer);
		draftTimer = undefined;
		if (!opened.has(editor.openId)) return;
		const kept = keepDraft(drafts, openDocument, serializeBlocks(editor.history.present), {
			isSample: selectedSample !== 'custom'
		});
		problemNow = kept.problem;
		if (kept.document !== openDocument) opened.set(editor.openId, kept.document);
		if (kept.other) elsewhere = { draft: kept.other, isSeparate: true };
	}

	$effect(() => {
		void hybridSource;
		untrack(() => {
			clearTimeout(draftTimer);
			draftTimer = setTimeout(saveDraft, 400);
		});
	});

	/** Another tab wrote a newer version of what is open here. */
	function handleStorage(event: StorageEvent) {
		const draft = drafts.written(event);
		if (draft?.id !== openDocument.draftId || draft.revision === openDocument.known?.revision)
			return;
		// Both tabs wrote at the same moment, and this version is the one that gets a draft of its own.
		const { known, draftId } = openDocument;
		if (known && drafts.hasToGo(draftId, known.revision)) return saveDraft();
		elsewhere = { draft, isSeparate: false };
	}

	/** Open another document. The one that was open stays a draft, and undo goes back to it, too. */
	function openSource(source: string, from: Omit<Partial<Draft>, 'source'> = {}) {
		saveDraft();
		clearTimeout(deferredInspectTimer);
		// A draft that was open before is the same document for undo.
		const before = [...opened].find(([, d]) => d.draftId === from.id)?.[0];
		const id = before ?? crypto.randomUUID();
		opened.set(id, {
			draftId: from.id ?? crypto.randomUUID(),
			fileName: from.fileName,
			crlf: from.crlf,
			details: from.details,
			isOwn: from.id === undefined,
			// Whatever stays with its file is there the next time, too.
			isDownloaded: isKept && from.fileName !== undefined,
			// A draft is in no file yet, so it stays one.
			saved: from.revision === undefined ? source : '',
			known: from.revision === undefined ? undefined : { revision: from.revision, source },
			versionOf: from.versionOf
		});
		if (from.revision === undefined) drafts.close();
		else drafts.open(opened.get(id)!.draftId, from.revision);
		restored = null;
		elsewhere = null;
		isChangedOutside = isMissing = false;
		ownChanges = undefined;
		showFileMenu = false;
		leanViewCheck.reset();
		hoveredHybridLine = null;
		dispatch({ type: 'sourceLoaded', source, openId: id });
		syncToLean(editor.lastSentSource);
	}

	const detail = $derived(stepDetail(hybridSource));

	/** The same document with another setting, which can be undone. */
	function setDetail(next: StepDetail) {
		clearTimeout(deferredInspectTimer);
		showFileMenu = false;
		const source = withStepDetail(hybridSource, next);
		if (source === hybridSource) return;
		dispatch({ type: 'sourceLoaded', source });
		syncToLean(editor.lastSentSource);
	}

	function loadSource(source: string) {
		openSource(source);
	}

	/** Open the newest version of a draft. */
	function openDraft(draft: Draft) {
		// What is open here can be another version of it.
		saveDraft();
		const newest = drafts.get(draft.id, draft.revision) ?? draft;
		openSource(newest.source, newest);
		void lookAtFile();
	}

	function deleteDraft(draft: Draft) {
		if (draftToDelete !== draft.revision) {
			draftToDelete = draft.revision;
			return;
		}
		drafts.remove(draft.id, draft.revision);
		draftToDelete = '';
		if (elsewhere?.draft.id === draft.id) elsewhere = null;
		saveDraft();
		listDrafts();
	}

	function listDrafts() {
		recentDrafts = drafts.all().filter(({ id, revision }) => {
			const { draftId, known } = openDocument;
			return id !== draftId || (known !== undefined && revision !== known.revision);
		});
	}

	function openGuideExamples() {
		openSource(SAMPLES['syntax-guide-examples'].code);
		showGuide = false;
	}

	let latestFile = 0;
	let fileProblem = $state('');
	/** Someone tried to change a statement that can only be changed in Lean. */
	let isLockedShown = $state(false);

	/** Do something with a file, and say it if that does not work. */
	async function withFiles(what: () => Promise<void>) {
		fileProblem = '';
		try {
			await what();
		} catch (e) {
			fileProblem = e instanceof Error ? e.message : String(e);
		}
	}

	/** A draft with changes of the author's own to an earlier version of the file that is open. */
	let ownChanges = $state<Draft | undefined>();

	const writtenAs = (draft: Draft) => writeText(draft.source, draft.crlf, draft.details);

	/**
	 * Open what was read from a file. If the author has a draft of it with changes, those are not hidden: the draft opens
	 * if the file is as it was, and is pointed out if it is not. A draft of what is in the file has nothing to add. One that
	 * was in there until another program wrote to it can be the only copy, so it stays.
	 */
	async function openRead(file: OpenedFile, isAsItIs = false) {
		const { source, crlf, details } = readText(file.text);
		saveDraft();
		let newer: { draft: Draft; isFileChanged: boolean } | undefined;
		for (const id of [file.id, ...(file.others ?? [])]) {
			const draft = id === undefined ? undefined : drafts.get(id);
			if (!draft) continue;
			const state = await platform.files.kept?.look(draft.id, writtenAs(draft));
			if (!state) continue;
			if (!state.isSaved) {
				if (!newer || draft.savedAt > newer.draft.savedAt)
					newer = { draft, isFileChanged: state.isChanged };
			} else if (
				!state.isChanged &&
				!state.isMissing &&
				(id === file.id || id !== openDocument.draftId)
			)
				drafts.remove(draft.id);
		}
		if (newer && !newer.isFileChanged && !isAsItIs) {
			openDraft(newer.draft);
			restored = newer.draft;
			return;
		}
		openSource(source, { id: file.id, fileName: file.name, crlf, details });
		ownChanges = newer?.draft;
		// What is kept with its file has a draft from the start, so that it opens again.
		if (isKept) saveDraft();
	}

	const openFile = () =>
		withFiles(async () => {
			const chosen = await platform.files.open();
			if (!chosen) return;
			const number = ++latestFile;
			try {
				const file = await chosen.read();
				// Another file was chosen since.
				if (number === latestFile) await openRead(file);
			} catch (e) {
				if (number === latestFile) throw e;
			}
		});

	/** Save the document as the author wrote it, English and Lean, in its file or in another one. */
	const save = (isElsewhere: boolean) =>
		withFiles(async () => {
			showFileMenu = false;
			const source = hybridSource;
			const id = editor.openId;
			const name = openDocument.fileName ?? fileNameOf(titleOf(source));
			const file = await platform.files.save(
				{ id: openDocument.draftId, name, text: fileText() },
				isElsewhere
			);
			if (!file) return;
			// The file can be lost, so the draft stays as well.
			const now = opened.get(id) ?? openDocument;
			opened.set(id, { ...now, fileName: file.name, saved: source, isDownloaded: true });
			if (id !== editor.openId) return;
			isChangedOutside = isMissing = false;
			ownChanges = undefined;
			saveDraft();
		});

	/** Another program can have written to the file. */
	let isChangedOutside = $state(false);
	let isMissing = $state(false);
	async function lookAtFile() {
		const id = editor.openId;
		const source = hybridSource;
		const state = await platform.files.kept?.look(openDocument.draftId, fileText());
		if (!state || id !== editor.openId) return;
		isChangedOutside = state.isChanged;
		isMissing = state.isMissing;
		if (state.isSaved) opened.set(id, { ...openDocument, saved: source });
		if (state.isSaved && restored?.id === openDocument.draftId) restored = null;
	}
	const reopenFile = () =>
		withFiles(async () => {
			const file = await platform.files.kept?.reopen(openDocument.draftId);
			if (file) await openRead(file, true);
		});

	/** Files that are dropped or pasted. Otherwise their text would go into the document unseen. */
	function takeFiles(event: DragEvent | ClipboardEvent) {
		const data = 'dataTransfer' in event ? event.dataTransfer : event.clipboardData;
		if (!platform.files.kept || !data?.types.includes('Files')) return;
		event.preventDefault();
		event.stopPropagation();
		const [file] = data.files;
		if (event.type === 'dragover' || !file) return;
		void withFiles(async () => {
			const opened = await platform.files.kept?.dropped(file);
			if (opened) await openRead(opened);
		});
	}

	const saveFile = () => save(false);
	const newDocument = () => {
		showFileMenu = false;
		openSource(SAMPLES.blank.code);
	};
	const saveElsewhere = () => save(true);

	/** What Code view shows: only Lean, for other projects. It is not the document, and does not replace it. */
	const exportLean = () =>
		withFiles(async () => {
			showFileMenu = false;
			const name = openDocument.fileName ?? fileNameOf(titleOf(hybridSource));
			await platform.files.export(
				name.replace(/(\.lean)?$/, '-exported.lean'),
				writeText(leanProj.text)
			);
		});

	interface Notice {
		text: string;
		isProblem?: boolean;
		action?: { label: string; run: () => void };
		close?: () => void;
	}

	/** The one thing that the author should know now. */
	const notice = $derived.by((): Notice | undefined => {
		if (fileProblem) return { text: fileProblem, isProblem: true, close: () => (fileProblem = '') };
		const { name } = platform.keeper;
		const isProblem = draftProblem !== undefined;
		if (isLockedShown)
			return {
				text: 'This statement was written in Lean, and Distill cannot turn a change of its English back into the same Lean. Change it in Code view.',
				isProblem,
				close: () => (isLockedShown = false)
			};
		if (draftProblem === 'full')
			return {
				text: `${name} has no more room for drafts, so your last changes are not kept. Delete drafts that you do not need in the File menu, or save the document to a file.`,
				isProblem
			};
		if (draftProblem)
			return {
				text: `${name} cannot keep a draft. Save the document to a file so that it is not lost.`,
				isProblem
			};
		if (isHeld)
			return {
				text: isUncertain
					? 'Distill only shows this document, and does not check it. It could not find out whether it can keep programs in the document away from your files.'
					: `Distill only shows this document, and does not check it. ${
							isHeldForPaste
								? 'Text that was pasted into it can run programs'
								: 'It came from a file, and can run programs'
						}, and Distill cannot keep those away from your files on this computer.`,
				action: { label: 'Check it…', run: () => platform.guard?.allow() }
			};
		if (isChangedOutside)
			return {
				text: `${openDocument.fileName} was changed by another program.${isEdited ? ' Your own version stays a draft.' : ''}`,
				action: { label: 'Open the new version', run: reopenFile },
				close: () => (isChangedOutside = false)
			};
		if (isMissing)
			return {
				text: `${openDocument.fileName} is not where it was. It was moved or deleted. “Save” puts it back there.`,
				action: { label: 'Save as…', run: saveElsewhere },
				close: () => (isMissing = false)
			};
		if (ownChanges) {
			const draft = ownChanges;
			return {
				text: `You have changes of your own to an earlier version of ${openDocument.fileName}.`,
				action: { label: 'Show them', run: () => openDraft(draft) },
				close: () => (ownChanges = undefined)
			};
		}
		if (isSlow && leanStatus.startsWith('Connecting'))
			return {
				text: 'Lean has not started yet. That can take a while on a slow computer, above all the first time.',
				action: { label: 'Try again', run: startLeanAgain }
			};
		if (isSlow)
			return {
				text: 'Lean has not finished with this document yet. Something in it can take very long, or never end.',
				action: { label: 'Stop checking', run: () => leanEditor?.stop() }
			};
		if (leanStatus === STOPPED || isDisconnected(leanStatus))
			return {
				text:
					['Lean is not checking this document', reasonIn(leanStatus)].filter(Boolean).join(': ') +
					'.',
				action: { label: 'Check it again', run: startLeanAgain }
			};
		if (elsewhere) {
			const { draft, isSeparate } = elsewhere;
			return {
				text: isSeparate
					? 'This document was changed in another tab, too. Both versions are kept, and this one is a draft of its own.'
					: 'There is a newer version of this document from another tab.',
				action: { label: 'Show the other version', run: () => openDraft(draft) },
				close: () => (elsewhere = null)
			};
		}
		if (restored)
			return {
				text: `This is your draft from ${new Date(restored.savedAt).toLocaleString()}${
					isInFile && isEdited ? `, with changes that are not in ${openDocument.fileName}` : ''
				}.`,
				action:
					isInFile && isEdited ? { label: 'Open the file as it is', run: reopenFile } : undefined,
				close: () => (restored = null)
			};
		return undefined;
	});

	const commands: Record<Command, () => void> = {
		new: newDocument,
		open: openFile,
		save: saveFile,
		'save-as': saveElsewhere,
		export: exportLean,
		undo: handleUndo,
		redo: handleRedo,
		restart: startLeanAgain
	};
	onMount(() => platform.onCommand?.((command) => commands[command]()));
	onMount(() =>
		platform.onClosing?.(async (what) => {
			if (what === 'save') await save(false);
			saveDraft();
			return {
				draftId: openDocument.draftId,
				isInFile:
					(isInFile && !isEdited && !isMissing && !isChangedOutside) || selectedSample !== 'custom'
			};
		})
	);

	/** Move the menu to the left, and let it scroll, as far as the window is too small for it. */
	function keepInWindow(menu: HTMLElement) {
		const place = () => {
			menu.style.left = '0';
			const { top, right } = menu.getBoundingClientRect();
			menu.style.left = `${Math.min(0, document.documentElement.clientWidth - 16 - right)}px`;
			menu.style.maxHeight = `calc(100dvh - ${Math.max(0, top)}px - 1rem)`;
		};
		place();
		window.addEventListener('resize', place);
		return () => window.removeEventListener('resize', place);
	}

	function toggleFileMenu() {
		saveDraft();
		listDrafts();
		draftToDelete = '';
		showFileMenu = !showFileMenu;
	}

	onMount(() => {
		// The document that is there from the start gets a name for its draft.
		const openId = crypto.randomUUID();
		opened.set(openId, { ...openDocument, draftId: crypto.randomUUID(), isOwn: true });
		editor = { ...editor, openId };
		sayWhatIsShown();
		const last = drafts.reopened();
		// The text of a sample can be in a file, too.
		if (last && (last.source !== hybridSource || (isKept && last.fileName !== undefined))) {
			openSource(last.source, last);
			restored = last;
			const other = last.versionOf ? drafts.get(last.versionOf) : undefined;
			if (other) elsewhere = { draft: other, isSeparate: true };
			void lookAtFile();
		}
		const keep = () => saveDraft();
		window.addEventListener('focus', lookAtFile);
		window.addEventListener('pagehide', keep);
		window.addEventListener('storage', handleStorage);
		document.addEventListener('visibilitychange', keep);
		return () => {
			keep();
			window.removeEventListener('pagehide', keep);
			window.removeEventListener('focus', lookAtFile);
			window.removeEventListener('storage', handleStorage);
			document.removeEventListener('visibilitychange', keep);
		};
	});

	function deduplicateDiagnostics(diags: Diagnostic[]): Diagnostic[] {
		const keyOf = (d: Diagnostic) => `${d.range.start.line}:${d.severity}:${d.message.trim()}`;
		return diags.filter((d, i) => diags.findIndex((e) => keyOf(e) === keyOf(d)) === i);
	}

	const uniqueDiagnostics = $derived(
		deduplicateDiagnostics([
			...leanDiagnostics,
			...uncheckedNotes(statusSummary.unchecked, leanDiagnostics)
		])
	);

	function mapDiagnosticsToView(
		diags: Diagnostic[],
		map: Map<number, number[]>,
		viewLines: string[],
		fullLineSpan: boolean
	): Diagnostic[] {
		const out: Diagnostic[] = [];
		for (const d of diags) {
			const mapped = map.get(d.range.start.line);
			if (!mapped || mapped.length === 0) continue;
			const startLine = mapped[0];
			if (fullLineSpan) {
				const lineText = viewLines[startLine] ?? '';
				const lead = lineText.length - lineText.trimStart().length;
				out.push({
					...d,
					sourceRange: d.range,
					range: {
						start: { line: startLine, character: lead },
						end: {
							line: startLine,
							character: Math.min(lineText.length, Math.max(lead + 1, lineText.trimEnd().length))
						}
					}
				});
			} else {
				const endMapped = Math.max(
					startLine,
					d.range.end ? (map.get(d.range.end.line)?.[0] ?? startLine) : startLine
				);
				out.push({
					...d,
					range: {
						start: { line: startLine, character: d.range.start.character },
						end: d.range.end ? { line: endMapped, character: d.range.end.character } : undefined
					}
				});
			}
		}
		return out;
	}

	const mappedLeanDiagnostics = $derived(
		mapDiagnosticsToView(uniqueDiagnostics, leanProj.hybridToViewLines, leanProj.lines, false)
	);
	const mappedEnglishDiagnostics = $derived(
		mapDiagnosticsToView(uniqueDiagnostics, englishProj.hybridToViewLines, englishProj.lines, true)
	);

	/** The colors of Lean's words, for the lines that Code view shows as they are written. */
	const leanTokens = $derived.by(() => {
		const source = hybridSource.split('\n');
		return (inspection?.semanticTokens ?? []).flatMap((t) => {
			const line = leanProj.hybridToViewLines.get(t.line)?.[0];
			return line !== undefined && leanProj.lines[line] === source[t.line] ? [{ ...t, line }] : [];
		});
	});

	const outlines = $derived(outlinesOf(hybrid, englishProj, mappedEnglishDiagnostics));

	const leanViewCheck = createLeanViewCheck({
		verify: (leanText) => leanEditor?.verifyLeanView(leanText),
		setStatus(status) {
			leanViewStatus = status;
			leanViewInspection = null;
			if (status === 'idle') leanViewDiagnostics = [];
		}
	});

	// Check the Lean of Code view by itself whenever it settles.
	$effect(() => {
		const leanText = leanProj.text;
		const isReady =
			leanEditor !== undefined &&
			hybrid.structuredFromLean &&
			declBlocks.length > 0 &&
			(leanStatus === 'Done' || leanStatus === 'Ready') &&
			!declBlocks.some((d) =>
				anyAuthoredStep(d.steps, (st) => st.language === 'english' && st.leanLines === null)
			);
		untrack(() => leanViewCheck.show(leanText, isReady));
	});

	// Expose read-only inspection / undo hook for automated browser verification
	onMount(() => {
		(window as unknown as Record<string, unknown>).__distill = {
			getHybridSource: () => serializeBlocks(history.present),
			getBlocks: () => history.present.blocks,
			getHybridSteps: () =>
				getDeclBlocks(history.present).flatMap((d) =>
					flattenAuthoredSteps(d.steps).map(({ node: s }) => ({
						id: s.id,
						origin: s.language,
						status: s.status,
						kind: s.kind,
						rawLines: s.rawLines,
						nestingDepth: s.nestingDepth,
						unresolved: s.status === 'error' || s.status === 'unresolved',
						detailsCount: s.children.filter((c) => c.origin === 'generated').length,
						expanded: s.expanded
					}))
				),
			isStructuredFromLean: () => hybrid.structuredFromLean,
			/** Whether Lean's last answer is about the text as it is now. */
			isCurrent: () => editor.inspectedVersion >= editor.docVersion,
			getEnglishText: () => englishProj.text,
			getLeanText: () => leanProj.text,
			getStatus: () => leanStatus,
			getToolbarStatus: () => toolbarStatus,
			getLeanViewStatus: () => leanViewStatus,
			getDisagreements: () => statusSummary.disagreements,
			getLeanViewDiagnostics: () => leanViewDiagnostics,
			getInspection: () => inspection,
			getDiagnostics: () => leanDiagnostics,
			loadSource,
			undo: handleUndo,
			redo: handleRedo
		};
	});

	onDestroy(() => {
		goalTracker.dispose();
		pause.dispose();
		leanViewCheck.dispose();
		clearTimeout(deferredInspectTimer);
		clearTimeout(draftTimer);
	});
</script>

<svelte:window
	oncopy={(e) => rememberCopy(e.clipboardData)}
	oncut={(e) => rememberCopy(e.clipboardData)}
	ondragstart={(e) => rememberCopy(e.dataTransfer)}
	onpastecapture={(e) => {
		pasted = textIn(e.clipboardData);
		takeFiles(e);
	}}
	ondragovercapture={takeFiles}
	ondropcapture={(e) => {
		pasted = textIn(e.dataTransfer);
		takeFiles(e);
	}}
	onpointerdown={(e) => {
		if (!(e.target as Element | null)?.closest('.file-menu')) showFileMenu = false;
	}}
	onkeydown={(e) => {
		if (e.key === 'Escape') {
			showGuide = false;
			showFileMenu = false;
		}
		if ((e.ctrlKey || e.metaKey) && !e.altKey && !e.shiftKey && e.key.toLowerCase() === 's') {
			e.preventDefault();
			saveFile();
		}
	}}
/>

<svelte:head>
	<title
		>{isKept
			? `${isEdited ? '• ' : ''}${selectedSample === 'custom' ? documentName : SAMPLES[selectedSample].label} – Distill`
			: 'Distill · Proof Document'}</title
	>
</svelte:head>

<div class="workbench">
	<header class="toolbar" class:is-only-bar={barStart !== undefined}>
		<div class="toolbar-left">
			{@render barStart?.()}
			<select
				class="sample-select"
				class:has-name={isKept}
				title={isKept && selectedSample === 'custom' ? documentName : undefined}
				aria-label="Choose a sample proof"
				value={selectedSample}
				onchange={(e) => openSource(SAMPLES[e.currentTarget.value].code)}
			>
				{#if selectedSample === 'custom'}
					<option value="custom">{documentName}</option>
				{/if}
				{#each Object.entries(SAMPLES) as [key, sample] (key)}
					<option value={key}>{sample.label}</option>
				{/each}
			</select>
			{#if isKept && selectedSample === 'custom'}
				<span class="file-state"
					>{!isInFile ? 'Draft' : isMissing ? 'Not saved' : isEdited ? 'Edited' : 'Saved'}</span
				>
			{/if}
			<div class="file-menu">
				<button
					type="button"
					class="tool-btn"
					aria-haspopup="true"
					aria-expanded={showFileMenu}
					onclick={toggleFileMenu}>File ▾</button
				>
				{#if showFileMenu}
					<div class="file-popover" role="group" aria-label="File" {@attach keepInWindow}>
						{#if isKept}
							<button type="button" onclick={newDocument}>
								New<small>A document with nothing in it yet</small>
							</button>
						{/if}
						<button type="button" onclick={openFile}>
							Open…<small>A .lean file from this computer</small>
						</button>
						<button type="button" onclick={saveFile}>
							Save<small>Your document as you wrote it, English and Lean</small>
						</button>
						{#if isKept}
							<button type="button" onclick={saveElsewhere}>
								Save as…<small>The same in another file</small>
							</button>
						{/if}
						<button type="button" onclick={exportLean}>
							Export as Lean<small
								>What Code view shows, for other Lean projects{statusSummary.leanViewVerified
									? ''
									: '. Lean has not accepted it yet'}</small
							>
						</button>
						<button
							type="button"
							role="switch"
							aria-checked={detail === 'learning'}
							onclick={() => setDetail(detail === 'learning' ? 'usual' : 'learning')}
						>
							{detail === 'learning' ? '✓ ' : ''}Explain every step<small
								>For a first course on proofs: Distill points out what a step leaves to the reader.
								It is saved with the document</small
							>
						</button>
						{#if recentDrafts.length > 0}
							<h3>Drafts {platform.keeper.where}, until you delete them</h3>
							<div class="drafts">
								{#each recentDrafts as draft (draft.revision)}
									<div class="draft">
										<button type="button" onclick={() => openDraft(draft)}>
											{draft.title === 'Untitled'
												? (draft.fileName ?? draft.title)
												: draft.title}<small
												>{isKept && draft.fileName ? `${draft.fileName}, ` : ''}{new Date(
													draft.savedAt
												).toLocaleString()}{draft.versionOf ? ', a separate version' : ''}</small
											>
										</button>
										<button
											type="button"
											class="delete-draft"
											aria-label={`Delete the draft ${draft.title}`}
											onclick={() => deleteDraft(draft)}
											>{draftToDelete === draft.revision ? 'Really delete?' : 'Delete'}</button
										>
									</div>
								{/each}
							</div>
						{/if}
					</div>
				{/if}
			</div>
		</div>

		<div class="toolbar-center">
			<div class="mode-switch" role="group" aria-label="View mode">
				<button
					type="button"
					class:active={viewMode === 'document'}
					onclick={() => (viewMode = 'document')}
				>
					Document
				</button>
				<button
					type="button"
					class:active={viewMode === 'split'}
					onclick={() => (viewMode = 'split')}
				>
					Split
				</button>
				<button
					type="button"
					class:active={viewMode === 'code'}
					onclick={() => (viewMode = 'code')}
				>
					Code
				</button>
			</div>
		</div>

		<div class="toolbar-right">
			<span
				class="toolbar-status"
				class:verified={!hasErrors && toolbarStatus === 'Verified'}
				class:error={hasErrors}
				title={hasErrors
					? `${errorCount} error${errorCount === 1 ? '' : 's'} — click Context to inspect`
					: [toolbarStatus, ...statusSummary.unchecked.map((u) => `${u.what}: ${u.reason}`)].join(
							'\n'
						)}
			>
				{#if hasErrors}
					✕ {errorCount > 0 ? `${errorCount} error${errorCount === 1 ? '' : 's'}` : 'Needs fix'}
				{:else if toolbarStatus === 'Verified'}
					✓ Verified
				{:else}
					{toolbarStatus}
				{/if}
			</span>
			<button
				type="button"
				class="tool-btn"
				disabled={history.past.length === 0}
				onclick={handleUndo}
				title="Undo (Ctrl+Z)"
			>
				↶
			</button>
			<button
				type="button"
				class="tool-btn"
				disabled={history.future.length === 0}
				onclick={handleRedo}
				title="Redo (Ctrl+Shift+Z)"
			>
				↷
			</button>
			{#if viewMode === 'split'}
				<button
					type="button"
					class="tool-btn"
					class:active={syncScroll}
					onclick={() => (syncScroll = !syncScroll)}
					title="Synchronize scrolling between Lean and Document panes"
				>
					Sync
				</button>
			{/if}
			<button
				type="button"
				class="tool-btn"
				class:active={showGuide}
				onclick={() => (showGuide = !showGuide)}
				title="English proof syntax guide"
			>
				? Guide
			</button>
			{#if showContext}
				<button
					type="button"
					class="tool-btn context-toggle active"
					class:has-errors={hasErrors}
					onclick={() => (showContext = false)}
				>
					Hide Context
				</button>
			{/if}
			{@render barEnd?.()}
		</div>
	</header>

	{#if notice}
		<p class="notice" class:problem={notice.isProblem} role="status">
			{notice.text}
			{#if notice.action}
				<button type="button" class="tool-btn" onclick={notice.action.run}
					>{notice.action.label}</button
				>
			{/if}
			{#if notice.close}
				<button
					type="button"
					class="close-notice"
					onclick={notice.close}
					aria-label="Close this message">×</button
				>
			{/if}
		</p>
	{/if}

	{#if showGuide}
		<div class="guide-popover" role="dialog" aria-label="English proof syntax guide">
			<div class="guide-header">
				<div class="guide-title-row">
					<strong>English Proof Syntax Guide</strong>
					<button type="button" class="guide-examples-btn" onclick={openGuideExamples}>
						Open live examples document →
					</button>
				</div>
				<button
					type="button"
					class="guide-close"
					onclick={() => (showGuide = false)}
					aria-label="Close guide">×</button
				>
			</div>
			<div class="guide-grid">
				<div>
					<h4>Supported Lean → English</h4>
					Explains<code>intro</code>, <code>exact</code>, <code>apply</code>, <code>have</code>,
					<code>ext</code>, and term-mode equivalents (<code>fun</code>, <code>let</code>, proof
					terms).<br />
					All other tactics/terms (<code>omega</code>, <code>by_cases</code>, <code>match</code>,
					<code>decide</code>, <code>simp</code>, <code>cases</code>, <code>induction</code>,
					<code>rw</code>, …) render honestly as opaque steps showing the goal before and after.
				</div>
				<div>
					<h4>Supported English → Lean</h4>
					Introductions:<code>Let x.</code> · <code>Let x ∈ A.</code> ·
					<code>Suppose that P.</code><br />
					Extensionality: <code>We show both inclusions.</code> ·
					<code>We apply extensionality.</code>
					· <code>By extensionality, A = B.</code><br />
					Unsupported constructs (case splits, witnesses, induction, rewriting, contradiction, standalone
					reflexivity) give a parse error with suggestions.
				</div>
				<div>
					<h4>Claims, citations &amp; applying results</h4>
					<code>Since P, Q by the definition of ...</code> ·
					<code>Therefore Q by &lt;theorem&gt;.</code><br />
					<code>It suffices to show that P.</code> ·
					<code>Applying this inclusion to (A, B) gives ...</code><br />
					Citations: any theorem that a step uses, by its name in English or in Lean. Hover it to see
					what it says.
				</div>
				<div>
					<h4>Intermediate claims &amp; local lemmas</h4>
					<code>We have that P.</code> · <code>Then P.</code> ·
					<code>Observe that P : &lt;step1&gt;; &lt;step2&gt;.</code><br />
					Inclusion headers: <code>First, we show that A ⊆ B.</code> ·
					<code>Next, we show that B ⊆ A.</code>
					· <code>Conversely,</code>
				</div>
				<div>
					<h4>Adverbs, link words &amp; prose</h4>
					Adverbs:<code>Clearly,</code> <code>Immediately,</code> … · Links: <code>so</code>,
					<code>hence</code>, <code>thus</code>, <code>whence</code>, <code>which means</code><br />
					Parentheticals: <code>(by the definition of ...)</code>, <code>(giving ...)</code><br />
					Prose between decls: <code># Heading</code>, <code>$x+y$</code> · Inside proof:
					<code>Remark: ...</code>
				</div>
				<div>
					<h4>Declarations &amp; Unicode shortcuts</h4>
					<code>distill theorem &lt;title&gt;</code> ·
					<code>distill def ... notation "⋅" with precedence 70 in LaTeX "#1 \\cdot #2"</code><br />
					<span class="guide-tip"
						>Shortcuts: <code>\in</code> ∈, <code>\sub</code> ⊆, <code>\cap</code> ∩,
						<code>\cup</code>
						∪, <code>\empty</code> ∅, <code>\not</code> ¬, <code>\exists</code> ∃</span
					>
				</div>
			</div>
		</div>
	{/if}

	<div class="workspace-shell" bind:clientWidth={workspaceWidth}>
		<div class="panes" class:split={viewMode === 'split'}>
			<!-- Keep LeanEditor mounted in Document mode so the Lean 4 LSP session stays live -->
			<div
				class="pane lean-pane"
				class:hidden={viewMode === 'document'}
				style:flex={viewMode === 'split' && splitLeftWidth ? `0 0 ${splitLeftWidth}px` : undefined}
				bind:this={leftPaneEl}
			>
				<LeanEditor
					bind:this={leanEditor}
					value={leanProj.text}
					initialLspSource={hybridSource}
					highlightedSpans={highlightedLeanSpans}
					mappedDiagnostics={mappedLeanDiagnostics}
					shownTokens={leanTokens}
					{leanViewStatus}
					{leanViewDiagnostics}
					onstatus={(s) => dispatch({ type: 'leanStatusChanged', status: s })}
					ondiagnostics={handleDiagnostics}
					onleanviewstatus={(s, source) => {
						// An answer about Lean that Code view does not show any more says nothing.
						if (source === undefined || source === leanProj.text) leanViewStatus = s;
					}}
					onleanviewinspection={(i, source) => {
						if (source === undefined || source === leanProj.text) leanViewInspection = i;
					}}
					leanViewDisagreements={statusSummary.disagreements}
					onleanviewdiagnostics={(d, source) => {
						if (source === undefined || source === leanProj.text) leanViewDiagnostics = d;
					}}
					oninspection={handleInspection}
					oncursor={handleLeanCursor}
					onuseredit={handleLeanUserEdit}
					onhoverline={handleHoverLeanLine}
					onscrollline={handleLeanScrollLine}
					onundo={handleUndo}
					onredo={handleRedo}
				/>
			</div>

			{#if viewMode === 'split'}
				<ResizeHandle
					orientation="vertical"
					label="Resize Lean and Document editors"
					controls="doc-pane"
					value={50}
					onstart={() => {
						splitStart = {
							left: leftPaneEl?.offsetWidth ?? workspaceWidth / 2,
							total: workspaceWidth
						};
					}}
					onmove={(delta) => {
						splitLeftWidth = Math.max(
							240,
							Math.min(splitStart.total - 280, splitStart.left + delta)
						);
					}}
				/>
			{/if}

			{#if viewMode !== 'code'}
				<div
					class="pane doc-pane"
					id="doc-pane"
					class:fullscreen={viewMode === 'document' && !showContext}
					class:awaiting-inspection={awaitingInitialInspection}
				>
					{#if awaitingInitialInspection}
						<div class="doc-loading-overlay" role="status" aria-live="polite">
							<div class="doc-loading-inner">
								<div class="doc-loading-bar title"></div>
								<div class="doc-loading-bar"></div>
								<div class="doc-loading-bar short"></div>
								<span class="doc-loading-label">Loading document…</span>
							</div>
						</div>
					{/if}
					<EnglishEditor
						bind:this={englishEditor}
						code={englishProj.text}
						status={docStatus}
						hasErrors={docHasErrors}
						{previewMeta}
						highlightedLines={highlightedEnglishLines}
						diagnostics={mappedEnglishDiagnostics}
						{outlines}
						{suggestionsFor}
						showHeader={false}
						onuseredit={handleEnglishUserEdit}
						onlocked={() => (isLockedShown = true)}
						oncursor={handleEnglishCursor}
						onhoverline={handleHoverEnglishLine}
						onscrollline={handleEnglishScrollLine}
						onundo={handleUndo}
						onredo={handleRedo}
					/>
					{#if isPausing && !showContext && !isStillToShowClosed && goalsLeft.length > 0}
						<StillToShow
							goals={goalsLeft}
							onclose={() => (isStillToShowClosed = true)}
							resolveAtom={(kind, leanName, title) =>
								leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
						/>
					{/if}
				</div>
			{/if}
		</div>

		{#if showContext}
			<ResizeHandle
				orientation="vertical"
				label="Resize Proof context panel"
				controls="context-inspector"
				value={30}
				onstart={() => {
					ctxStart = {
						right: contextPaneEl?.offsetWidth ?? 380,
						total: workspaceWidth
					};
				}}
				onmove={(delta) => {
					contextWidth = Math.max(260, Math.min(ctxStart.total - 320, ctxStart.right - delta));
				}}
			/>

			<aside
				class="inspector"
				id="context-inspector"
				style:width={contextWidth ? `${contextWidth}px` : '380px'}
				bind:this={contextPaneEl}
			>
				<section class="panel-chrome context-slot" aria-label="Proof context">
					<ProofContext
						{goalAt}
						loading={goalLoading}
						resolveAtom={(kind, leanName, title) =>
							leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
						langMode={viewMode === 'document' ? 'english' : viewMode === 'code' ? 'lean' : 'both'}
					/>
				</section>

				<section class="panel-chrome diagnostics-slot" aria-label="Diagnostics">
					<div class="chrome-header">
						<h2>Diagnostics</h2>
					</div>
					<div class="chrome-body">
						<LeanResults
							status={viewMode === 'code'
								? leanViewStatus === 'verified'
									? 'Done'
									: leanViewStatus
								: leanStatus}
							diagnostics={viewMode === 'code'
								? leanViewDiagnostics
								: uniqueDiagnostics.length > 0
									? uniqueDiagnostics
									: leanViewDiagnostics}
							onselect={(line, ch) => {
								if (
									viewMode === 'code' ||
									(uniqueDiagnostics.length === 0 && leanViewDiagnostics.length > 0)
								) {
									leanEditor?.goTo(line, ch);
								} else if (viewMode === 'document') {
									const vLines = englishProj.hybridToViewLines.get(line);
									englishEditor?.goTo(vLines?.[0] ?? line, ch);
								} else {
									const vLines = leanProj.hybridToViewLines.get(line);
									leanEditor?.goTo(vLines?.[0] ?? line, ch);
								}
							}}
						/>
					</div>
				</section>
			</aside>
		{:else}
			<!-- Proof context hairline rail when Proof context is hidden -->
			<button
				type="button"
				class="context-hairline"
				class:has-errors={hasErrors}
				aria-label="Show proof context and diagnostics"
				title="Show Proof context & Diagnostics"
				onclick={() => (showContext = true)}
			>
				<span class="hairline-rule"></span>
				<span class="hairline-label">Context</span>
			</button>
		{/if}
	</div>
</div>

<style>
	.workbench {
		display: flex;
		flex-direction: column;
		/* what the bar of the site leaves, unless the page says otherwise */
		height: var(--sandbox-height, calc(100vh - 3.5rem));
		width: 100%;
		background: var(--color-bg);
		overflow: hidden;
	}

	.toolbar {
		display: grid;
		grid-template-columns: 1fr auto 1fr;
		align-items: center;
		gap: var(--space-3);
		padding: var(--space-2) var(--space-4);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface);
	}

	/* With more at its start, the switch gives way before anything overlaps. */
	.toolbar.is-only-bar {
		grid-template-columns: minmax(max-content, 1fr) auto minmax(0, 1fr);
	}

	.toolbar-left,
	.toolbar-center,
	.toolbar-right {
		display: flex;
		align-items: center;
		gap: var(--space-2);
	}

	.toolbar-center {
		justify-content: center;
	}

	.toolbar-right {
		justify-content: flex-end;
	}

	@media (max-width: 1100px) {
		.toolbar {
			display: flex;
			flex-wrap: wrap;
			justify-content: space-between;
		}

		.toolbar-right {
			flex: 1 1 auto;
			flex-wrap: wrap;
		}

		.toolbar-left,
		.sample-select {
			min-width: 0;
		}
	}

	.file-state {
		min-width: 2.8rem;
		color: var(--color-text-muted);
		font: 600 0.78rem var(--font-body);
	}

	.file-menu {
		position: relative;
	}

	.file-popover {
		position: absolute;
		top: calc(100% + 6px);
		left: 0;
		z-index: 40;
		width: min(20rem, calc(100vw - 2rem));
		padding: var(--space-2);
		border: 1px solid var(--color-border);
		border-radius: var(--radius-md);
		background: var(--color-surface);
		box-shadow: 0 8px 24px rgba(0, 0, 0, 0.16);
		overflow-y: auto;
	}

	.file-popover button {
		display: block;
		width: 100%;
		padding: 0.45rem 0.6rem;
		border: none;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text);
		font: 600 0.86rem var(--font-body);
		text-align: left;
		cursor: pointer;
		overflow-wrap: anywhere;
	}

	.file-popover button:hover,
	.file-popover button:focus-visible {
		background: var(--color-surface-sunken);
	}

	.file-popover small {
		display: block;
		color: var(--color-text-muted);
		font-weight: 400;
	}

	.file-popover h3 {
		margin: var(--space-2) 0.6rem 0.2rem;
		color: var(--color-text-muted);
		font: 600 0.76rem var(--font-body);
	}

	.drafts {
		max-height: 16rem;
		overflow: auto;
	}

	.notice {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-3);
		margin: 0;
		padding: 0.35rem var(--space-4);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
		color: var(--color-text);
		font: 0.84rem var(--font-body);
	}

	.notice.problem {
		color: var(--color-error);
	}

	.draft {
		display: flex;
		align-items: center;
	}

	.file-popover .delete-draft {
		width: auto;
		flex: none;
		color: var(--color-text-muted);
		font-weight: 400;
	}

	.close-notice {
		margin-left: auto;
	}

	.notice .close-notice {
		border: none;
		background: transparent;
		color: inherit;
		font-size: 1.1rem;
		cursor: pointer;
	}

	.sample-select {
		font-family: var(--font-body);
		font-size: 0.84rem;
		padding: 0.3rem 0.6rem;
		border: 1px solid var(--color-border);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
	}

	/* A name can be of any length. */
	.sample-select.has-name {
		max-width: 15rem;
		text-overflow: ellipsis;
	}

	.tool-btn {
		white-space: nowrap;
		font-family: var(--font-body);
		font-size: 0.82rem;
		font-weight: 600;
		padding: 0.3rem 0.65rem;
		border: 1px solid var(--color-border);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		cursor: pointer;
		display: inline-flex;
		align-items: center;
		gap: 5px;
	}

	.tool-btn:hover:not(:disabled) {
		background: var(--color-surface-sunken);
	}

	.tool-btn:disabled {
		opacity: 0.4;
		cursor: default;
	}

	.tool-btn.active,
	.tool-btn.active:hover,
	.tool-btn.active:focus-visible {
		background: var(--color-brand);
		border-color: var(--color-brand);
		color: var(--color-on-brand, #fff);
	}

	.toolbar-status {
		font-family: var(--font-body);
		font-size: 0.78rem;
		font-weight: 600;
		padding: 0.22rem 0.6rem;
		border-radius: 999px;
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
		/* A long status is cut short, and its title has all of it. The buttons keep their room. */
		width: 0;
		min-width: 4rem;
		max-width: max-content;
		flex: 1 1 0;
		overflow: hidden;
		text-align: center;
		text-overflow: ellipsis;
		white-space: nowrap;
	}

	.toolbar-status.verified {
		background: color-mix(in srgb, var(--color-success, #16a34a) 14%, transparent);
		color: var(--color-success, #15803d);
	}

	.toolbar-status.error {
		background: color-mix(in srgb, var(--color-error, #b91c1c) 12%, transparent);
		color: var(--color-error, #b91c1c);
	}

	.tool-btn.has-errors:not(.active) {
		border-color: var(--color-error, #b91c1c);
		color: var(--color-error, #b91c1c);
	}

	.mode-switch {
		display: inline-flex;
		border: 1px solid var(--color-border);
		border-radius: var(--radius-sm);
		overflow: hidden;
		background: var(--color-surface-sunken);
	}

	.mode-switch button {
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.82rem;
		font-weight: 600;
		padding: 0.3rem 0.75rem;
		cursor: pointer;
	}

	.mode-switch button.active {
		background: var(--color-surface);
		color: var(--color-text);
		box-shadow: 0 1px 2px rgba(0, 0, 0, 0.08);
	}

	.workspace-shell {
		display: flex;
		flex: 1 1 0;
		min-height: 0;
		width: 100%;
		overflow: hidden;
	}

	.panes {
		display: flex;
		flex: 1 1 0;
		min-width: 0;
		min-height: 0;
		padding: var(--space-3);
		gap: 0;
	}

	.pane {
		flex: 1 1 0;
		min-width: 0;
		min-height: 0;
		display: flex;
		flex-direction: column;
	}

	.pane.hidden {
		display: none;
	}

	.doc-pane.fullscreen {
		padding: 0;
	}

	.inspector {
		display: flex;
		flex-direction: column;
		gap: var(--space-3);
		padding: var(--space-3) var(--space-3) var(--space-3) 0;
		min-height: 0;
		flex-shrink: 0;
	}

	.panel-chrome {
		display: flex;
		flex-direction: column;
		min-height: 0;
		border: 1px solid var(--color-border);
		border-radius: var(--radius-md);
		background: var(--color-surface);
		overflow: hidden;
	}

	.context-slot {
		flex: 1.5 1 0;
	}

	.diagnostics-slot {
		flex: 0.7 1 0;
		min-height: 120px;
	}

	.chrome-header {
		padding: var(--space-2) var(--space-3);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
	}

	.chrome-header h2 {
		margin: 0;
		font-size: 0.84rem;
		font-weight: 700;
	}

	.chrome-body {
		flex: 1 1 0;
		overflow: auto;
		padding: var(--space-2) var(--space-3);
	}

	.doc-pane {
		position: relative;
	}

	.doc-pane.awaiting-inspection :global(.english-editor) {
		visibility: hidden;
	}

	.doc-loading-overlay {
		position: absolute;
		inset: 0;
		z-index: 20;
		background: var(--color-surface);
		display: flex;
		align-items: flex-start;
		justify-content: center;
		padding-top: 64px;
	}

	.doc-loading-inner {
		width: min(560px, 82%);
		display: flex;
		flex-direction: column;
		gap: 12px;
	}

	.doc-loading-bar {
		height: 12px;
		border-radius: 6px;
		background: var(--color-surface-sunken);
		opacity: 0.85;
	}

	.doc-loading-bar.title {
		height: 18px;
		width: 55%;
		margin-bottom: 4px;
	}

	.doc-loading-bar.short {
		width: 72%;
	}

	.doc-loading-label {
		margin-top: 8px;
		font-family: var(--font-body);
		font-size: 0.82rem;
		color: var(--color-text-subtle);
	}

	.context-hairline {
		position: relative;
		width: 24px;
		flex-shrink: 0;
		border: none;
		border-left: 1px solid var(--color-border-subtle);
		background: transparent;
		cursor: pointer;
		display: flex;
		flex-direction: column;
		align-items: center;
		justify-content: center;
		gap: 6px;
		padding: 0;
		color: var(--color-text-subtle);
		transition:
			background 120ms ease,
			border-color 120ms ease,
			color 120ms ease;
	}

	.context-hairline:hover {
		background: color-mix(in srgb, var(--color-brand, #2563eb) 8%, transparent);
		border-left-color: var(--color-brand, #2563eb);
		color: var(--color-brand, #2563eb);
	}

	.context-hairline.has-errors {
		border-left: 2px solid var(--color-error, #b91c1c);
		color: var(--color-error, #b91c1c);
	}

	.hairline-rule {
		width: 2px;
		height: 36px;
		border-radius: 999px;
		background: currentColor;
		opacity: 0.45;
	}

	.hairline-label {
		writing-mode: vertical-rl;
		text-orientation: mixed;
		font-family: var(--font-body);
		font-size: 0.68rem;
		font-weight: 600;
		letter-spacing: 0.06em;
		text-transform: uppercase;
		opacity: 0.7;
	}
	.guide-popover {
		position: relative;
		z-index: 20;
		background: var(--color-surface);
		border-bottom: 1px solid var(--color-border-subtle);
		padding: 12px 20px 14px;
		box-shadow: 0 6px 18px rgba(0, 0, 0, 0.06);
		font-size: var(--text-xs);
	}

	.guide-header {
		display: flex;
		align-items: center;
		justify-content: space-between;
		margin-bottom: 8px;
	}

	.guide-title-row {
		display: flex;
		align-items: center;
		gap: 12px;
	}

	:global([data-theme='dark']) .guide-examples-btn {
		color: #93c5fd;
		border-color: #60a5fa;
		background: rgba(96, 165, 250, 0.14);
	}
	.guide-examples-btn {
		border: 1px solid var(--color-accent, #1d4ed8);
		background: transparent;
		color: var(--color-accent, #1d4ed8);
		border-radius: 5px;
		padding: 3px 9px;
		font-size: 0.72rem;
		font-weight: 600;
		cursor: pointer;
	}

	.guide-examples-btn:hover {
		background: var(--color-accent, #1d4ed8);
		color: #fff;
	}

	.guide-close {
		border: none;
		background: transparent;
		font-size: 1.1rem;
		cursor: pointer;
		color: var(--color-text-muted);
		padding: 0 4px;
	}

	.guide-grid {
		display: grid;
		grid-template-columns: repeat(3, minmax(0, 1fr));
		gap: 12px 20px;
	}
	@media (max-width: 900px) {
		.guide-grid {
			grid-template-columns: repeat(2, minmax(0, 1fr));
		}
	}

	.guide-grid h4 {
		margin: 0 0 4px;
		font-size: 0.7rem;
		text-transform: uppercase;
		letter-spacing: 0.04em;
		color: var(--color-text-subtle);
	}

	.guide-grid code {
		font-family: var(--font-mono);
		font-size: 0.74rem;
		color: var(--color-text);
	}

	.guide-tip {
		display: inline-block;
		margin-top: 4px;
		color: var(--color-text-muted);
	}
</style>
