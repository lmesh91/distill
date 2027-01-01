<script lang="ts">
	import { onDestroy, onMount, untrack, type Snippet } from 'svelte';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import EnglishEditor from '$lib/components/EnglishEditor.svelte';
	import LeanResults from '$lib/components/LeanResults.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import FileMenu from '$lib/components/FileMenu.svelte';
	import NoticeBar from '$lib/components/NoticeBar.svelte';
	import ReportDialog from '$lib/components/ReportDialog.svelte';
	import OpenGuideDialog from '$lib/components/OpenGuideDialog.svelte';
	import { SAMPLES } from '$lib/samples';
	import StillToShow from '$lib/components/StillToShow.svelte';
	import { notShownAt } from '$lib/editor/notShown';
	import ResizeHandle from '$lib/components/ResizeHandle.svelte';
	import { computeDocumentStatus, uncheckedNotes } from '$lib/document/status';
	import { exportNote } from '$lib/document/verification';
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
	import { fileNameOf, titleOf } from '$lib/editor/drafts';
	import { isCalm, wordsOf, type Notice } from '$lib/platform/notices';
	import { createShowing } from '$lib/platform/showing';
	import { createLeanViewCheck } from '$lib/editor/leanViewCheck';
	import { createGoalTracker } from '$lib/editor/goalTracker';
	import { createPause } from '$lib/editor/pause';
	import { declarationsOf } from '$lib/document/declarations';
	import { reportAbout, type Report } from '$lib/report';
	import { createShownTexts } from '$lib/editor/viewText';
	import { deduplicateDiagnostics, mapDiagnosticsToView } from '$lib/editor/diagnosticsInView';
	import { outlinesOf } from '$lib/editor/outline';
	import { buildPreviewMeta, type LivePreviewMeta } from '$lib/editor/livePreview';
	import {
		getPlatform,
		type Command,
		type DeskNotice,
		type DeskState,
		type DraftEntry,
		type Opening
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

	/** Drafts belong to the account that is signed in, if any. */
	let {
		account = null,
		isTested = false,
		barStart,
		barEnd
	}: {
		account?: string | null;
		/** Whether a test asks this page what it knows. */
		isTested?: boolean;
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
	/** The author is asked whether the guide may take the place of their document. */
	let isGuideAsked = $state(false);
	let report = $state.raw<Report | null>(null);
	let syncScroll = $state(true);

	// Single source of truth: explicit editor state machine
	let editor = $state.raw<EditorState>(createEditorState(SAMPLES[initialSampleKey].code));
	function dispatch(event: EditorEvent) {
		editor = reduceEditorState(editor, event);
	}
	/** Keeps the author's documents, and knows how the open one is to its draft and its file. */
	const desk = platform.createDesk(() => account ?? 'guest');
	let known = $state.raw<DeskState>({ id: '', notices: [] });
	/** Those that began here, and not in a file or a draft. */
	const own: Record<string, true> = {};
	let recentDrafts = $state<DraftEntry[]>([]);
	let draftToDelete = $state('');
	let showFileMenu = $state(false);

	/** Whether documents stay with their files here. */
	const isKept = desk.hasFiles;
	const fileName = $derived(known.id === editor.openId ? known.fileName : undefined);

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
	/** The proof context is as wide as this, or closed. */
	const narrowestContext = 260;
	let splitStart = { left: 0, total: 0 };
	let ctxStart = { right: 0, total: 0 };
	let leftPaneEl = $state<HTMLDivElement>();
	let contextPaneEl = $state<HTMLElement>();

	/** Whether Lean may see the document. A document from a file can contain programs. */
	let isHeld = $state(false);
	/** Nobody knows whether something holds programs back. */
	let isUncertain = $state(false);
	/** The app tries whether programs in a document can be kept away from the author's files. Starting Lean again does not make that faster. */
	let isFindingOut = $state(false);
	let isHeldForPaste = $state(false);
	onMount(() =>
		platform.guard?.subscribe((state) => {
			isHeld = state.isHeld;
			isUncertain = state.protection === 'unknown';
			isFindingOut = state.protection === 'checking';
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
	const awaitingInitialInspection = $derived(
		statusSummary.awaitingInitialInspection && !isHeld && !isSlow
	);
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
		async ask({ line, character, inLean }) {
			// One sentence can be many tactics, and whoever reads the Lean asks about one of them.
			// Until Lean has checked that, and where it does not have this text, the sentence is what can be asked about.
			const between =
				inLean && leanViewStatus !== 'checking'
					? await leanEditor?.goalInLeanView(inLean.text, inLean.line, inLean.character)
					: null;
			return between?.found ? between : ((await leanEditor?.goalAt(line, character)) ?? null);
		},
		version: () => editor.docVersion,
		onchange: ({ goal, loading }) => {
			// The place is said as the view that the cursor is in counts it.
			goalAt = goal && { ...goal, line: cursorView.line, character: cursorView.character };
			goalLoading = loading;
		}
	});

	/** Lean has said nothing final for a while. A document can keep it busy for ever, or end it without a word. */
	const isWaiting = $derived(
		!isHeld &&
			(/^(Connecting|Checking)/.test(leanStatus) ||
				(/^(Done|Ready)$/.test(leanStatus) && Boolean(editor.inspection?.isDraft)))
	);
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

	/** What is left to show comes up when the author pauses. If they fold it, only its title does, until they open it. */
	let isPausing = $state(false);
	let isStillToShowFolded = $state(false);
	const pause = createPause({ onchange: (now) => (isPausing = now) });
	const goalsLeft = $derived(goalAt?.found && !goalLoading ? goalAt.goalsAfter : []);

	/** Says whose text goes to Lean next. This comes before every text that is another document's. */
	function sayWhatIsShown() {
		platform.guard?.show(editor.openId, own[editor.openId] === true);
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
		copied = { text: textIn(data), id: editor.openId };
	}

	function pushHybridAndSync(
		nextDoc: typeof hybrid,
		view: EditAuthorView,
		{ isPasted = false }: ViewChange
	) {
		const prevSeq = editor.editSeq;
		const before = hybridSource;
		dispatch({ type: 'userEdited', view, nextDoc, now: Date.now() });
		if (isPasted)
			platform.guard?.pasted(
				editor.openId,
				pasted && pasted === copied.text ? copied.id : undefined,
				before,
				serializeBlocks(editor.history.present)
			);
		if (editor.editSeq !== prevSeq) {
			clearTimeout(deferredInspectTimer);
			syncToLean(editor.lastSentSource);
		}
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
		// A confirmation leaves the proof as it is.
		if (editor.history !== prevEditor.history) {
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
		// A problem can be opened in Lean that is not on the screen.
		if (viewMode === 'document') goalTracker.moved(cursorPos);
		else goalTracker.moved({ ...cursorPos, inLean: { ...pos, text: leanProj.text } });
	}

	// An undo with the button, or a translation while the author is in another window, moves the lines around a cursor that nobody has touched.
	$effect(() => {
		void leanProj.text;
		untrack(() => {
			if (goalTracker.isInLean()) leanEditor?.reportCursor();
		});
	});

	// The cursor stays where it was when the Lean goes away, and then the place is one of the author's own text.
	$effect(() => {
		if (viewMode !== 'document') return;
		untrack(() => {
			if (!goalTracker.isInLean()) return;
			const line = englishProj.hybridToViewLines.get(cursorPos.line)?.[0];
			if (line !== undefined) cursorView = { line, character: 0 };
			goalTracker.moved(cursorPos);
		});
	});

	function handleHoverEnglishLine(viewLine: number | null) {
		hoveredHybridLine = viewLine === null ? null : (englishProj.viewToHybridLine[viewLine] ?? null);
	}

	function handleHoverLeanLine(viewLine: number | null) {
		hoveredHybridLine = viewLine === null ? null : (leanProj.viewToHybridLine[viewLine] ?? null);
	}

	/** The sample that is open as it is, if any. */
	const selectedSample = $derived(
		(!(isKept && fileName) &&
			Object.entries(SAMPLES).find(([, sample]) => sample.code === hybridSource)?.[0]) ||
			'custom'
	);
	/** What to call a document that is no sample. */
	const documentName = $derived(isKept ? (fileName ?? titleOf(hybridSource)) : 'Custom document');
	/** Whether nobody would miss the text, because Distill has it anyway. */
	const isSample = (source: string) =>
		Object.values(SAMPLES).some((sample) => sample.code === source);

	/** The document that was open stays a draft, and undo goes back to it, too. */
	const showing = createShowing(desk, {
		now() {
			const source = serializeBlocks(editor.history.present);
			return { id: editor.openId, source, isSample: isSample(source) };
		},
		show: load
	});
	$effect(() => {
		void hybridSource;
		void editor.openId;
		untrack(() => showing.say());
	});

	function load({ id, source, isOwn }: Opening) {
		isGuideAsked = false;
		clearTimeout(deferredInspectTimer);
		if (isOwn) own[id] = true;
		showFileMenu = false;
		leanViewCheck.reset();
		hoveredHybridLine = null;
		dispatch({ type: 'sourceLoaded', source, openId: id });
		syncToLean(editor.lastSentSource);
	}
	const begin = (source: string) => showing.show(desk.begin(source));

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

	const loadSource = begin;

	/** Open the newest version of a draft. */
	const openDraft = (draft: DraftEntry) => showOpening(() => desk.openDraft(draft));

	async function deleteDraft(draft: DraftEntry) {
		const version = draft.revision ?? draft.id;
		if (draftToDelete !== version) {
			draftToDelete = version;
			return;
		}
		draftToDelete = '';
		await desk.remove(draft);
		await listDrafts();
	}

	async function listDrafts() {
		recentDrafts = await desk.list();
	}

	/** What does not work can be told to the people who make Distill. */
	function openReport() {
		showFileMenu = false;
		report = reportAbout(
			hybridSource,
			leanDiagnostics,
			cursorPos.line,
			toolbarStatus,
			declarationsOf(hybrid)
		);
	}

	/** The system has asked for a file while a report was open. */
	let isGivenWaiting = false;
	function closeReport() {
		report = null;
		if (isGivenWaiting) void openGiven();
		isGivenWaiting = false;
	}

	/** The guide is a document that uses what Distill can do. */
	function openGuide() {
		isGuideAsked = false;
		if (hybridSource !== SAMPLES.guide.code) begin(SAMPLES.guide.code);
	}
	function askForGuide() {
		showFileMenu = false;
		const isWorthAQuestion = !isSample(hybridSource) && hybridSource.trim() !== '';
		if (isWorthAQuestion && known.label !== 'Saved') isGuideAsked = true;
		else openGuide();
	}

	let fileProblem = $state('');
	/** Something about files that is no problem. */
	let fileNote = $state('');
	/** Someone tried to change a statement that can only be changed in Lean. */
	let isLockedShown = $state(false);

	/** Do something with a file, and say it if that does not work. */
	async function withFiles(what: () => Promise<void>) {
		fileProblem = fileNote = '';
		try {
			await what();
		} catch (e) {
			fileProblem = e instanceof Error ? e.message : String(e);
		}
	}

	/** Show what somebody has asked the desk for, if they did not change their mind. */
	const showOpening = (what: () => Promise<Opening | undefined> | Opening | undefined) =>
		withFiles(() => showing.ask(what));

	const openFile = () => showOpening(() => desk.open());
	/** What is in the file of the open document, whatever the author has made of it. */
	const openFileAsItIs = () => showOpening(() => desk.openFileOf?.(editor.openId));

	/** Save the document as the author wrote it, English and Lean, in its file or in another one. */
	const save = (isElsewhere: boolean) =>
		withFiles(async () => {
			showFileMenu = false;
			showing.say(true);
			await desk.save(editor.openId, hybridSource, isElsewhere);
		});
	const saveFile = () => save(false);
	const openGiven = () => showOpening(() => desk.openGiven?.());
	const saveElsewhere = () => save(true);

	/** Files that are dropped or pasted. Otherwise their text would go into the document unseen. */
	function takeFiles(event: DragEvent | ClipboardEvent) {
		const data = 'dataTransfer' in event ? event.dataTransfer : event.clipboardData;
		if (!desk.openDropped || !data?.types.includes('Files')) return;
		const files = [...data.files];
		// What is copied from a table or a text often has a picture of itself beside the words.
		const isPicture = files.length > 0 && files.every(({ type }) => type.startsWith('image/'));
		if (event.type === 'paste' && isPicture && textIn(data) !== '') return;
		event.preventDefault();
		event.stopPropagation();
		const [file] = files;
		if (event.type === 'dragover' || !file) return;
		void showOpening(() => desk.openDropped?.(file)).then(() => {
			if (files.length > 1 && !fileProblem)
				fileNote = `Distill opens one file at a time. This is ${file.name}.`;
		});
	}

	const newDocument = () => begin(SAMPLES.blank.code);

	/** What Code view shows: only Lean, for other projects. It is not the document, and does not replace it. */
	const exportLean = () =>
		withFiles(async () => {
			showFileMenu = false;
			const name = fileName ?? fileNameOf(titleOf(hybridSource));
			// Whoever has the file sees nothing of this page. While somebody chooses a place for it, the document can become another one, so what is
			// said is about the text that goes into the file.
			const note = exportNote(statusSummary.disagreements);
			const isWritten = await desk.export(
				name.replace(/(\.lean)?$/, '-exported.lean'),
				leanProj.text
			);
			if (isWritten && note) fileNote = note;
		});

	const inWords = (notice: DeskNotice): Notice =>
		wordsOf(
			notice,
			{ keeperName: desk.keeper.name, fileName, isKept },
			{
				dismiss: (n) => desk.dismiss(n),
				saveElsewhere,
				openFileAsItIs,
				openDraft,
				showDamaged: desk.showDamaged
			}
		);

	/** Why the document is only shown. This does not take the place of something else that the author should know. */
	const heldNotice = $derived.by((): Notice | undefined => {
		if (!isHeld) return undefined;
		return {
			text: isUncertain
				? 'Distill does not check this document yet. This computer took too long to say whether programs in a document can be kept away from your files.'
				: `Distill only shows this document, and does not check it. ${
						isHeldForPaste
							? 'Text that was pasted into it can run programs'
							: 'It came from a file, and can run programs'
					}, and Distill cannot keep those away from your files on this computer.`,
			...(isUncertain
				? {
						action: { label: 'Try again', run: startLeanAgain },
						other: { label: 'Check it anyway…', run: () => platform.guard?.allow() }
					}
				: { action: { label: 'Check it…', run: () => platform.guard?.allow() } })
		};
	});

	/** The one thing that the author should know now. */
	const notice = $derived.by((): Notice | undefined => {
		if (fileProblem) return { text: fileProblem, isProblem: true, close: () => (fileProblem = '') };
		if (fileNote) return { text: fileNote, close: () => (fileNote = '') };
		if (isLockedShown)
			return {
				text: 'This statement was written in Lean, and Distill cannot turn a change of its English back into the same Lean. Change it in Code view.',
				close: () => (isLockedShown = false)
			};
		const notices = known.id === editor.openId ? known.notices : [];
		const urgent = notices.find((n) => !isCalm(n));
		if (urgent) return inWords(urgent);
		if (!isHeld && isSlow && leanStatus.startsWith('Connecting'))
			return {
				text: `Lean has not started yet. That can take ${isFindingOut ? 'up to two minutes' : 'a while'} on a slow computer, above all the first time.`,
				...(!isFindingOut && { action: { label: 'Try again', run: startLeanAgain } })
			};
		if (!isHeld && isSlow)
			return {
				text: 'Lean has not finished with this document yet. Something in it can take very long, or never end.',
				action: { label: 'Stop checking', run: () => leanEditor?.stop() }
			};
		if (!isHeld && (leanStatus === STOPPED || isDisconnected(leanStatus)))
			return {
				text:
					['Lean is not checking this document', reasonIn(leanStatus)].filter(Boolean).join(': ') +
					'.',
				action: { label: 'Check it again', run: startLeanAgain }
			};
		const calm = notices.find(isCalm);
		return calm && inWords(calm);
	});

	const commands: Record<Command, () => void> = {
		new: newDocument,
		open: openFile,
		save: saveFile,
		'save-as': saveElsewhere,
		export: exportLean,
		undo: handleUndo,
		redo: handleRedo,
		restart: startLeanAgain,
		report: openReport,
		given: openGiven
	};
	onMount(() => {
		// The system may have asked for a file before the page could hear it.
		if (desk.openGiven) void openGiven();
		return platform.onCommand?.((command) => {
			// While a report is open, the document behind it stays as it is. A file from the system waits until then.
			if (!report || ['save', 'save-as', 'export'].includes(command)) commands[command]();
			else if (command === 'given') isGivenWaiting = true;
		});
	});
	async function toggleFileMenu() {
		showing.say(true);
		if (!showFileMenu) await listDrafts();
		draftToDelete = '';
		showFileMenu = !showFileMenu;
	}

	onMount(() => {
		const last = desk.start();
		// The document that is there from the start gets a name, too.
		const first = desk.begin(hybridSource);
		own[first.id] = true;
		editor = { ...editor, openId: first.id };
		sayWhatIsShown();
		if (last) showing.show(last);
		return desk.subscribe((state) => (known = state));
	});

	const uniqueDiagnostics = $derived(
		deduplicateDiagnostics([
			...leanDiagnostics,
			...uncheckedNotes(statusSummary.unchecked, leanDiagnostics)
		])
	);

	const mappedLeanDiagnostics = $derived(
		mapDiagnosticsToView(uniqueDiagnostics, leanProj.hybridToViewLines, leanProj.lines)
	);
	const mappedEnglishDiagnostics = $derived(
		mapDiagnosticsToView(
			uniqueDiagnostics,
			englishProj.hybridToViewLines,
			englishProj.lines,
			hybridSource.split('\n')
		)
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

	// What is between the tactics of Code view is known once Lean has checked them.
	$effect(() => {
		if (leanViewStatus !== 'checking') untrack(() => goalTracker.refreshInLean());
	});

	// Check the Lean of Code view by itself whenever it settles.
	$effect(() => {
		const leanText = leanProj.text;
		const isReady =
			leanEditor !== undefined &&
			hybrid.structuredFromLean &&
			!editor.inspection?.isDraft &&
			declBlocks.length > 0 &&
			(leanStatus === 'Done' || leanStatus === 'Ready') &&
			!declBlocks.some((d) =>
				anyAuthoredStep(d.steps, (st) => st.language === 'english' && st.leanLines === null)
			);
		untrack(() => leanViewCheck.show(leanText, isReady));
	});

	// For the browser tests. Nobody else gets it.
	onMount(() => {
		if (!isTested && !platform.isTested) return;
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
			/** Whether what the page shows is about the text as it is now. Lean can still be confirming it. */
			isRead: () => editor.inspectedVersion >= editor.docVersion,
			/** Whether Lean has said everything about the text as it is now. */
			isCurrent: () => editor.inspectedVersion >= editor.docVersion && !editor.inspection?.isDraft,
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
	onkeydown={(e) => {
		if ((e.ctrlKey || e.metaKey) && !e.altKey && !e.shiftKey && e.key.toLowerCase() === 's') {
			e.preventDefault();
			saveFile();
		}
	}}
/>

<svelte:head>
	<title
		>{isKept
			? `${known.label === 'Edited' ? '• ' : ''}${selectedSample === 'custom' ? documentName : SAMPLES[selectedSample].label} – Distill`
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
				onchange={(e) => begin(SAMPLES[e.currentTarget.value].code)}
			>
				{#if selectedSample === 'custom'}
					<option value="custom">{documentName}</option>
				{/if}
				{#each Object.entries(SAMPLES) as [key, sample] (key)}
					<option value={key}>{sample.label}</option>
				{/each}
			</select>
			{#if known.label && known.id === editor.openId && selectedSample === 'custom'}
				<span class="file-state">{known.label}</span>
			{/if}
			<FileMenu
				bind:isOpen={showFileMenu}
				{draftToDelete}
				{isKept}
				drafts={recentDrafts}
				draftsAre={desk.keeper.where}
				isLeanAccepted={statusSummary.leanViewVerified}
				differsIn={statusSummary.disagreements?.different}
				{detail}
				ontoggle={toggleFileMenu}
				onnew={newDocument}
				onopen={openFile}
				onsave={saveFile}
				onsaveelsewhere={saveElsewhere}
				onexport={exportLean}
				ondetail={setDetail}
				onreport={openReport}
				ondraft={openDraft}
				ondeletedraft={deleteDraft}
			/>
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
				onclick={askForGuide}
				aria-label="Guide"
				title="Guide: a document with examples of everything"
			>
				?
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

	{#each [heldNotice, notice] as shown, i (i)}
		{#if shown}
			<NoticeBar notice={shown} />
		{/if}
	{/each}

	{#if isGuideAsked}
		<OpenGuideDialog
			isKept={known.notices.every(({ kind }) => kind !== 'problem')}
			onopen={openGuide}
			onclose={() => (isGuideAsked = false)}
		/>
	{/if}

	{#if report}
		<ReportDialog {report} onclose={closeReport} />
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
						{previewMeta}
						highlightedLines={highlightedEnglishLines}
						diagnostics={mappedEnglishDiagnostics}
						{outlines}
						{suggestionsFor}
						onuseredit={handleEnglishUserEdit}
						onlocked={() => (isLockedShown = true)}
						oncursor={handleEnglishCursor}
						onhoverline={handleHoverEnglishLine}
						onscrollline={handleEnglishScrollLine}
						onundo={handleUndo}
						onredo={handleRedo}
					/>
					{#if isPausing && !showContext && goalsLeft.length > 0}
						<StillToShow
							goals={goalsLeft}
							notShown={notShownAt(inspection, cursorPos.line)}
							bind:isFolded={isStillToShowFolded}
							resolveAtom={(kind, leanName, title) =>
								leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
						/>
					{/if}
				</div>
			{/if}
		</div>

		<!-- The same bar whether the panel is there or not, so that one movement can open it, close it and open it again. -->
		<div class="context-edge" class:context-hairline={!showContext} class:has-errors={hasErrors}>
			<ResizeHandle
				orientation="vertical"
				label={showContext ? 'Resize Proof context panel' : 'Show proof context and diagnostics'}
				controls={showContext ? 'context-inspector' : undefined}
				value={showContext ? 30 : 0}
				onstart={() => {
					ctxStart = {
						right: showContext ? (contextPaneEl?.offsetWidth ?? 380) : 0,
						total: workspaceWidth
					};
				}}
				onmove={(delta) => {
					const wanted = ctxStart.right - delta;
					showContext = wanted > narrowestContext / 2;
					if (showContext)
						contextWidth = Math.max(narrowestContext, Math.min(ctxStart.total - 320, wanted));
				}}
				onpress={showContext ? undefined : () => (showContext = true)}
				children={showContext ? undefined : contextLabel}
			/>
		</div>

		{#if showContext}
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
						notShown={notShownAt(inspection, cursorPos.line)}
					/>
				</section>

				<section class="panel-chrome diagnostics-slot" aria-label="Diagnostics">
					<div class="chrome-header">
						<h2>Diagnostics</h2>
					</div>
					<div class="chrome-body">
						<LeanResults
							status={leanStatus}
							outcome={viewMode === 'code'
								? leanViewStatus
								: statusSummary.isRefused
									? 'error'
									: editor.inspection?.isDraft && !hasErrors
										? 'checking'
										: undefined}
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
		{/if}
	</div>
</div>

{#snippet contextLabel()}
	<span class="hairline-rule"></span>
	<span class="hairline-label">Context</span>
{/snippet}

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

	.context-edge {
		display: flex;
		flex-shrink: 0;
	}

	.context-hairline {
		width: 24px;
		border-left: 1px solid var(--color-border-subtle);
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

	.context-hairline > :global(.resize-handle) {
		display: flex;
		width: 100%;
		flex-direction: column;
		align-items: center;
		justify-content: center;
		gap: 6px;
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
</style>
