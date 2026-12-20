<script lang="ts">
	import { onDestroy, onMount } from 'svelte';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import logo from '$lib/assets/distill-logo.png';
	import EnglishEditor from '$lib/components/EnglishEditor.svelte';
	import LeanResults from '$lib/components/LeanResults.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import ResizeHandle from '$lib/components/ResizeHandle.svelte';
	import {
		applyViewEdit,
		createHybridHistory,
		parseHybridDocument,
		projectView,
	pushHybridHistory,
		reconcileInspection,
		redoHybridHistory,
		serializeHybrid,
		setStepExpansionDetails,
		toggleDetailExpanded,
		toggleStepExpanded,
		undoHybridHistory,
		type HybridDetail,
		type HybridHistory
	} from '$lib/document/hybridDocument';
	import {
		extractAtomsFromRichText,
		buildPreviewMeta,
		type LivePreviewMeta
	} from '$lib/editor/livePreview';
	import type {
		AtomInfo,
		Diagnostic,
		DocumentInspection,
		GoalAtResult,
		LeanViewStatus,
		RpcSpan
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
			label: 'Guide: all English proof constructions',
			code: `import Distill
import Distill.Library.Sets
open Distill Distill.Set Distill.English

-- 1. Introductions, adverbs, link words, parentheticals & bounded automation
distill theorem intersection commutativity
  Let A and B be sets.
  Then A ∩ B = B ∩ A.
proof
  (⇒) Let x ∈ A ∩ B. Clearly, x ∈ A and x ∈ B, whence x ∈ B ∩ A (by the definition of intersection).
  Conversely, let x ∈ B ∩ A. Immediately, x ∈ B and x ∈ A, which means x ∈ A ∩ B.

-- 2. Local helper claim ("for any sets X and Y, ...") & "Either ..., in which case ..., or ..."
distill theorem union commutativity by symmetry
  Let A and B be sets.
  Then A ∪ B = B ∪ A.
proof
  Observe that for any sets X and Y, X ∪ Y ⊆ Y ∪ X : let x ∈ X ∪ Y; either x ∈ X, in which case x ∈ Y ∪ X, or x ∈ Y, in which case x ∈ Y ∪ X.
  Applying this inclusion to (A, B) gives A ∪ B ⊆ B ∪ A.
  Applying this inclusion to (B, A) gives B ∪ A ⊆ A ∪ B.
  By extensionality, A ∪ B = B ∪ A.

-- 3. Named set laws (opt-in via \`import Distill.Library.Sets\`)
distill theorem distributivity of intersection
  Let A, B, and C be sets.
  Then A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C).
proof
  Therefore A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) by distributivity.

distill theorem absorption law
  Let A and B be sets.
  Then A ∩ (A ∪ B) = A.
proof
  Therefore A ∩ (A ∪ B) = A by absorption.

-- 4. Witnesses & contradiction
distill theorem empty intersection witness
  Let A be a set.
  Suppose that there exists x such that x ∈ A ∩ ∅.
  Then False.
proof
  Choose x such that x ∈ A ∩ ∅.
  This is a contradiction.

-- 5. Definitions, notation & induction
distill inductive peano where
  | zero : peano
  | succ : peano → peano

distill def peano_add (a : peano) : peano → peano
  | peano.zero => a
  | peano.succ b => peano.succ (peano_add a b)
  notation "⊞" with precedence 65 in LaTeX "#1 \\\\boxplus #2"

theorem zero_add_peano (n : peano) : peano.zero ⊞ n = n := by
  By induction on n.
  Base case: This holds by reflexivity.
  Inductive step: Rewriting by peano_add. Rewriting by the inductive hypothesis.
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

	const initialSampleKey = 'english-intersection';
	let selectedSample = $state(initialSampleKey);

	// Default to fullscreen Obsidian-style Document view (Proof context hidden with hairline)
	let viewMode = $state<'document' | 'split' | 'code'>('document');
	let showContext = $state(false);
	let showGuide = $state(false);
	let syncScroll = $state(true);
	let theme = $state<'light' | 'dark'>('light');
	function toggleTheme() {
		theme = theme === 'dark' ? 'light' : 'dark';
		if (typeof document !== 'undefined') {
			document.documentElement.dataset.theme = theme;
			localStorage.setItem('distill-theme', theme);
		}
	}

	// Single source of truth: HybridDocument with one shared undo/redo history
	let history = $state<HybridHistory>(
		createHybridHistory(parseHybridDocument(SAMPLES[initialSampleKey].code))
	);
	const hybrid = $derived(history.present);
	const hybridSource = $derived(serializeHybrid(hybrid));
	const englishProj = $derived(projectView(hybrid, 'english'));
	const leanProj = $derived(projectView(hybrid, 'lean'));

	let leanStatus = $state('Connecting…');
	let leanDiagnostics = $state<Diagnostic[]>([]);
	let leanViewStatus = $state<LeanViewStatus>('idle');
	let leanViewDiagnostics = $state<Diagnostic[]>([]);
	let inspection = $state<DocumentInspection | null>(null);
	let goalAt = $state<GoalAtResult | null>(null);
	let goalLoading = $state(false);
	let cursorPos = $state<{ line: number; character: number }>({ line: 0, character: 0 });
	let hoveredHybridLine = $state<number | null>(null);

	let leanEditor = $state<LeanEditor>();
	let englishEditor = $state<EnglishEditor>();
	let fileInput = $state<HTMLInputElement>();

	// Resizable pane widths (matching LevelLayout)
	let workspaceWidth = $state(0);
	let splitLeftWidth = $state<number>();
	let contextWidth = $state<number>();
	let splitStart = { left: 0, total: 0 };
	let ctxStart = { right: 0, total: 0 };
	let leftPaneEl = $state<HTMLDivElement>();
	let contextPaneEl = $state<HTMLElement>();

	const hybridErrorCount = $derived(leanDiagnostics.filter((d) => d.severity === 1).length);
	const leanViewErrorCount = $derived(leanViewDiagnostics.filter((d) => d.severity === 1).length);
	// ✓ badge in every view is computed strictly from Lean's VerificationSummary (formally proved predicate)
	const disallowedAxiomList = $derived(
		(inspection?.declarations ?? []).flatMap((d) => d.verification?.disallowedAxioms ?? [])
	);
	const hybridVerified = $derived(
		hybridErrorCount === 0 &&
			(leanStatus === 'Done' || leanStatus === 'Ready') &&
			hybrid.structuredFromLean &&
			Boolean(inspection?.declarations.length) &&
			inspection!.declarations.every((d) => d.verification?.status === 'verified')
	);
	const leanViewVerified = $derived(
		leanViewErrorCount === 0 && hybrid.structuredFromLean && leanViewStatus === 'verified'
	);

	// Document view status (strictly reflects the hybrid/English document's own verification)
	const docHasErrors = $derived(hybridErrorCount > 0);
	const docStatus = $derived(
		docHasErrors
			? 'Needs fix'
			: disallowedAxiomList.length > 0
				? `Disallowed axiom: ${disallowedAxiomList[0]}`
				: hybridVerified
					? 'Verified'
					: leanStatus === 'Done' || leanStatus === 'Ready'
						? 'Ready'
						: leanStatus
	);

	// Active toolbar status: ✓ Verified ONLY when the active view(s)' OWN content checked cleanly
	const errorCount = $derived(
		viewMode === 'document'
			? hybridErrorCount
			: viewMode === 'code'
				? leanViewErrorCount
				: hybridErrorCount + leanViewErrorCount
	);
	const hasErrors = $derived(
		errorCount > 0 || (viewMode !== 'document' && leanViewStatus === 'error')
	);
	const toolbarStatus = $derived.by(() => {
		if (hasErrors) return 'Needs fix';
		if (viewMode === 'document') return docStatus;
		if (viewMode === 'code') {
			if (leanViewVerified) return 'Verified';
			if (leanViewStatus === 'checking') return 'Checking…';
			return hybrid.declarations.length === 0 && (leanStatus === 'Done' || leanStatus === 'Ready')
				? 'Ready'
				: 'Unchecked';
		}
		// Split mode: require BOTH hybrid and generated Lean view to verify cleanly
		if (hybridVerified && leanViewVerified) return 'Verified';
		if (leanStatus === 'Checking…' || leanViewStatus === 'checking') return 'Checking…';
		return hybrid.declarations.length === 0 && (leanStatus === 'Done' || leanStatus === 'Ready')
			? 'Ready'
			: 'Unchecked';
	});

	// Build always-on preview metadata (per-step fold buttons + hover atoms) for Distill view
	const previewMeta = $derived.by((): LivePreviewMeta => buildPreviewMeta(hybrid, englishProj, handleToggleExpand, handleToggleDetailExpand, handleResolveAtom));

	// Build always-on hover atoms for Lean view
	const leanHoverAtomsByLine = $derived.by((): Map<number, AtomInfo[]> => {
		const map = new Map<number, AtomInfo[]>();
		for (let vl = 0; vl < leanProj.owners.length; vl++) {
			const owner = leanProj.owners[vl];
			if (owner.declIdx === undefined) continue;
			const decl = hybrid.declarations[owner.declIdx];
			if (!decl) continue;
			if (owner.kind === 'header' && decl.statementRichText) {
				map.set(vl, extractAtomsFromRichText(decl.statementRichText));
			} else if (owner.kind === 'step' && owner.stepIdx !== undefined) {
				const st = decl.steps[owner.stepIdx];
				if (st?.richText) {
					map.set(vl, extractAtomsFromRichText(st.richText));
				}
			}
		}
		return map;
	});

	// Bidirectional hover (or cursor in Split mode) highlight spans
	const activeHighlightLine = $derived(
		hoveredHybridLine !== null ? hoveredHybridLine : viewMode === 'split' ? cursorPos.line : null
	);
	const highlightedEnglishLines = $derived(
		activeHighlightLine !== null ? (englishProj.hybridToViewLines.get(activeHighlightLine) ?? []) : []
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

	let goalTimer: ReturnType<typeof setTimeout> | undefined;
	let goalReqSeq = 0;

	function refreshGoalAt(hybridLine: number, character: number, immediate = false) {
		clearTimeout(goalTimer);
		const run = async () => {
			if (!leanEditor) return;
			const seq = ++goalReqSeq;
			goalLoading = true;
			const res = await leanEditor.goalAt(hybridLine, character);
			if (seq !== goalReqSeq) return;
			goalLoading = false;
			if (res) goalAt = res;
		};
		if (immediate) void run();
		else goalTimer = setTimeout(() => void run(), 110);
	}

	let lastEditAt = 0;

	let lastSentHybridSource = SAMPLES[initialSampleKey].code;

	function pushHybridAndSync(nextDoc: typeof hybrid) {
		const nextSerialized = serializeHybrid(nextDoc);
		if (nextSerialized === lastSentHybridSource) {
			return;
		}
		lastSentHybridSource = nextSerialized;
		const now = Date.now();
		// Coalesce rapid character-by-character typing (<350ms) when structure is unchanged
		if (
			now - lastEditAt < 350 &&
			history.past.length > 0 &&
			nextDoc.declarations.length === history.present.declarations.length &&
			nextDoc.declarations.every((d, i) => d.steps.length === history.present.declarations[i]?.steps.length)
		) {
			history = { ...history, present: nextDoc, future: [] };
		} else {
			history = pushHybridHistory(history, nextDoc);
		}
		lastEditAt = now;
		leanEditor?.sendToLean(serializeHybrid(history.present));
	}

	function handleEnglishUserEdit(nextEnglishText: string) {
		const nextDoc = applyViewEdit(hybrid, 'english', englishProj, nextEnglishText);
		if (nextDoc === hybrid) return;
		pushHybridAndSync(nextDoc);
	}

	function handleLeanUserEdit(nextLeanText: string) {
		const nextDoc = applyViewEdit(hybrid, 'lean', leanProj, nextLeanText);
		if (nextDoc === hybrid) return;
		pushHybridAndSync(nextDoc);
	}

	function handleUndo() {
		const prev = undoHybridHistory(history);
		if (!prev) return;
		lastEditAt = 0;
		history = prev;
		lastSentHybridSource = serializeHybrid(history.present);
		englishEditor?.setDisplayedCode(projectView(history.present, 'english').text);
		leanEditor?.sendToLean(lastSentHybridSource);
	}

	function handleRedo() {
		const next = redoHybridHistory(history);
		if (!next) return;
		lastEditAt = 0;
		history = next;
		lastSentHybridSource = serializeHybrid(history.present);
		englishEditor?.setDisplayedCode(projectView(history.present, 'english').text);
		leanEditor?.sendToLean(lastSentHybridSource);
	}

	function mapExpandedStepsToDetails(steps: import('$lib/lean/client').InteractiveStep[], prefix: string): HybridDetail[] {
		return steps.map((s, idx) => ({
			id: s.id || `${prefix}_exp_${idx}`,
			kind: s.kind || 'detail',
			summary: s.englishSource ?? '',
			englishText: (s.englishSource ?? '').trim() || s.leanSource || '',
			leanTactic: s.leanSource ?? '',
			hasExpansion: Boolean(s.hasExpansion),
			expanded: false,
			richText: s.text
		}));
	}

	function handleToggleExpand(stepId: string) {
		let targetDeclName = '';
		let targetStep: (typeof history.present.declarations)[number]['steps'][number] | undefined;
		for (const d of history.present.declarations) {
			const found = d.steps.find((s) => s.id === stepId);
			if (found) {
				targetDeclName = d.declName;
				targetStep = found;
				break;
			}
		}
		if (targetStep && !targetStep.expanded && targetStep.hasExpansion && targetStep.details.length === 0 && targetStep.leanStepId && leanEditor) {
			const declName = targetDeclName;
			const leanStepId = targetStep.leanStepId;
			void leanEditor.expandStep(declName, leanStepId).then((expandedSteps) => {
				if (expandedSteps.length > 0) {
					history = {
						...history,
						present: setStepExpansionDetails(history.present, stepId, mapExpandedStepsToDetails(expandedSteps, stepId))
					};
				}
			});
		}
		const nextPresent = toggleStepExpanded(history.present, stepId);
		history = {
			...history,
			present: nextPresent
		};
		englishEditor?.setDisplayedCode(projectView(nextPresent, 'english').text);
	}

	function handleToggleDetailExpand(stepId: string, detailId: string) {
		let targetDeclName = '';
		let targetDet: HybridDetail | undefined;
		const findDet = (arr: HybridDetail[]): HybridDetail | undefined => {
			for (const d of arr) {
				if (d.id === detailId) return d;
				if (d.children) {
					const f = findDet(d.children);
					if (f) return f;
				}
			}
			return undefined;
		};
		for (const d of history.present.declarations) {
			const st = d.steps.find((s) => s.id === stepId);
			if (st) {
				targetDeclName = d.declName;
				targetDet = findDet(st.details);
				break;
			}
		}
		if (targetDet && !targetDet.expanded && targetDet.hasExpansion && (!targetDet.children || targetDet.children.length === 0) && leanEditor) {
			const declName = targetDeclName;
			void leanEditor.expandStep(declName, detailId).then((expandedSteps) => {
				if (expandedSteps.length > 0) {
					history = {
						...history,
						present: setStepExpansionDetails(history.present, stepId, mapExpandedStepsToDetails(expandedSteps, detailId), detailId)
					};
				}
			});
		}
		const nextPresent = toggleDetailExpanded(history.present, stepId, detailId);
		history = {
			...history,
			present: nextPresent
		};
		englishEditor?.setDisplayedCode(projectView(nextPresent, 'english').text);
	}

	async function handleResolveAtom(atom: AtomInfo): Promise<AtomInfo | null> {
		if (!leanEditor || !atom.leanName) return null;
		return leanEditor.resolveAtom(atom.kind, atom.leanName, atom.title);
	}

	function findNearestMappedViewLine(map: Map<number, number[]>, hLine: number): number | undefined {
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

	function handleInspection(nextInspection: DocumentInspection | null) {
		clearTimeout(deferredInspectTimer);
		const elapsed = lastEditAt > 0 ? Date.now() - lastEditAt : 9999;
		if (elapsed < 250) {
			deferredInspectTimer = setTimeout(() => handleInspection(nextInspection), 260 - elapsed);
			return;
		}
		inspection = nextInspection;
		const reconciled = reconcileInspection(history.present, nextInspection, leanDiagnostics);
		history = { ...history, present: reconciled };
		refreshGoalAt(cursorPos.line, cursorPos.character, true);
	}

	function handleDiagnostics(diags: Diagnostic[]) {
		leanDiagnostics = diags;
		// Only reconcile diagnostics without overwriting steps using a stale inspection
		if (diags.length > 0 || inspection !== null) {
			const reconciled = reconcileInspection(
				history.present,
				serializeHybrid(history.present) === lastSentHybridSource ? inspection : null,
				diags
			);
			history = { ...history, present: reconciled };
		}
	}

	function handleEnglishCursor(pos: { line: number; character: number }) {
		const hybridLine = englishProj.viewToHybridLine[pos.line] ?? pos.line;
		cursorPos = { line: hybridLine, character: pos.character };
		refreshGoalAt(hybridLine, pos.character);
	}

	function handleLeanCursor(pos: { line: number; character: number }) {
		const hybridLine = leanProj.viewToHybridLine[pos.line] ?? pos.line;
		cursorPos = { line: hybridLine, character: pos.character };
		refreshGoalAt(hybridLine, pos.character);
	}

	function handleHoverEnglishLine(viewLine: number | null) {
		hoveredHybridLine = viewLine === null ? null : (englishProj.viewToHybridLine[viewLine] ?? null);
	}

	function handleHoverLeanLine(viewLine: number | null) {
		hoveredHybridLine = viewLine === null ? null : (leanProj.viewToHybridLine[viewLine] ?? null);
	}

	function loadSource(src: string) {
		lastEditAt = 0;
		inspection = null;
		goalAt = null;
		leanDiagnostics = [];
		leanViewStatus = 'idle';
		leanViewDiagnostics = [];
		lastDispatchedLeanViewText = '';
		hoveredHybridLine = null;
		history = createHybridHistory(parseHybridDocument(src));
		lastSentHybridSource = serializeHybrid(history.present);
		leanEditor?.sendToLean(lastSentHybridSource);
	}

	function handleSampleChange() {
		const sample = SAMPLES[selectedSample];
		if (sample) loadSource(sample.code);
	}

	function openGuideExamples() {
		selectedSample = 'syntax-guide-examples';
		loadSource(SAMPLES['syntax-guide-examples'].code);
		showGuide = false;
	}

	async function handleFileLoad(e: Event) {
		const input = e.currentTarget as HTMLInputElement;
		const file = input.files?.[0];
		if (!file) return;
		loadSource(await file.text());
		input.value = '';
	}

	function deduplicateDiagnostics(diags: Diagnostic[]): Diagnostic[] {
		const seen = new Set<string>();
		const out: Diagnostic[] = [];
		for (const d of diags) {
			const key = `${d.range.start.line}:${d.severity}:${d.message.trim()}`;
			if (!seen.has(key)) {
				seen.add(key);
				out.push(d);
			}
		}
		return out;
	}

	const uniqueDiagnostics = $derived(deduplicateDiagnostics(leanDiagnostics));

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
					range: {
						start: { line: startLine, character: lead },
						end: { line: startLine, character: Math.min(lineText.length, Math.max(lead + 1, lineText.trimEnd().length)) }
					}
				});
			} else {
				const endMapped = Math.max(startLine, d.range.end ? (map.get(d.range.end.line)?.[0] ?? startLine) : startLine);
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

	const mappedLeanDiagnostics = $derived(mapDiagnosticsToView(uniqueDiagnostics, leanProj.hybridToViewLines, leanProj.lines, false));
	const mappedEnglishDiagnostics = $derived(mapDiagnosticsToView(uniqueDiagnostics, englishProj.hybridToViewLines, englishProj.lines, true));

	let leanViewTimer: ReturnType<typeof setTimeout> | undefined;
	let lastDispatchedLeanViewText = '';

	// Independently elaborate the generated Lean view in the background whenever it settles
	$effect(() => {
		const editorRef = leanEditor;
		const leanText = leanProj.text;
		const ready =
			hybrid.structuredFromLean &&
			hybrid.declarations.length > 0 &&
			(leanStatus === 'Done' || leanStatus === 'Ready') &&
			!leanText.includes('-- [translating]');

		clearTimeout(leanViewTimer);
		if (!editorRef || !ready) {
			if (leanText !== lastDispatchedLeanViewText || !hybrid.structuredFromLean) {
				leanViewStatus = 'idle';
				leanViewDiagnostics = [];
			}
			return;
		}
		if (leanText === lastDispatchedLeanViewText && leanViewStatus !== 'idle') {
			return;
		}
		leanViewStatus = 'checking';
		leanViewTimer = setTimeout(() => {
			lastDispatchedLeanViewText = leanText;
			editorRef.verifyLeanView(leanText);
		}, 140);
	});

	// Expose read-only inspection / undo hook for automated browser verification
	onMount(() => {
		(window as unknown as Record<string, unknown>).__distill = {
			getHybridSource: () => serializeHybrid(history.present),
			getHybridSteps: () =>
				history.present.declarations.flatMap((d) =>
					d.steps.map((s) => ({
						id: s.id,
						origin: s.origin,
						rawLines: s.rawLines,
						nestingDepth: s.nestingDepth,
						unresolved: s.unresolved,
						detailsCount: s.details.length,
						expanded: s.expanded
					}))
				),
			isStructuredFromLean: () => hybrid.structuredFromLean,
			getEnglishText: () => englishProj.text,
			getLeanText: () => leanProj.text,
			getStatus: () => leanStatus,
			getToolbarStatus: () => toolbarStatus,
			getLeanViewStatus: () => leanViewStatus,
			getLeanViewDiagnostics: () => leanViewDiagnostics,
			getInspection: () => inspection,
			getDiagnostics: () => leanDiagnostics,
			loadSource,
			undo: handleUndo,
			redo: handleRedo
		};
	});

	onDestroy(() => {
		clearTimeout(goalTimer);
		clearTimeout(leanViewTimer);
	});
</script>

<svelte:window
	onkeydown={(e) => {
		if (e.key === 'Escape' && showGuide) showGuide = false;
	}}
/>

<svelte:head>
	<title>Distill · Proof Document</title>
</svelte:head>

<div class="workbench">
	<header class="toolbar">
		<div class="toolbar-left">
			<a class="brand-logo" href="/" aria-label="Distill"><img src={logo} alt="Distill" width="75" height="26" /></a>
			<select
				class="sample-select"
				aria-label="Choose a sample proof"
				bind:value={selectedSample}
				onchange={handleSampleChange}
			>
				{#each Object.entries(SAMPLES) as [key, sample] (key)}
					<option value={key}>{sample.label}</option>
				{/each}
			</select>
			<input
				bind:this={fileInput}
				type="file"
				accept=".lean,.txt"
				hidden
				onchange={handleFileLoad}
			/>
			<button type="button" class="tool-btn" onclick={() => fileInput?.click()}>Load .lean</button>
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
				title={hasErrors ? `${errorCount} error${errorCount === 1 ? '' : 's'} — click Context to inspect` : toolbarStatus}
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
			<button
				type="button"
				class="tool-btn theme-toggle"
				onclick={toggleTheme}
				title="Switch Light / Dark theme"
				aria-label="Toggle Light and Dark theme"
			>
				{theme === 'dark' ? '☀' : '☾'}
			</button>
			<button
				type="button"
				class="tool-btn context-toggle"
				class:active={showContext}
				class:has-errors={hasErrors}
				onclick={() => (showContext = !showContext)}
			>
				Context
				{#if errorCount > 0}
					<span class="err-badge">{errorCount}</span>
				{/if}
			</button>
		</div>
	</header>

	{#if showGuide}
		<div class="guide-popover" role="dialog" aria-label="English proof syntax guide">
			<div class="guide-header">
				<div class="guide-title-row">
					<strong>English Proof Syntax Guide</strong>
					<button type="button" class="guide-examples-btn" onclick={openGuideExamples}>
						Open live examples document →
					</button>
				</div>
				<button type="button" class="guide-close" onclick={() => (showGuide = false)} aria-label="Close guide">×</button>
			</div>
			<div class="guide-grid">
				<div>
					<h4>Declarations, introductions &amp; witnesses</h4>
					<code>distill theorem &lt;title&gt;</code> · <code>Let A and B be sets.</code> · <code>Then ...</code> · <code>proof</code><br/>
					<code>Let x ∈ A.</code> · <code>Choose x such that P.</code> · <code>Suppose for contradiction that P.</code>
				</div>
				<div>
					<h4>Claims, automation &amp; named laws</h4>
					<code>Then P.</code> / <code>Therefore Q.</code> (bounded automation checks current facts)<br/>
					<code>Since P, Q by the definition of ...</code> · <code>by distributivity</code> / <code>absorption</code> / <code>commutativity</code> (with <code>import Distill.Library.Sets</code>)
				</div>
				<div>
					<h4>Local lemmas</h4>
					<code>Observe that for any sets X and Y, P : &lt;proof&gt;.</code><br/>
					<code>Applying this inclusion to (A, B) gives ...</code>
				</div>
				<div>
					<h4>Adverbs, link words &amp; parentheticals</h4>
					Adverbs: <code>Clearly,</code> <code>Certainly,</code> <code>Immediately,</code> <code>Again,</code> <code>Directly,</code> …<br/>
					Links: <code>so</code>, <code>hence</code>, <code>thus</code>, <code>whence</code>, <code>gives</code>, <code>yields</code>, <code>which means</code><br/>
					Parentheticals: <code>(by reflexivity)</code>, <code>(giving x ∈ A ∪ B)</code>, <code>(by the definition of ...)</code>
				</div>
				<div>
					<h4>Cases, directions &amp; branching</h4>
					Headers: <code>(⇒)</code> <code>(⇐)</code> <code>Case 1:</code> <code>For the reverse inclusion,</code> <code>Conversely,</code><br/>
					<code>Either P, in which case ..., or Q, in which case ...</code>
				</div>
				<div>
					<h4>Definitions, induction &amp; Unicode</h4>
					<code>distill inductive</code> · <code>distill def ... notation "⊞" in LaTeX "..."</code><br/>
					<code>By induction on n.</code> · <code>Base case:</code> · <code>Inductive step:</code><br/>
					<span class="guide-tip">Shortcuts: <code>\in</code> ∈, <code>\sub</code> ⊆, <code>\cap</code> ∩, <code>\cup</code> ∪, <code>\empty</code> ∅, <code>\not</code> ¬, <code>\exists</code> ∃</span>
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
				style:flex={viewMode === 'split' && splitLeftWidth
					? `0 0 ${splitLeftWidth}px`
					: undefined}
				bind:this={leftPaneEl}
			>
				<LeanEditor
					bind:this={leanEditor}
					value={leanProj.text}
					initialLspSource={hybridSource}
					highlightedSpans={highlightedLeanSpans}
					hoverAtomsByLine={leanHoverAtomsByLine}
					mappedDiagnostics={mappedLeanDiagnostics}
					{leanViewStatus}
					{leanViewDiagnostics}
					onstatus={(s) => (leanStatus = s)}
					ondiagnostics={handleDiagnostics}
					onleanviewstatus={(s) => (leanViewStatus = s)}
					onleanviewdiagnostics={(d) => (leanViewDiagnostics = d)}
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
						splitLeftWidth = Math.max(240, Math.min(splitStart.total - 280, splitStart.left + delta));
					}}
				/>
			{/if}

			{#if viewMode !== 'code'}
				<div class="pane doc-pane" id="doc-pane" class:fullscreen={viewMode === 'document' && !showContext}>
					<EnglishEditor
						bind:this={englishEditor}
						code={englishProj.text}
						status={docStatus}
						hasErrors={docHasErrors}
						{previewMeta}
						highlightedLines={highlightedEnglishLines}
						diagnostics={mappedEnglishDiagnostics}
						showHeader={false}
						onuseredit={handleEnglishUserEdit}
						oncursor={handleEnglishCursor}
						onhoverline={handleHoverEnglishLine}
						onscrollline={handleEnglishScrollLine}
						onundo={handleUndo}
						onredo={handleRedo}
					/>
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
						langMode={viewMode === 'document' ? 'english' : viewMode === 'code' ? 'lean' : 'both'}
					/>
				</section>

				<section class="panel-chrome diagnostics-slot" aria-label="Diagnostics">
					<div class="chrome-header">
						<h2>Diagnostics</h2>
					</div>
					<div class="chrome-body">
						<LeanResults
							status={viewMode === 'code' ? (leanViewStatus === 'verified' ? 'Done' : leanViewStatus) : leanStatus}
							diagnostics={viewMode === 'code' ? leanViewDiagnostics : uniqueDiagnostics.length > 0 ? uniqueDiagnostics : leanViewDiagnostics}
							onselect={(line, ch) => {
								if (viewMode === 'code' || (uniqueDiagnostics.length === 0 && leanViewDiagnostics.length > 0)) {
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
		height: calc(100vh - 3.5rem);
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

	.brand-logo {
		display: inline-flex;
		align-items: center;
		margin-right: var(--space-2);
		flex-shrink: 0;
	}

	.brand-logo img {
		display: block;
		width: auto;
		height: 1.65rem;
		image-rendering: pixelated;
	}

	:global(:root[data-theme='dark']) .brand-logo img {
		filter: brightness(1.45);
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

	.tool-btn {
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

	.err-badge {
		display: inline-flex;
		align-items: center;
		justify-content: center;
		min-width: 17px;
		height: 17px;
		padding: 0 4px;
		border-radius: 999px;
		background: var(--color-error, #b91c1c);
		color: #fff;
		font-size: 0.7rem;
		font-weight: 700;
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
		transition: background 120ms ease, border-color 120ms ease, color 120ms ease;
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

	:global([data-theme='dark']) .guide-examples-btn { color: #93c5fd; border-color: #60a5fa; background: rgba(96, 165, 250, 0.14); }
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
