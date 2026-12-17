<script lang="ts">
	import { onDestroy, untrack } from 'svelte';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import LeanResults from '$lib/components/LeanResults.svelte';
	import ProjectExplorer from '$lib/components/ProjectExplorer.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import ProofView from '$lib/components/ProofView.svelte';
	import type {
		ApplyEnglishStepResult,
		ComposedDeclKind,
		Diagnostic,
		DocumentInspection,
		EnglishSuggestion,
		GoalAtResult,
		GoalContext,
		InteractiveDecl,
		InteractiveStep,
		LineTranslation,
		RpcSpan
	} from '$lib/lean/client';

	type Sample = {
		id: string;
		label: string;
		code: string;
	};

	const SAMPLES: Sample[] = [
		{
			id: 'demo-english-authoring',
			label: 'Demo levels (try English typewriter)',
			code: `import Distill
open Distill

/-!
Set Intersection and Subsets.

Click into any theorem below and use the English proof typewriter to write steps in plain English,
pick a quick move, or edit Lean directly on the left.
-/

theorem inter_subset_left {α : Type} (A B : Set α) : A ∩ B ⊆ A := by
  intro x hx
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

	let selectedSample = $state(SAMPLES[0].id);
	let code = $state(SAMPLES[0].code);
	let langMode = $state<'both' | 'english' | 'lean'>('both');
	let explorerOpen = $state(false);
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
	let syncScroll = $state(true);
	let loadedFileName = $state<string | null>(null);

	// Bidirectional English authoring state (sandbox-only)
	let suggestions = $state<EnglishSuggestion[]>([]);
	let typewriterGoal = $state<GoalContext | null>(null);
	let typewriterBusy = $state(false);
	let lastEnglishResult = $state<ApplyEnglishStepResult | null>(null);
	let syncConflictNotice = $state<string | null>(null);
	// Plain non-reactive revision counters (never trigger $effect loops)
	let leanRevision = 0;
	let pendingEnglishRevision: number | null = null;
	let pendingEditTarget: {
		mode: 'insert' | 'replace';
		line: number;
		endLine?: number;
		character: number;
	} | null = null;

	let leanEditor = $state<LeanEditor>();
	let proofView = $state<ProofView>();
	let fileInput = $state<HTMLInputElement>();

	const highlightedSpans = $derived(
		hoveredSpans.length > 0 ? hoveredSpans : (selectedStep?.leanSpans ?? [])
	);

	const activeGoal = $derived(
		typewriterGoal ?? goalAt?.goalsAfter[0] ?? goalAt?.goalsBefore[0] ?? null
	);

	let goalTimer: ReturnType<typeof setTimeout> | undefined;
	let goalReqSeq = 0;
	let suggestSeq = 0;

	/** Find the best 0-based line & column to target inside a proof declaration (preferring `sorry`). */
	function targetLineForDecl(decl: InteractiveDecl): {
		line: number;
		character: number;
		isSorry: boolean;
	} {
		const lines = code.split('\n');
		const start = Math.max(0, decl.span.startLine);
		const end = Math.min(lines.length - 1, decl.span.endLine);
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

	async function refreshSuggestionsAt(line: number, character = 0) {
		if (!leanEditor) return;
		const seq = ++suggestSeq;
		const res = await leanEditor.suggestEnglishSteps(line, character, '');
		if (seq !== suggestSeq || !res) return;
		suggestions = res.suggestions;
		typewriterGoal = res.goal;
	}

	function refreshGoalAt(line: number, character: number, immediate = false) {
		clearTimeout(goalTimer);
		const run = async () => {
			if (!leanEditor) return;
			const seq = ++goalReqSeq;
			goalLoading = true;
			const [res] = await Promise.all([
				leanEditor.goalAt(line, character),
				refreshSuggestionsAt(line, character)
			]);
			if (seq !== goalReqSeq) return;
			goalLoading = false;
			if (res) goalAt = res;
		};
		if (immediate) void run();
		else goalTimer = setTimeout(() => void run(), 120);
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

	function handleFocusDecl(decl: InteractiveDecl) {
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
		chosenCandidateId?: string
	): Promise<boolean> {
		if (!leanEditor || typewriterBusy) return false;
		const fallbackTarget = targetLineForDecl(decl);
		const useEditTarget = chosenCandidateId !== undefined && pendingEditTarget !== null;
		const targetLine = useEditTarget ? pendingEditTarget!.line : fallbackTarget.line;
		const targetEndLine = useEditTarget ? pendingEditTarget!.endLine : undefined;
		const targetChar = useEditTarget ? pendingEditTarget!.character : fallbackTarget.character;
		const targetMode = useEditTarget ? pendingEditTarget!.mode : 'insert';
		typewriterBusy = true;
		syncConflictNotice = null;
		const startRev = leanRevision;
		try {
			const res = await leanEditor.applyEnglishStep({
				english,
				line: targetLine,
				endLine: targetEndLine,
				character: targetChar,
				mode: targetMode,
				selectedCandidateId: chosenCandidateId
			});
			if (!res) return false;
			if (leanRevision !== startRev) {
				syncConflictNotice =
					'Lean source changed while translating your English step. Review and re-apply if needed.';
				return false;
			}
			lastEnglishResult = res;
			if (res.intent.elaboration.kind === 'ambiguous') {
				pendingEnglishRevision = leanRevision;
				if (!useEditTarget) pendingEditTarget = null;
				return false;
			}
			pendingEnglishRevision = null;
			pendingEditTarget = null;
			if (res.updatedLean !== null) {
				code = res.updatedLean;
				const totalLines = res.updatedLean.split('\n').length;
				const nextLine =
					fallbackTarget.isSorry || targetMode === 'replace'
						? Math.min(targetLine, totalLines - 1)
						: Math.min(targetLine + 1, totalLines - 1);
				cursorPos = { line: nextLine, character: 2 };
				if (res.intent.elaboration.kind === 'elaborated') {
					lastEnglishResult = null;
					return true;
				}
			}
			return false;
		} finally {
			typewriterBusy = false;
		}
	}

	async function handleInsertGap(decl: InteractiveDecl) {
		await handleSubmitEnglishStep(decl, 'TODO');
	}

	async function handleEditStep(step: InteractiveStep, newEnglish: string) {
		if (!leanEditor || typewriterBusy) return;
		const span = step.leanSpans[0];
		if (!span) return;
		typewriterBusy = true;
		try {
			const res = await leanEditor.applyEnglishStep({
				english: newEnglish,
				line: span.startLine,
				endLine: span.endLine,
				character: span.startChar,
				mode: 'replace'
			});
			if (!res) return;
			lastEnglishResult = res;
			if (res.intent.elaboration.kind === 'ambiguous') {
				pendingEnglishRevision = leanRevision;
				pendingEditTarget = {
					mode: 'replace',
					line: span.startLine,
					endLine: span.endLine,
					character: span.startChar
				};
			} else if (res.updatedLean !== null) {
				pendingEnglishRevision = null;
				pendingEditTarget = null;
				code = res.updatedLean;
				cursorPos = { line: span.startLine, character: span.startChar };
				if (res.intent.elaboration.kind === 'elaborated') {
					lastEnglishResult = null;
				}
			}
		} finally {
			typewriterBusy = false;
		}
	}

	function handleDeleteStep(step: InteractiveStep) {
		const span = step.leanSpans[0];
		if (!span) return;
		const lines = code.split('\n');
		const start = Math.max(0, span.startLine);
		const end = Math.min(lines.length - 1, span.endLine);
		const curLine = lines[start] ?? '';
		const prevLine = lines[start - 1] ?? '';
		const nextLine = lines[end + 1] ?? '';
		const bulletMatch = curLine.match(/^(\s*)([·.])\s+/);
		const wouldEmptyBy = /:=\s*by\s*$/.test(prevLine) && nextLine.trim() === '';
		if (bulletMatch) {
			lines.splice(start, end - start + 1, `${bulletMatch[1]}${bulletMatch[2]} sorry`);
		} else if (wouldEmptyBy) {
			lines.splice(start, end - start + 1, '  sorry');
		} else {
			lines.splice(start, end - start + 1);
		}
		code = lines.join('\n');
		selectedStep = null;
	}

	async function handleComposeDecl(
		kind: ComposedDeclKind,
		name: string,
		statement: string,
		extra: string
	) {
		if (!leanEditor) return;
		const res = await leanEditor.composeEnglishDecl({ kind, name, statement, extra });
		if (!res || !res.leanCode) return;
		const trimmed = code.trimEnd();
		const nextCode = `${trimmed}\n\n${res.leanCode}\n`;
		code = nextCode;
		const lastLine = nextCode.split('\n').length - 2;
		cursorPos = { line: Math.max(0, lastLine), character: 2 };
		if (langMode !== 'english') {
			leanEditor.goTo(Math.max(0, lastLine), 2);
		}
	}

	function applySample(id: string) {
		selectedSample = id;
		const sample = SAMPLES.find((s) => s.id === id);
		if (!sample) return;
		loadedFileName = null;
		activeProjectPath = null;
		selectedStep = null;
		hoveredSpans = [];
		lastEnglishResult = null;
		syncConflictNotice = null;
		code = sample.code;
	}

	function handleSelectProjectFile(path: string, content: string) {
		activeProjectPath = path;
		loadedFileName = path;
		selectedStep = null;
		hoveredSpans = [];
		lastEnglishResult = null;
		syncConflictNotice = null;
		code = content;
	}

	async function handleFileUpload(event: Event) {
		const input = event.currentTarget as HTMLInputElement;
		const file = input.files?.[0];
		if (!file) return;
		const text = await file.text();
		loadedFileName = file.name;
		activeProjectPath = null;
		selectedStep = null;
		hoveredSpans = [];
		lastEnglishResult = null;
		syncConflictNotice = null;
		code = text;
		input.value = '';
	}

	// Track Lean document revisions without reactive self-dependency loops.
	$effect(() => {
		void code;
		untrack(() => {
			leanRevision += 1;
			if (pendingEnglishRevision !== null && leanRevision !== pendingEnglishRevision) {
				lastEnglishResult = null;
				pendingEnglishRevision = null;
				pendingEditTarget = null;
				syncConflictNotice = 'Lean source updated; cleared pending English disambiguation.';
			}
		});
	});

	onDestroy(() => clearTimeout(goalTimer));
</script>

<svelte:head><title>Lean Proof Reader & Sandbox · Distill</title></svelte:head>

<main class="reader-page">
	<header class="top-bar">
		<div class="title-group">
			<h1 class="display">Lean reader &amp; sandbox</h1>
			<p class="muted">
				Read, edit, and write proofs in Lean or plain English with live verification, hover
				definitions, and full Lean project exploration.
			</p>
		</div>

		<div class="controls">
			<button
				type="button"
				class="button small"
				class:active-toggle={explorerOpen}
				aria-expanded={explorerOpen}
				onclick={() => (explorerOpen = !explorerOpen)}
			>
				{explorerOpen ? 'Hide project' : 'Project files'}
			</button>

			<label class="sample-picker">
				<span class="sr-only">Sample proof</span>
				<select
					value={selectedSample}
					onchange={(e) => applySample(e.currentTarget.value)}
					aria-label="Load a sample Lean proof"
				>
					{#each SAMPLES as sample (sample.id)}
						<option value={sample.id}>{sample.label}</option>
					{/each}
				</select>
			</label>

			<button type="button" class="button small" onclick={() => fileInput?.click()}>
				Load .lean
			</button>
			<input
				bind:this={fileInput}
				type="file"
				accept=".lean,.txt"
				class="sr-only"
				onchange={handleFileUpload}
			/>

			<div class="mode-switch" role="group" aria-label="Language view">
				<button
					type="button"
					class:active={langMode === 'both'}
					onclick={() => (langMode = 'both')}
				>
					Both
				</button>
				<button
					type="button"
					class:active={langMode === 'english'}
					onclick={() => (langMode = 'english')}
				>
					English
				</button>
				<button
					type="button"
					class:active={langMode === 'lean'}
					onclick={() => (langMode = 'lean')}
				>
					Lean
				</button>
			</div>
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

	<div class="workspace" class:has-explorer={explorerOpen}>
		{#if explorerOpen}
			<aside class="panel explorer-pane" aria-label="Lean project explorer">
				<ProjectExplorer activePath={activeProjectPath} onselectFile={handleSelectProjectFile} />
			</aside>
		{/if}

		<div class="main-area mode-{langMode}">
			<!-- Keep LeanEditor mounted in English-only mode (hidden) so the Lean RPC session stays live -->
			<div class="editor-pane" class:hidden={langMode === 'english'}>
				<LeanEditor
					bind:this={leanEditor}
					bind:value={code}
					{highlightedSpans}
					onstatus={(nextStatus) => (status = nextStatus)}
					ondiagnostics={(nextDiags) => (diagnostics = nextDiags)}
					oninspection={(nextInspection) => {
						inspection = nextInspection;
						translationError = nextInspection === null;
						translatedLines = nextInspection?.lines ?? [];
						if (nextInspection) {
							const proofDecls = nextInspection.declarations.filter(
								(d) =>
									![
										'Passage',
										'Note',
										'Definition',
										'Structure',
										'Inductive',
										'Axiom',
										'Concept',
										'Notation'
									].includes(d.role)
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
					onscrollline={(line) => {
						if (syncScroll && langMode === 'both') proofView?.scrollToLeanLine(line);
					}}
				/>
			</div>

			{#if langMode !== 'lean'}
				<section class="panel proof-pane" aria-labelledby="sandbox-proof">
					<ProofView
						bind:this={proofView}
						bind:syncScroll
						showSyncScroll={langMode === 'both'}
						editableEnglish={true}
						showLeanPreview={langMode !== 'english'}
						{activeGoal}
						{suggestions}
						{typewriterBusy}
						{lastEnglishResult}
						heading="English textbook & proof"
						headingId="sandbox-proof"
						{inspection}
						fallbackLines={translatedLines}
						{translationError}
						activeLine={cursorPos.line}
						selectedStepId={selectedStep?.id ?? null}
						onhoverSpans={(spans) => (hoveredSpans = spans)}
						onselectStep={handleSelectStep}
						onscrollLine={(line) => {
							if (syncScroll && langMode === 'both') leanEditor?.scrollToLine(line);
						}}
						onsubmitEnglishStep={(decl, english) => handleSubmitEnglishStep(decl, english)}
						onselectCandidate={(decl, english, cid) => handleSubmitEnglishStep(decl, english, cid)}
						oninsertGap={handleInsertGap}
						oneditStep={handleEditStep}
						ondeleteStep={handleDeleteStep}
						oncomposeDecl={handleComposeDecl}
						onfocusDecl={handleFocusDecl}
						resolveAtom={(kind, leanName, title) =>
							leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
						expandStep={(decl, stepId) =>
							leanEditor?.expandStep(decl, stepId) ?? Promise.resolve([])}
					/>
				</section>
			{/if}
		</div>

		<aside class="inspector-column" aria-label="Proof context and diagnostics">
			<section class="panel context-pane" aria-labelledby="sandbox-context">
				<ProofContext
					{goalAt}
					loading={goalLoading}
					{status}
					{langMode}
					heading="Proof context"
					headingId="sandbox-context"
					resolveAtom={(kind, leanName, title) =>
						leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
				/>
			</section>

			<section class="panel diagnostics-pane" aria-labelledby="sandbox-diagnostics">
				<div class="panel-header">
					<h2 id="sandbox-diagnostics">Diagnostics</h2>
				</div>
				<div class="diagnostics-body">
					<LeanResults
						{status}
						{diagnostics}
						onselect={(line, character) => {
							if (langMode === 'english') langMode = 'both';
							leanEditor?.goTo(line, character);
						}}
					/>
				</div>
			</section>
		</aside>
	</div>
</main>

<style>
	.reader-page {
		display: flex;
		flex-direction: column;
		height: calc(100vh - 4rem);
		max-width: var(--page-width);
		margin: 0 auto;
		padding: var(--space-4) var(--page-gutter);
	}

	.top-bar {
		display: flex;
		flex-wrap: wrap;
		align-items: flex-end;
		justify-content: space-between;
		gap: var(--space-3);
		margin-bottom: var(--space-3);
		padding-bottom: var(--space-3);
		border-bottom: var(--border-width) solid var(--color-border);
	}

	h1 {
		margin: 0 0 2px;
		font-size: var(--text-2xl);
	}

	.title-group p {
		margin: 0;
		font-size: var(--text-sm);
	}

	.controls {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2);
	}

	.active-toggle {
		border-color: var(--color-brand);
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}

	.sample-picker select {
		padding: 5px 10px;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: var(--font-body);
		font-size: var(--text-sm);
	}

	.mode-switch {
		display: inline-flex;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		overflow: hidden;
		background: var(--color-surface-sunken);
	}

	.mode-switch button {
		padding: 5px 10px;
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		font-weight: var(--weight-medium, 500);
		cursor: pointer;
	}

	.mode-switch button + button {
		border-left: 1px solid var(--color-border-subtle);
	}

	.mode-switch button.active {
		background: var(--color-surface);
		color: var(--color-text);
		font-weight: var(--weight-bold);
	}

	.status-strip {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		margin-bottom: var(--space-2);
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
		border-radius: var(--radius);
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

	/* VS Code-style workspace: optional Project Explorer + Lean/English + Proof Context/Diagnostics */
	.workspace {
		flex: 1 1 auto;
		min-height: 0;
		display: grid;
		grid-template-columns: minmax(0, 1.55fr) minmax(20rem, 1fr);
		gap: var(--space-3);
	}

	.workspace.has-explorer {
		grid-template-columns: minmax(13rem, 16rem) minmax(0, 1.55fr) minmax(18rem, 0.95fr);
	}

	.explorer-pane {
		min-width: 0;
		min-height: 0;
	}

	.main-area {
		min-width: 0;
		min-height: 0;
		display: grid;
		grid-template-rows: minmax(0, 1fr);
		gap: var(--space-3);
	}

	.main-area.mode-both {
		grid-template-columns: minmax(0, 1fr) minmax(0, 1fr);
	}

	.main-area.mode-english,
	.main-area.mode-lean {
		grid-template-columns: minmax(0, 1fr);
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

	.inspector-column {
		display: flex;
		flex-direction: column;
		gap: var(--space-3);
		min-width: 0;
		min-height: 0;
	}

	.panel {
		display: flex;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		overflow: hidden;
	}

	.context-pane {
		flex: 1 1 68%;
	}

	.diagnostics-pane {
		flex: 0 1 32%;
		min-height: 6rem;
	}

	.panel-header {
		flex: none;
		padding: var(--space-2) var(--space-3);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
	}

	.panel-header h2 {
		margin: 0;
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
		line-height: 1.4;
	}

	.diagnostics-body {
		flex: 1 1 auto;
		min-height: 0;
		overflow-y: auto;
		padding: var(--space-3);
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

	@media (max-width: 1024px) {
		.reader-page {
			height: auto;
		}
		.workspace,
		.workspace.has-explorer {
			grid-template-columns: 1fr;
		}
		.main-area.mode-both {
			grid-template-columns: 1fr;
		}
		.editor-pane {
			min-height: 22rem;
		}
		.proof-pane {
			min-height: 20rem;
		}
		.context-pane {
			min-height: 16rem;
		}
	}
</style>
