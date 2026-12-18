<script lang="ts">
	import { onDestroy } from 'svelte';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import LeanResults from '$lib/components/LeanResults.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import ProofView from '$lib/components/ProofView.svelte';
	import type {
		Diagnostic,
		DocumentInspection,
		GoalAtResult,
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
			id: 'distill-english',
			label: 'English: subset property of intersection',
			code: `import Distill
open Distill Distill.English

@[distill_name subset property of intersection]
theorem subset_property_of_intersection {α : Type} {A B C : Set α}
    (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.
  Let x ∈ C.
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  Similarly, because C ⊆ B and x ∈ C, we have that x ∈ B by the definition of subset.
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.
`
		},
		{
			id: 'mixed-language',
			label: 'Mixed English + Lean proof',
			code: `import Distill
open Distill Distill.English

theorem mixed_subset_inter {A B C : Set α} (hCA : C ⊆ A) (hCB : C ⊆ B) : C ⊆ A ∩ B := by
  By the definition of subset, it suffices to show that if x ∈ C, x ∈ A ∩ B.
  intro x hx
  Because C ⊆ A and x ∈ C, we have that x ∈ A by the definition of subset.
  have hb : x ∈ B := hCB x hx
  Since x ∈ A and x ∈ B, x ∈ A ∩ B by the definition of intersection.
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
			id: 'incomplete-sorry',
			label: 'Incomplete proof (sorry)',
			code: `import Distill
open Distill

theorem inter_subset_union {α : Type} (A B : Set α) : A ∩ B ⊆ A ∪ B := by
  intro x hx
  have ha : x ∈ A := hx.1
  sorry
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
	let livePreview = $state(false);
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
	let selectedStepStableId = $state<string | null>(null);
	let convertError = $state<string | null>(null);
	let syncScroll = $state(true);
	let loadedFileName = $state<string | null>(null);

	let leanEditor = $state<LeanEditor>();
	let proofView = $state<ProofView>();
	let fileInput = $state<HTMLInputElement>();

	const highlightedSpans = $derived(
		hoveredSpans.length > 0 ? hoveredSpans : (selectedStep?.leanSpans ?? [])
	);

	let goalTimer: ReturnType<typeof setTimeout> | undefined;
	let goalReqSeq = 0;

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

	function handleCursor(pos: { line: number; character: number }) {
		cursorPos = pos;
		selectedStep = null;
		selectedStepStableId = null;
		refreshGoalAt(pos.line, pos.character);
	}

	function handleSelectStep(step: InteractiveStep, _declName: string, stableStepId: string) {
		selectedStep = step;
		selectedStepStableId = stableStepId;
		const span = step.leanSpans[0];
		if (span) {
			cursorPos = { line: span.startLine, character: span.startChar };
			if (langMode !== 'english') {
				leanEditor?.goTo(span.startLine, span.startChar);
			}
			refreshGoalAt(span.startLine, span.startChar, true);
		}
	}

	let pendingLeanTranslate = $state<{ declName: string; startLine: number } | null>(null);

	function findStepAtLine(steps: InteractiveStep[], line: number): InteractiveStep | null {
		for (const s of steps) {
			if (s.leanSpans.some((sp) => sp.startLine === line)) return s;
			const child = findStepAtLine(s.children, line);
			if (child) return child;
		}
		return null;
	}

	async function handleConvertStep(
		declName: string,
		serverStepId: string,
		targetMode: 'english' | 'lean'
	) {
		convertError = null;
		const res = await leanEditor?.convertStep(declName, serverStepId, targetMode);
		if (res?.ok && res.span && res.replacement) {
			leanEditor?.replaceSpan(res.span, res.replacement);
		} else if (res?.reason) {
			convertError = res.reason;
		}
	}

	function handleEditStep(
		declName: string,
		step: InteractiveStep,
		newEnglish: string,
		translateToLean: boolean
	) {
		convertError = null;
		const span = step.leanSpans[0];
		if (!span) return;
		const ok = leanEditor?.replaceSpan(span, newEnglish);
		if (!ok) return;
		if (translateToLean) {
			pendingLeanTranslate = { declName, startLine: span.startLine };
		} else {
			pendingLeanTranslate = null;
		}
	}

	function applySample(id: string) {
		selectedSample = id;
		const sample = SAMPLES.find((s) => s.id === id);
		if (!sample) return;
		loadedFileName = null;
		selectedStep = null;
		selectedStepStableId = null;
		convertError = null;
		hoveredSpans = [];
		code = sample.code;
	}

	async function handleFileUpload(event: Event) {
		const input = event.currentTarget as HTMLInputElement;
		const file = input.files?.[0];
		if (!file) return;
		const text = await file.text();
		loadedFileName = file.name;
		selectedStep = null;
		selectedStepStableId = null;
		convertError = null;
		hoveredSpans = [];
		code = text;
		input.value = '';
	}

	onDestroy(() => clearTimeout(goalTimer));
</script>

<svelte:head><title>Lean Proof Reader & Sandbox · Distill</title></svelte:head>

<main class="reader-page">
	<header class="top-bar">
		<div class="title-group">
			<h1 class="display">Lean reader &amp; sandbox</h1>
			<p class="muted">
				Read, edit, and inspect Lean proofs with live English exposition, hover definitions, and
				dual-language proof context.
			</p>
		</div>

		<div class="controls">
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
			<button
				type="button"
				class="btn btn-secondary"
				aria-pressed={livePreview}
				onclick={() => (livePreview = !livePreview)}
			>
				{livePreview ? 'Live Preview: On' : 'Live Preview: Off'}
			</button>
		</div>
	</header>

	{#if loadedFileName}
		<div class="file-banner">
			Viewing <code>{loadedFileName}</code>
		</div>
	{/if}
	{#if convertError}
		<div class="convert-banner" role="status">
			<span>Step conversion: {convertError}</span>
			<button type="button" class="dismiss-btn" onclick={() => (convertError = null)}>×</button>
		</div>
	{/if}

	<div class="workspace">
		<div class="main-area mode-{langMode}">
			<!-- Keep LeanEditor mounted in English-only mode (hidden) so the Lean RPC session stays live -->
			<div class="editor-pane" class:hidden={langMode === 'english'}>
				<LeanEditor
					bind:this={leanEditor}
					bind:value={code}
					{livePreview}
					{highlightedSpans}
					onstatus={(nextStatus) => (status = nextStatus)}
					ondiagnostics={(nextDiags) => (diagnostics = nextDiags)}
					oninspection={(nextInspection) => {
						inspection = nextInspection;
						translationError = nextInspection === null;
						translatedLines = nextInspection?.lines ?? [];
						if (nextInspection) {
							refreshGoalAt(cursorPos.line, cursorPos.character, true);
							if (pendingLeanTranslate) {
								const pending = pendingLeanTranslate;
								const hasLineErr = diagnostics.some(
									(d) => d.severity === 1 && d.range.start.line === pending.startLine
								);
								const decl = nextInspection.declarations.find((d) => d.declName === pending.declName);
								const editedStep = decl ? findStepAtLine(decl.steps, pending.startLine) : null;
								pendingLeanTranslate = null;
								if (hasLineErr) {
									convertError = 'Edited English step has a Lean error (see Diagnostics); kept as English.';
								} else if (editedStep && editedStep.sourceMode === 'english' && editedStep.leanSource) {
									void handleConvertStep(pending.declName, editedStep.id, 'lean');
								}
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
						heading="English proof"
						headingId="sandbox-proof"
						{inspection}
						fallbackLines={translatedLines}
						{translationError}
						activeLine={cursorPos.line}
						selectedStepId={selectedStepStableId}
						onhoverSpans={(spans) => (hoveredSpans = spans)}
						onselectStep={handleSelectStep}
						onconvertStep={handleConvertStep}
						oneditStep={handleEditStep}
						onscrollLine={(line) => {
							if (syncScroll && langMode === 'both') leanEditor?.scrollToLine(line);
						}}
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

	.file-banner {
		margin-bottom: var(--space-2);
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}

	.convert-banner {
		display: flex;
		align-items: center;
		justify-content: space-between;
		margin-bottom: var(--space-2);
		padding: 4px 10px;
		border: 1px solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface-sunken);
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}

	.dismiss-btn {
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		cursor: pointer;
		font-size: var(--text-sm);
		padding: 0 4px;
	}

	/* VS Code-style workspace: Lean/English on left, full-height Proof Context + Diagnostics on right */
	.workspace {
		flex: 1 1 auto;
		min-height: 0;
		display: grid;
		grid-template-columns: minmax(0, 1.55fr) minmax(20rem, 1fr);
		gap: var(--space-3);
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
		.workspace {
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
