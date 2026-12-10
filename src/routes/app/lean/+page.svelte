<script lang="ts">
	import { onDestroy } from 'svelte';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import ProofView from '$lib/components/ProofView.svelte';
	import type {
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
	let viewMode = $state<'split' | 'reading' | 'editor'>('split');
	let status = $state('Connecting…');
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
		refreshGoalAt(pos.line, pos.character);
	}

	function handleSelectStep(step: InteractiveStep) {
		selectedStep = step;
		const span = step.leanSpans[0];
		if (span) {
			cursorPos = { line: span.startLine, character: span.startChar };
			if (viewMode !== 'reading') {
				leanEditor?.goTo(span.startLine, span.startChar);
			}
			refreshGoalAt(span.startLine, span.startChar, true);
		}
	}

	function applySample(id: string) {
		selectedSample = id;
		const sample = SAMPLES.find((s) => s.id === id);
		if (!sample) return;
		loadedFileName = null;
		selectedStep = null;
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

			<div class="mode-switch" role="group" aria-label="Layout mode">
				<button
					type="button"
					class:active={viewMode === 'split'}
					onclick={() => (viewMode = 'split')}
				>
					Split
				</button>
				<button
					type="button"
					class:active={viewMode === 'reading'}
					onclick={() => (viewMode = 'reading')}
				>
					Reading
				</button>
				<button
					type="button"
					class:active={viewMode === 'editor'}
					onclick={() => (viewMode = 'editor')}
				>
					Editor
				</button>
			</div>
		</div>
	</header>

	{#if loadedFileName}
		<div class="file-banner">
			Viewing <code>{loadedFileName}</code>
		</div>
	{/if}

	<div class="workspace mode-{viewMode}">
		<!-- Keep LeanEditor mounted in Reading mode (visually hidden) so the Lean RPC session stays live -->
		<div class="editor-column" class:hidden={viewMode === 'reading'}>
			<div class="editor-pane">
				<LeanEditor
					bind:this={leanEditor}
					bind:value={code}
					{highlightedSpans}
					onstatus={(nextStatus) => (status = nextStatus)}
					oninspection={(nextInspection) => {
						inspection = nextInspection;
						translationError = nextInspection === null;
						translatedLines = nextInspection?.lines ?? [];
						if (nextInspection) {
							refreshGoalAt(cursorPos.line, cursorPos.character, true);
						}
					}}
					oncursor={handleCursor}
					onscrollline={(line) => {
						if (syncScroll && viewMode === 'split') proofView?.scrollToLeanLine(line);
					}}
				/>
			</div>

			{#if viewMode !== 'reading'}
				<section class="panel context-pane" aria-labelledby="sandbox-context">
					<h2 id="sandbox-context">Proof context</h2>
					<div class="panel-body">
						<ProofContext
							{goalAt}
							loading={goalLoading}
							{status}
							resolveAtom={(kind, leanName, title) =>
								leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
						/>
					</div>
				</section>
			{/if}
		</div>

		{#if viewMode !== 'editor'}
			<section class="panel proof-pane" aria-labelledby="sandbox-proof">
				<h2 id="sandbox-proof">Interactive English proof</h2>
				<div class="panel-body">
					<ProofView
						bind:this={proofView}
						bind:syncScroll
						{inspection}
						fallbackLines={translatedLines}
						{translationError}
						activeLine={cursorPos.line}
						selectedStepId={selectedStep?.id ?? null}
						onhoverSpans={(spans) => (hoveredSpans = spans)}
						onselectStep={handleSelectStep}
						onscrollLine={(line) => {
							if (syncScroll && viewMode === 'split') leanEditor?.scrollToLine(line);
						}}
						resolveAtom={(kind, leanName, title) =>
							leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
						expandStep={(decl, stepId) =>
							leanEditor?.expandStep(decl, stepId) ?? Promise.resolve([])}
					/>
				</div>
			</section>
		{/if}

		{#if viewMode === 'reading'}
			<section class="panel reading-context-pane" aria-labelledby="reading-context">
				<h2 id="reading-context">Proof context</h2>
				<div class="panel-body">
					<ProofContext
						{goalAt}
						loading={goalLoading}
						{status}
						resolveAtom={(kind, leanName, title) =>
							leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
					/>
				</div>
			</section>
		{/if}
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

	.workspace {
		display: grid;
		flex: 1 1 0;
		min-height: 0;
		gap: var(--space-4);
	}

	.workspace.mode-split {
		grid-template-columns: minmax(0, 1.15fr) minmax(0, 1fr);
	}

	.workspace.mode-reading {
		grid-template-columns: minmax(0, 1.4fr) minmax(18rem, 0.85fr);
	}

	.workspace.mode-editor {
		grid-template-columns: minmax(0, 1fr);
	}

	.editor-column {
		display: grid;
		grid-template-columns: minmax(0, 1fr);
		grid-template-rows: minmax(0, 1.8fr) minmax(10rem, 1fr);
		gap: var(--space-3);
		min-width: 0;
		min-height: 0;
		overflow: hidden;
	}

	.editor-column.hidden {
		position: absolute;
		width: 1px;
		height: 1px;
		overflow: hidden;
		opacity: 0;
		pointer-events: none;
	}

	.editor-pane {
		display: flex;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		overflow: hidden;
	}

	.panel {
		display: flex;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		overflow: hidden;
		padding: var(--space-3) var(--space-4);
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: var(--font-reading);
		font-size: var(--text-md);
	}

	.panel h2 {
		flex: none;
		margin: 0 0 var(--space-2);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		letter-spacing: 0.06em;
		text-transform: uppercase;
		color: var(--color-text-muted);
	}

	.panel-body {
		flex: 1 1 auto;
		min-height: 0;
		overflow-y: auto;
	}

	.sr-only {
		position: absolute;
		width: 1px;
		height: 1px;
		padding: 0;
		margin: -1px;
		overflow: hidden;
		clip: rect(0, 0, 0, 0);
		white-space: nowrap;
		border: 0;
	}

	@media (max-width: 56rem) {
		.reader-page {
			height: auto;
		}

		.workspace.mode-split,
		.workspace.mode-reading {
			grid-template-columns: minmax(0, 1fr);
		}

		.editor-column {
			display: flex;
			flex-direction: column;
		}

		.panel {
			max-height: 28rem;
		}
	}
</style>
