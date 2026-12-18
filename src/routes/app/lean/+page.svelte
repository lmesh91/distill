<script lang="ts">
	import { onDestroy } from 'svelte';
	import EnglishEditor from '$lib/components/EnglishEditor.svelte';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import LeanResults from '$lib/components/LeanResults.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import {
		applyImplicitDetailsToEnglishDoc,
		projectEnglishDocument,
		projectLeanDocument
	} from '$lib/document/dualProjection';
	import type {
		Diagnostic,
		DocumentInspection,
		GoalAtResult,
		VerificationStatus
	} from '$lib/lean/client';

	type Sample = {
		id: string;
		label: string;
		sourceMode: 'english' | 'lean';
		code: string;
	};

	const SAMPLES: Sample[] = [
		{
			id: 'distill-english',
			label: 'English: subset property of intersection',
			sourceMode: 'english',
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
		{
			id: 'set-union',
			label: 'Lean: union & subset',
			sourceMode: 'lean',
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
			id: 'term-proof',
			label: 'Lean: term-mode proof',
			sourceMode: 'lean',
			code: `import Distill
open Distill

theorem inter_comm_subset {α : Type} (A B : Set α) : A ∩ B ⊆ B ∩ A :=
  fun _ hx => ⟨hx.2, hx.1⟩

theorem add_zero_eq (n : Nat) : n + 0 = n := rfl
`
		},
		{
			id: 'nested-have',
			label: 'Lean: nested claims (have)',
			sourceMode: 'lean',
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
			label: 'Lean: incomplete proof (sorry)',
			sourceMode: 'lean',
			code: `import Distill
open Distill

theorem inter_subset_union {α : Type} (A B : Set α) : A ∩ B ⊆ A ∪ B := by
  intro x hx
  have ha : x ∈ A := hx.1
  sorry
`
		}
	];

	let selectedSample = $state(SAMPLES[0].id);
	/** DESIGN.md §4: Document view by default, with Split and Code editor as modes. */
	let viewMode = $state<'document' | 'split' | 'code'>('document');
	/** Tracks which editor currently drives the live Lean LSP session. */
	let activeSource = $state<'english' | 'lean'>(SAMPLES[0].sourceMode);
	let activeLspDoc = $state(SAMPLES[0].code);
	let englishCode = $state(SAMPLES[0].sourceMode === 'english' ? SAMPLES[0].code : '');
	let leanCode = $state(SAMPLES[0].sourceMode === 'lean' ? SAMPLES[0].code : SAMPLES[0].code);
	let showImplicitDetails = $state(false);

	let status = $state('Connecting…');
	let diagnostics = $state<Diagnostic[]>([]);
	let inspection = $state<DocumentInspection | null>(null);
	let goalAt = $state<GoalAtResult | null>(null);
	let goalLoading = $state(false);
	let cursorPos = $state<{ line: number; character: number }>({ line: 0, character: 0 });
	let syncScroll = $state(true);
	let loadedFileName = $state<string | null>(null);

	let leanEditor = $state<LeanEditor>();
	let englishEditor = $state<EnglishEditor>();
	let fileInput = $state<HTMLInputElement>();

	// Line maps between projected view and active LSP document for accurate cursor -> goalAt lookup
	let leanLineToSource = new Map<number, number>();
	let englishLineToSource = new Map<number, number>();
	let sourceToLeanLine = new Map<number, number>();
	let sourceToEnglishLine = new Map<number, number>();

	const errorCount = $derived(diagnostics.filter((d) => d.severity === 1).length);

	const overallVerificationStatus = $derived.by<VerificationStatus>(() => {
		if (errorCount > 0) return 'error';
		const decls = inspection?.declarations ?? [];
		if (decls.length === 0) return status === 'Done' ? 'unverified' : 'unverified';
		if (decls.every((d) => d.verification.status === 'verified')) return 'verified';
		if (decls.some((d) => d.verification.status === 'error')) return 'error';
		return 'partial';
	});

	const implicitDetailCount = $derived.by(() => {
		let count = 0;
		const walk = (steps: DocumentInspection['declarations'][number]['steps']) => {
			for (const s of steps) {
				count += s.implicitDetails.length;
				if (s.children.length > 0) walk(s.children);
			}
		};
		for (const d of inspection?.declarations ?? []) walk(d.steps);
		return count;
	});

	const contextLangMode = $derived<'both' | 'english' | 'lean'>(
		viewMode === 'document' ? 'english' : viewMode === 'code' ? 'lean' : 'both'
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
		else goalTimer = setTimeout(() => void run(), 110);
	}

	function handleEnglishEdit(nextText: string) {
		activeSource = 'english';
		englishCode = nextText;
		activeLspDoc = nextText;
		leanEditor?.sendToLean(nextText);
	}

	function handleLeanEdit(nextText: string) {
		activeSource = 'lean';
		leanCode = nextText;
		activeLspDoc = nextText;
	}

	function handleEnglishCursor(pos: { line: number; character: number }) {
		const mappedLine =
			activeSource === 'english' ? pos.line : (englishLineToSource.get(pos.line) ?? pos.line);
		cursorPos = { line: mappedLine, character: pos.character };
		refreshGoalAt(mappedLine, pos.character);
	}

	function handleLeanCursor(pos: { line: number; character: number }) {
		const mappedLine =
			activeSource === 'lean' ? pos.line : (leanLineToSource.get(pos.line) ?? pos.line);
		cursorPos = { line: mappedLine, character: pos.character };
		refreshGoalAt(mappedLine, pos.character);
	}

	function handleInspection(nextInspection: DocumentInspection | null) {
		inspection = nextInspection;
		if (!nextInspection) return;

		refreshGoalAt(cursorPos.line, cursorPos.character, true);

		if (nextInspection.declarations.length === 0) return;

		if (activeSource === 'english') {
			const leanProj = projectLeanDocument(activeLspDoc, nextInspection);
			leanLineToSource = leanProj.lineToSourceLine;
			sourceToLeanLine = leanProj.sourceLineToLine;
			englishLineToSource = new Map();
			sourceToEnglishLine = new Map();
			leanCode = leanProj.text;
			leanEditor?.setDisplayedCode(leanProj.text);
			if (showImplicitDetails && leanProj.implicitDetailCount > 0) {
				const withDetails = applyImplicitDetailsToEnglishDoc(
					englishEditor?.getCode() ?? englishCode,
					nextInspection,
					true
				);
				englishCode = withDetails;
				englishEditor?.setDisplayedCode(withDetails);
			}
		} else {
			const engProj = projectEnglishDocument(activeLspDoc, nextInspection, {
				showImplicitDetails
			});
			englishLineToSource = engProj.lineToSourceLine;
			sourceToEnglishLine = engProj.sourceLineToLine;
			leanLineToSource = new Map();
			sourceToLeanLine = new Map();
			englishCode = engProj.text;
			englishEditor?.setDisplayedCode(engProj.text);
		}
	}

	function handleToggleDetails(show: boolean) {
		showImplicitDetails = show;
		if (!inspection) return;
		if (activeSource === 'english') {
			const updated = applyImplicitDetailsToEnglishDoc(
				englishEditor?.getCode() ?? englishCode,
				inspection,
				show
			);
			englishCode = updated;
			englishEditor?.setDisplayedCode(updated);
		} else {
			const engProj = projectEnglishDocument(activeLspDoc, inspection, {
				showImplicitDetails: show
			});
			englishLineToSource = engProj.lineToSourceLine;
			sourceToEnglishLine = engProj.sourceLineToLine;
			englishCode = engProj.text;
			englishEditor?.setDisplayedCode(engProj.text);
		}
	}

	function loadDocument(src: string, mode: 'english' | 'lean') {
		activeSource = mode;
		activeLspDoc = src;
		showImplicitDetails = false;
		if (mode === 'english') {
			englishCode = src;
			englishEditor?.setDisplayedCode(src);
			leanEditor?.sendToLean(src);
		} else {
			leanCode = src;
			leanEditor?.setDisplayedCode(src);
			leanEditor?.sendToLean(src);
		}
	}

	function applySample(id: string) {
		selectedSample = id;
		const sample = SAMPLES.find((s) => s.id === id);
		if (!sample) return;
		loadedFileName = null;
		loadDocument(sample.code, sample.sourceMode);
	}

	async function handleFileUpload(event: Event) {
		const input = event.currentTarget as HTMLInputElement;
		const file = input.files?.[0];
		if (!file) return;
		const text = await file.text();
		loadedFileName = file.name;
		const isDistillEng = /^\s*distill\s+theorem\s+/m.test(text);
		loadDocument(text, isDistillEng ? 'english' : 'lean');
		input.value = '';
	}

	onDestroy(() => clearTimeout(goalTimer));
</script>

<svelte:head><title>Distill Proof Editor · Document &amp; Lean</title></svelte:head>

<main class="reader-page">
	<header class="top-bar">
		<div class="title-group">
			<h1 class="display">Distill proof editor</h1>
			<p class="muted">
				Write mathematical proofs in Obsidian-style English or Lean — both representations stay
				kernel-verified and synchronized in real time.
			</p>
		</div>

		<div class="controls">
			<label class="sample-picker">
				<span class="sr-only">Sample proof</span>
				<select
					value={selectedSample}
					onchange={(e) => applySample(e.currentTarget.value)}
					aria-label="Load a sample proof"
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

			<div class="mode-switch" role="group" aria-label="Editor view mode">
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
	</header>

	{#if loadedFileName}
		<div class="file-banner">
			Viewing <code>{loadedFileName}</code>
		</div>
	{/if}

	<div class="workspace">
		<div class="main-area mode-{viewMode}">
			<!-- Keep LeanEditor mounted in Document mode (visually hidden) so the Lean RPC/LSP session stays live -->
			<div class="editor-pane" class:hidden={viewMode === 'document'}>
				<LeanEditor
					bind:this={leanEditor}
					bind:value={leanCode}
					initialLspSource={activeLspDoc}
					livePreview={false}
					onstatus={(nextStatus) => (status = nextStatus)}
					ondiagnostics={(nextDiags) => (diagnostics = nextDiags)}
					oninspection={handleInspection}
					onuseredit={handleLeanEdit}
					oncursor={handleLeanCursor}
					onscrollline={(line) => {
						if (syncScroll && viewMode === 'split') {
							const src = activeSource === 'lean' ? line : (leanLineToSource.get(line) ?? line);
							const target = activeSource === 'english' ? src : (sourceToEnglishLine.get(src) ?? src);
							englishEditor?.scrollToLine(target);
						}
					}}
				/>
			</div>

			<!-- Keep EnglishEditor mounted in Code mode (visually hidden) so edits/undo history persist across mode switches -->
			<div class="editor-pane" class:hidden={viewMode === 'code'}>
				<EnglishEditor
					bind:this={englishEditor}
					bind:showImplicitDetails
					bind:syncScroll
					value={englishCode}
					heading="Document"
					headingId="sandbox-document"
					verificationStatus={overallVerificationStatus}
					{implicitDetailCount}
					{errorCount}
					showSyncScroll={viewMode === 'split'}
					onchange={handleEnglishEdit}
					oncursor={handleEnglishCursor}
					ontoggledetails={handleToggleDetails}
					onscrollline={(line) => {
						if (syncScroll && viewMode === 'split') {
							const src =
								activeSource === 'english' ? line : (englishLineToSource.get(line) ?? line);
							const target = activeSource === 'lean' ? src : (sourceToLeanLine.get(src) ?? src);
							leanEditor?.scrollToLine(target);
						}
					}}
				/>
			</div>
		</div>

		<aside class="inspector-column" aria-label="Proof context and diagnostics">
			<section class="panel context-pane" aria-labelledby="sandbox-context">
				<ProofContext
					{goalAt}
					loading={goalLoading}
					{status}
					langMode={contextLangMode}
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
							if (activeSource === 'english') {
								if (viewMode === 'code') viewMode = 'split';
								englishEditor?.goTo(line, character);
							} else {
								if (viewMode === 'document') viewMode = 'split';
								leanEditor?.goTo(line, character);
							}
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
		padding: 5px 12px;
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

	.main-area.mode-split {
		grid-template-columns: minmax(0, 1fr) minmax(0, 1fr);
	}

	.main-area.mode-document,
	.main-area.mode-code {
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
		.main-area.mode-split {
			grid-template-columns: 1fr;
		}
		.editor-pane {
			min-height: 22rem;
		}
		.context-pane {
			min-height: 16rem;
		}
	}
</style>
