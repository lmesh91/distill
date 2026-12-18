<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import ProofStepNode from '$lib/components/ProofStepNode.svelte';
	import type { AtomInfo, AtomKind, InteractiveStep, RpcSpan, TextPart } from '$lib/lean/client';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		declName,
		step,
		stableId,
		stableIdMap,
		depth = 0,
		collapsedIds,
		expandedDetails,
		loadingDetails,
		selectedStepId = null,
		activeLine = null,
		showPairedLean = false,
		ontoggleTree,
		ontoggleDetail,
		onhoverSpans,
		onselectStep,
		onconvertStep,
		oneditStep,
		resolveAtom,
		theoremLevels
	}: {
		declName: string;
		step: InteractiveStep;
		stableId?: string;
		stableIdMap?: Map<string, string>;
		depth?: number;
		collapsedIds: Set<string>;
		expandedDetails: Map<string, InteractiveStep[]>;
		loadingDetails: Set<string>;
		selectedStepId?: string | null;
		activeLine?: number | null;
		showPairedLean?: boolean;
		ontoggleTree: (stableStepId: string) => void;
		ontoggleDetail: (declName: string, serverStepId: string, stableStepId: string) => void;
		onhoverSpans?: (spans: RpcSpan[]) => void;
		onselectStep?: (step: InteractiveStep, declName: string, stableStepId: string) => void;
		onconvertStep?: (
			declName: string,
			serverStepId: string,
			targetMode: 'english' | 'lean'
		) => void;
		oneditStep?: (
			declName: string,
			step: InteractiveStep,
			newEnglish: string,
			translateToLean: boolean
		) => void;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	function flattenRichText(parts: TextPart[]): string {
		let out = '';
		for (const p of parts) {
			if (p.kind === 'atom') out += flattenRichText(p.children);
			else out += p.text;
		}
		return out;
	}

	const keyId = $derived(stableId ?? stableIdMap?.get(step.id) ?? step.id);
	const hasChildren = $derived(step.children.length > 0);
	const isTreeCollapsed = $derived(collapsedIds.has(keyId));
	const detailSteps = $derived(expandedDetails.get(keyId));
	const isDetailOpen = $derived(detailSteps !== undefined);
	const isDetailLoading = $derived(loadingDetails.has(keyId));

	const convertTarget = $derived<'english' | 'lean' | null>(
		step.sourceMode === 'lean' && step.englishSource
			? 'english'
			: step.sourceMode === 'english' && step.leanSource
				? 'lean'
				: null
	);

	const primarySpan = $derived(step.leanSpans[0] ?? null);
	const isEditable = $derived(Boolean(oneditStep && primarySpan && step.kind !== 'branch'));
	const isSelected = $derived(selectedStepId === keyId || selectedStepId === step.id);
	const isLineActive = $derived.by(() => {
		if (activeLine === null || step.leanSpans.length === 0) return false;
		return step.leanSpans.some(
			(span) => activeLine >= span.startLine && activeLine <= span.endLine
		);
	});

	let isEditing = $state(false);
	let draftEnglish = $state('');

	function startEdit(event?: Event) {
		event?.stopPropagation();
		if (!isEditable) return;
		draftEnglish = step.englishSource ?? flattenRichText(step.text);
		isEditing = true;
	}

	function cancelEdit(event?: Event) {
		event?.stopPropagation();
		isEditing = false;
	}

	function submitEdit(translateToLean: boolean, event?: Event) {
		event?.stopPropagation();
		const trimmed = draftEnglish.trim();
		if (!trimmed || !oneditStep) {
			isEditing = false;
			return;
		}
		isEditing = false;
		oneditStep(declName, step, trimmed, translateToLean);
	}
</script>

<li
	class="step-item"
	class:kind-branch={step.kind === 'branch'}
	class:kind-claim={step.kind === 'claim'}
	class:kind-sorry={step.kind === 'sorry'}
	data-step-id={step.id}
	data-stable-id={keyId}
	data-lean-start-line={primarySpan?.startLine}
	data-lean-end-line={primarySpan?.endLine}
>
	<div
		class="step-row"
		class:selected={isSelected}
		class:active={isLineActive && !isSelected}
		class:editing={isEditing}
		onmouseenter={() => onhoverSpans?.(step.leanSpans)}
		onmouseleave={() => onhoverSpans?.([])}
		onclick={() => {
			if (!isEditing) onselectStep?.(step, declName, keyId);
		}}
		ondblclick={(event) => {
			if (!isEditing && isEditable) startEdit(event);
		}}
		onkeydown={(event) => {
			if (isEditing) return;
			if (event.key === 'Enter' || event.key === ' ') {
				event.preventDefault();
				onselectStep?.(step, declName, keyId);
			}
		}}
		role="button"
		tabindex="0"
	>
		{#if hasChildren}
			<button
				type="button"
				class="tree-toggle"
				aria-expanded={!isTreeCollapsed}
				aria-label={isTreeCollapsed ? 'Expand proof block' : 'Collapse proof block'}
				onclick={(event) => {
					event.stopPropagation();
					ontoggleTree(keyId);
				}}
			>
				{isTreeCollapsed ? '▸' : '▾'}
			</button>
		{:else}
			<span class="tree-spacer" aria-hidden="true"></span>
		{/if}

		<div class="step-content">
			{#if isEditing}
				<div
					class="inline-edit-box"
					onclick={(event) => event.stopPropagation()}
					onkeydown={(event) => event.stopPropagation()}
					role="presentation"
				>
					<input
						type="text"
						class="inline-edit-input"
						aria-label="Edit English proof step"
						bind:value={draftEnglish}
						onkeydown={(event) => {
							if (event.key === 'Enter') {
								event.preventDefault();
								submitEdit(!event.shiftKey);
							} else if (event.key === 'Escape') {
								event.preventDefault();
								cancelEdit();
							}
						}}
					/>
					<div class="inline-edit-actions">
						<button
							type="button"
							class="edit-action-btn primary"
							title="Save English edit and translate directly into regular Lean tactic (Enter)"
							onclick={(event) => submitEdit(true, event)}
						>
							Save → Lean
						</button>
						<button
							type="button"
							class="edit-action-btn"
							title="Save as English tactic (Shift+Enter)"
							onclick={(event) => submitEdit(false, event)}
						>
							Keep Eng
						</button>
						<button
							type="button"
							class="edit-action-btn"
							onclick={(event) => cancelEdit(event)}
						>
							Cancel
						</button>
					</div>
				</div>
			{:else}
				<span
					class="step-text"
					title={isEditable ? 'Double-click to edit in English' : undefined}
				>
					<RichText parts={step.text} {resolveAtom} {theoremLevels} />
				</span>

				{#if step.hasExpansion && !hasChildren}
					<button
						type="button"
						class="detail-toggle"
						aria-expanded={isDetailOpen}
						disabled={isDetailLoading}
						onclick={(event) => {
							event.stopPropagation();
							ontoggleDetail(declName, step.id, keyId);
						}}
					>
						{#if isDetailLoading}
							Loading…
						{:else if isDetailOpen}
							− Hide details
						{:else}
							+ Details
						{/if}
					</button>
				{/if}

				{#if isEditable}
					<button
						type="button"
						class="edit-btn"
						title="Edit this step in English (translates to Lean)"
						onclick={startEdit}
					>
						✎ Edit
					</button>
				{/if}

				{#if onconvertStep && convertTarget}
					<button
						type="button"
						class="convert-btn"
						title={convertTarget === 'english'
							? 'Convert this step to English'
							: 'Convert this step to Lean'}
						onclick={(event) => {
							event.stopPropagation();
							onconvertStep(declName, step.id, convertTarget);
						}}
					>
						{convertTarget === 'english' ? '→ Eng' : '→ Lean'}
					</button>
				{/if}

				{#if showPairedLean && step.leanSource}
					<div class="paired-lean" title="Paired Lean tactic for this step">
						<span class="paired-label">Lean:</span>
						<code>{step.leanSource}</code>
					</div>
				{/if}
			{/if}
		</div>

		{#if primarySpan}
			<span class="line-ref" title={`Lean line ${primarySpan.startLine + 1}`}>
				L{primarySpan.startLine + 1}
			</span>
		{/if}
	</div>

	{#if isDetailOpen && detailSteps && detailSteps.length > 0}
		<ol class="step-children detail-expansion">
			{#each detailSteps as child (stableIdMap?.get(child.id) ?? child.id)}
				<ProofStepNode
					{declName}
					step={child}
					stableId={stableIdMap?.get(child.id) ?? child.id}
					{stableIdMap}
					depth={depth + 1}
					{collapsedIds}
					{expandedDetails}
					{loadingDetails}
					{selectedStepId}
					{activeLine}
					{showPairedLean}
					{ontoggleTree}
					{ontoggleDetail}
					{onhoverSpans}
					{onselectStep}
					{onconvertStep}
					{oneditStep}
					{resolveAtom}
					{theoremLevels}
				/>
			{/each}
		</ol>
	{/if}

	{#if hasChildren && !isTreeCollapsed}
		<ol class="step-children">
			{#each step.children as child (stableIdMap?.get(child.id) ?? child.id)}
				<ProofStepNode
					{declName}
					step={child}
					stableId={stableIdMap?.get(child.id) ?? child.id}
					{stableIdMap}
					depth={depth + 1}
					{collapsedIds}
					{expandedDetails}
					{loadingDetails}
					{selectedStepId}
					{activeLine}
					{showPairedLean}
					{ontoggleTree}
					{ontoggleDetail}
					{onhoverSpans}
					{onselectStep}
					{onconvertStep}
					{oneditStep}
					{resolveAtom}
					{theoremLevels}
				/>
			{/each}
		</ol>
	{/if}
</li>

<style>
	.step-item {
		list-style: none;
		margin: 0;
		padding: 0;
	}

	.step-row {
		display: flex;
		align-items: baseline;
		gap: var(--space-1);
		padding: 3px 6px;
		border-radius: calc(var(--radius) - 2px);
		cursor: pointer;
		transition: background-color 100ms ease;
	}

	.step-row:hover {
		background: var(--color-surface-sunken);
	}

	.step-row.active {
		background: var(--color-brand-soft);
	}

	.step-row.selected {
		background: var(--color-brand-soft);
		box-shadow: inset 3px 0 0 var(--color-brand);
	}

	.step-row.editing {
		background: var(--color-surface-sunken);
		cursor: default;
	}

	.kind-sorry > .step-row {
		background: var(--color-warning-soft);
	}

	.tree-toggle {
		flex: none;
		width: 1.1rem;
		height: 1.1rem;
		padding: 0;
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		font-size: 0.75rem;
		line-height: 1;
		cursor: pointer;
	}

	.tree-toggle:hover {
		color: var(--color-text);
	}

	.tree-spacer {
		flex: none;
		width: 1.1rem;
	}

	.step-content {
		flex: 1 1 auto;
		min-width: 0;
		overflow-wrap: anywhere;
	}

	.detail-toggle,
	.convert-btn,
	.edit-btn {
		margin-left: var(--space-2);
		padding: 1px 6px;
		border: 1px solid var(--color-border-subtle);
		border-radius: 999px;
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.7rem;
		cursor: pointer;
		vertical-align: baseline;
	}

	.convert-btn,
	.edit-btn {
		opacity: 0;
		transition: opacity 120ms ease;
	}

	.step-row:hover .convert-btn,
	.step-row.selected .convert-btn,
	.convert-btn:focus-visible,
	.step-row:hover .edit-btn,
	.step-row.selected .edit-btn,
	.edit-btn:focus-visible {
		opacity: 1;
	}

	.detail-toggle:hover:not(:disabled),
	.convert-btn:hover,
	.edit-btn:hover {
		border-color: var(--color-brand);
		color: var(--color-brand);
	}

	.inline-edit-box {
		display: flex;
		flex-direction: column;
		gap: 4px;
		width: 100%;
	}

	.inline-edit-input {
		width: 100%;
		padding: 4px 8px;
		border: 1px solid var(--color-brand);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: var(--font-body);
		font-size: var(--text-sm);
		outline: none;
	}

	.inline-edit-actions {
		display: flex;
		flex-wrap: wrap;
		gap: 4px;
	}

	.edit-action-btn {
		padding: 2px 8px;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface);
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.72rem;
		cursor: pointer;
	}

	.edit-action-btn.primary {
		border-color: var(--color-brand);
		background: var(--color-brand);
		color: #fff;
	}

	.edit-action-btn:hover {
		border-color: var(--color-brand);
		color: var(--color-brand);
	}

	.edit-action-btn.primary:hover {
		color: #fff;
		filter: brightness(1.06);
	}

	.paired-lean {
		margin-top: 2px;
		font-size: 0.75rem;
		color: var(--color-text-muted);
	}

	.paired-label {
		font-family: var(--font-body);
		font-size: 0.68rem;
		text-transform: uppercase;
		letter-spacing: 0.03em;
		margin-right: 4px;
		opacity: 0.8;
	}

	.paired-lean code {
		font-family: var(--font-mono);
		font-size: 0.74rem;
		padding: 0 4px;
		border-radius: 3px;
		background: var(--color-surface-sunken);
		color: var(--color-text);
	}

	.line-ref {
		flex: none;
		margin-left: var(--space-2);
		color: var(--color-text-subtle);
		font-family: var(--font-body);
		font-size: 0.72rem;
		font-variant-numeric: tabular-nums;
		opacity: 0.75;
	}

	.step-children {
		margin: 2px 0 4px 1.1rem;
		padding: 0 0 0 var(--space-3);
		border-left: 2px solid var(--color-border-subtle);
	}

	.detail-expansion {
		border-left-style: dashed;
		border-left-color: var(--color-brand);
		background: var(--color-surface-sunken);
		border-radius: 0 calc(var(--radius) - 2px) calc(var(--radius) - 2px) 0;
		padding-top: 2px;
		padding-bottom: 2px;
	}
</style>
