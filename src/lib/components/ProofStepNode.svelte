<script module lang="ts">
	import type { InteractiveStep, RpcSpan } from '$lib/lean/client';

	function sameSpan(a: RpcSpan, b: RpcSpan): boolean {
		return (
			a.startLine === b.startLine &&
			a.startChar === b.startChar &&
			a.endLine === b.endLine &&
			a.endChar === b.endChar
		);
	}

	function sameEndPos(a: RpcSpan, b: RpcSpan): boolean {
		return a.endLine === b.endLine && a.endChar === b.endChar;
	}

	/**
	 * True when two adjacent English steps represent the same underlying Lean tactic,
	 * so no inter-tactic proof-context divider should appear between them.
	 */
	export function stepsShareTactic(prev: InteractiveStep, next: InteractiveStep): boolean {
		const prevEnd = prev.leanSpans[prev.leanSpans.length - 1];
		const nextStart = next.leanSpans[0];
		if (prevEnd && nextStart) {
			if (sameSpan(prevEnd, nextStart) || sameEndPos(prevEnd, nextStart)) return true;
		}
		if (prev.nodeIds.length > 0 && next.nodeIds.length > 0) {
			const prevLastId = prev.nodeIds[prev.nodeIds.length - 1];
			if (next.nodeIds.includes(prevLastId)) return true;
		}
		return false;
	}
</script>

<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import ProofStepNode from '$lib/components/ProofStepNode.svelte';
	import type { ContextHoverRequest } from '$lib/components/ProofContextPopover.svelte';
	import type { AtomInfo, AtomKind } from '$lib/lean/client';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		declName,
		step,
		nextStep = null,
		depth = 0,
		collapsedIds,
		expandedDetails,
		loadingDetails,
		selectedStepId = null,
		activeLine = null,
		showContextHover = false,
		editableEnglish = false,
		ontoggleTree,
		ontoggleDetail,
		onhoverSpans,
		onselectStep,
		onhoverContext,
		onleaveContext,
		oneditStep,
		ondeleteStep,
		resolveAtom,
		theoremLevels
	}: {
		declName: string;
		step: InteractiveStep;
		nextStep?: InteractiveStep | null;
		depth?: number;
		collapsedIds: Set<string>;
		expandedDetails: Map<string, InteractiveStep[]>;
		loadingDetails: Set<string>;
		selectedStepId?: string | null;
		activeLine?: number | null;
		showContextHover?: boolean;
		editableEnglish?: boolean;
		ontoggleTree: (stepId: string) => void;
		ontoggleDetail: (declName: string, stepId: string) => void;
		onhoverSpans?: (spans: RpcSpan[]) => void;
		onselectStep?: (step: InteractiveStep, declName: string) => void;
		onhoverContext?: (req: ContextHoverRequest) => void;
		onleaveContext?: () => void;
		oneditStep?: (step: InteractiveStep, newEnglish: string) => void;
		ondeleteStep?: (step: InteractiveStep) => void;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let editing = $state(false);
	let editDraft = $state('');

	const hasChildren = $derived(step.children.length > 0);
	const isTreeCollapsed = $derived(collapsedIds.has(step.id));
	const detailSteps = $derived(expandedDetails.get(step.id));
	const isDetailOpen = $derived(detailSteps !== undefined);
	const isDetailLoading = $derived(loadingDetails.has(step.id));

	const primarySpan = $derived(step.leanSpans[0] ?? null);
	const endSpan = $derived(
		step.leanSpans.length > 0 ? step.leanSpans[step.leanSpans.length - 1] : null
	);
	const isSelected = $derived(selectedStepId === step.id);
	const isLineActive = $derived.by(() => {
		if (activeLine === null || step.leanSpans.length === 0) return false;
		return step.leanSpans.some(
			(span) => activeLine >= span.startLine && activeLine <= span.endLine
		);
	});

	const showAfterDivider = $derived.by(() => {
		if (!showContextHover || !endSpan) return false;
		// Do not show a divider between English lines that map to the same Lean tactic.
		if (nextStep && stepsShareTactic(step, nextStep)) return false;
		// When nested children or expanded details are visible, their last step renders the trailing divider.
		if (hasChildren && !isTreeCollapsed && step.children.some((c) => c.leanSpans.length > 0)) {
			return false;
		}
		if (
			isDetailOpen &&
			detailSteps &&
			detailSteps.length > 0 &&
			detailSteps.some((c) => c.leanSpans.length > 0)
		) {
			return false;
		}
		return true;
	});

	function emitAfterContext(event: MouseEvent | FocusEvent) {
		if (!showContextHover || !onhoverContext || !endSpan) return;
		const rect = (event.currentTarget as HTMLElement).getBoundingClientRect();
		onhoverContext({
			line: endSpan.endLine,
			character: endSpan.endChar,
			phase: 'after',
			anchorRect: { top: rect.top, bottom: rect.bottom, left: rect.left, right: rect.right }
		});
	}

	function startInlineEdit(event: MouseEvent) {
		event.stopPropagation();
		editDraft = '';
		editing = true;
	}

	function submitInlineEdit(event: SubmitEvent) {
		event.preventDefault();
		const text = editDraft.trim();
		if (!text) return;
		oneditStep?.(step, text);
		editing = false;
		editDraft = '';
	}
</script>

<li
	class="step-item"
	class:kind-branch={step.kind === 'branch'}
	class:kind-claim={step.kind === 'claim'}
	class:kind-gap={step.kind === 'gap'}
	data-step-id={step.id}
	data-lean-start-line={primarySpan?.startLine}
	data-lean-end-line={primarySpan?.endLine}
>
	<div
		class="step-row"
		class:selected={isSelected}
		class:active={isLineActive && !isSelected}
		onmouseenter={() => onhoverSpans?.(step.leanSpans)}
		onmouseleave={() => onhoverSpans?.([])}
		onclick={() => onselectStep?.(step, declName)}
		onkeydown={(event) => {
			if (event.key === 'Enter' || event.key === ' ') {
				event.preventDefault();
				onselectStep?.(step, declName);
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
					ontoggleTree(step.id);
				}}
			>
				{isTreeCollapsed ? '▸' : '▾'}
			</button>
		{:else}
			<span class="tree-spacer" aria-hidden="true"></span>
		{/if}

		<div class="step-content">
			{#if editing}
				<form class="inline-edit-form" onsubmit={submitInlineEdit}>
					<input
						type="text"
						class="inline-edit-input"
						bind:value={editDraft}
						placeholder="Replace step in English…"
						onclick={(e) => e.stopPropagation()}
						onkeydown={(e) => {
							e.stopPropagation();
							if (e.key === 'Escape') editing = false;
						}}
					/>
					<button type="submit" class="inline-edit-btn" onclick={(e) => e.stopPropagation()}>
						Replace
					</button>
					<button
						type="button"
						class="inline-edit-cancel"
						onclick={(e) => {
							e.stopPropagation();
							editing = false;
						}}
					>
						Cancel
					</button>
				</form>
			{:else}
				<span class="step-text">
					<RichText parts={step.text} {resolveAtom} {theoremLevels} />
				</span>

				{#if step.hasExpansion}
					<button
						type="button"
						class="detail-toggle"
						aria-expanded={isDetailOpen}
						disabled={isDetailLoading}
						onclick={(event) => {
							event.stopPropagation();
							ontoggleDetail(declName, step.id);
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
			{/if}
		</div>

		{#if editableEnglish && primarySpan && !editing}
			<span class="step-actions">
				{#if oneditStep}
					<button
						type="button"
						class="step-action-btn"
						title="Edit this step in English"
						aria-label="Edit this step in English"
						onclick={startInlineEdit}
					>
						✎
					</button>
				{/if}
				{#if ondeleteStep}
					<button
						type="button"
						class="step-action-btn danger"
						title="Remove this step"
						aria-label="Remove this step"
						onclick={(e) => {
							e.stopPropagation();
							ondeleteStep?.(step);
						}}
					>
						×
					</button>
				{/if}
			</span>
		{/if}

		{#if primarySpan}
			<span class="line-ref" title={`Lean line ${primarySpan.startLine + 1}`}>
				L{primarySpan.startLine + 1}
			</span>
		{/if}
	</div>

	{#if isDetailOpen && detailSteps && detailSteps.length > 0}
		<ol class="step-children detail-expansion">
			{#each detailSteps as child, i (child.id)}
				<ProofStepNode
					{declName}
					step={child}
					nextStep={detailSteps[i + 1] ?? null}
					depth={depth + 1}
					{collapsedIds}
					{expandedDetails}
					{loadingDetails}
					{selectedStepId}
					{activeLine}
					{showContextHover}
					{editableEnglish}
					{ontoggleTree}
					{ontoggleDetail}
					{onhoverSpans}
					{onselectStep}
					{onhoverContext}
					{onleaveContext}
					{oneditStep}
					{ondeleteStep}
					{resolveAtom}
					{theoremLevels}
				/>
			{/each}
		</ol>
	{/if}

	{#if hasChildren && !isTreeCollapsed}
		<ol class="step-children">
			{#each step.children as child, i (child.id)}
				<ProofStepNode
					{declName}
					step={child}
					nextStep={step.children[i + 1] ?? null}
					depth={depth + 1}
					{collapsedIds}
					{expandedDetails}
					{loadingDetails}
					{selectedStepId}
					{activeLine}
					{showContextHover}
					{editableEnglish}
					{ontoggleTree}
					{ontoggleDetail}
					{onhoverSpans}
					{onselectStep}
					{onhoverContext}
					{onleaveContext}
					{oneditStep}
					{ondeleteStep}
					{resolveAtom}
					{theoremLevels}
				/>
			{/each}
		</ol>
	{/if}

	{#if showAfterDivider && endSpan}
		<button
			type="button"
			class="context-divider"
			aria-label={`Inspect proof context after line ${endSpan.endLine + 1}`}
			onmouseenter={emitAfterContext}
			onmouseleave={() => onleaveContext?.()}
			onfocus={emitAfterContext}
			onblur={() => onleaveContext?.()}
		>
			<span class="divider-line" aria-hidden="true"></span>
			<span class="divider-pill" aria-hidden="true">⊢</span>
			<span class="divider-line" aria-hidden="true"></span>
		</button>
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
		transition: background 120ms ease;
	}

	.step-row:hover {
		background: var(--color-surface-sunken);
	}

	.step-row.active {
		background: var(--color-brand-soft);
	}

	.step-row.selected {
		background: var(--color-brand-soft);
		outline: 1px solid var(--color-brand);
	}

	.kind-gap > .step-row {
		border-left: 3px solid var(--color-warning);
		background: var(--color-warning-soft);
	}

	.kind-branch > .step-row {
		font-weight: var(--weight-medium, 500);
	}

	.tree-toggle {
		flex: none;
		width: 1.1rem;
		padding: 0;
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		font-size: 0.75rem;
		cursor: pointer;
		line-height: 1;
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

	.inline-edit-form {
		display: flex;
		align-items: center;
		gap: 4px;
	}

	.inline-edit-input {
		flex: 1 1 auto;
		min-width: 0;
		padding: 3px 6px;
		border: 1px solid var(--color-brand);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: var(--font-body);
		font-size: var(--text-xs);
	}

	.inline-edit-btn {
		padding: 3px 7px;
		border: none;
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-brand);
		color: white;
		font-size: 0.7rem;
		font-weight: var(--weight-bold);
		cursor: pointer;
	}

	.inline-edit-cancel {
		padding: 3px 6px;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		background: transparent;
		color: var(--color-text-muted);
		font-size: 0.7rem;
		cursor: pointer;
	}

	.step-actions {
		display: inline-flex;
		gap: 2px;
		opacity: 0;
		transition: opacity 120ms ease;
	}

	.step-row:hover .step-actions,
	.step-row:focus-within .step-actions {
		opacity: 1;
	}

	.step-action-btn {
		padding: 0 4px;
		border: 1px solid transparent;
		border-radius: 3px;
		background: transparent;
		color: var(--color-text-muted);
		font-size: 0.72rem;
		line-height: 1.3;
		cursor: pointer;
	}

	.step-action-btn:hover {
		border-color: var(--color-border-subtle);
		background: var(--color-surface);
		color: var(--color-text);
	}

	.step-action-btn.danger:hover {
		color: var(--color-error);
		border-color: var(--color-error);
	}

	.detail-toggle {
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

	.detail-toggle:hover:not(:disabled) {
		border-color: var(--color-brand);
		color: var(--color-brand);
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

	.context-divider {
		display: flex;
		width: calc(100% - 1.4rem - 6px);
		padding: 0;
		border: none;
		background: transparent;
		align-items: center;
		gap: 6px;
		height: 8px;
		margin: 0 6px 0 1.4rem;
		opacity: 0;
		cursor: help;
		transition: opacity 140ms ease;
	}

	.context-divider:hover,
	.context-divider:focus-visible {
		opacity: 1;
		outline: none;
	}

	.divider-line {
		flex: 1 1 auto;
		height: 1px;
		background: var(--color-brand);
		opacity: 0.55;
	}

	.divider-pill {
		flex: none;
		padding: 0 5px;
		border-radius: 999px;
		background: var(--color-brand-soft);
		color: var(--color-brand);
		font-family: var(--font-mono);
		font-size: 0.65rem;
		line-height: 1.3;
		font-weight: var(--weight-bold);
	}
</style>
