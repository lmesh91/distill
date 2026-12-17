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

	/**
	 * Computes the full 0-based `[startLine, endLine]` span covering `step` and all of its
	 * descendants, so deleting a non-leaf step removes its entire subtree in Lean.
	 */
	export function subtreeLineRange(
		step: InteractiveStep
	): { startLine: number; endLine: number } | null {
		let minStart = Infinity;
		let maxEnd = -1;
		const visit = (node: InteractiveStep) => {
			for (const sp of node.leanSpans) {
				if (sp.startLine < minStart) minStart = sp.startLine;
				if (sp.endLine > maxEnd) maxEnd = sp.endLine;
			}
			for (const child of node.children) visit(child);
		};
		visit(step);
		if (maxEnd < 0 || minStart === Infinity) return null;
		return { startLine: minStart, endLine: maxEnd };
	}
</script>

<script lang="ts">
	import MathTextInput from '$lib/components/MathTextInput.svelte';
	import RichText from '$lib/components/RichText.svelte';
	import ProofStepNode from '$lib/components/ProofStepNode.svelte';
	import type { ContextHoverRequest } from '$lib/components/ProofContextPopover.svelte';
	import type { AtomInfo, AtomKind, TextPart } from '$lib/lean/client';
	import { parseRichTextParts } from '$lib/richText/parse';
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
		userEnglishMap,
		userDetailsMap,
		ontoggleTree,
		ontoggleDetail,
		onhoverSpans,
		onselectStep,
		onhoverContext,
		onleaveContext,
		oneditStep,
		onrewordStep,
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
		userEnglishMap?: Map<string, string>;
		userDetailsMap?: Map<string, string[]>;
		ontoggleTree: (stepId: string) => void;
		ontoggleDetail: (declName: string, stepId: string) => void;
		onhoverSpans?: (spans: RpcSpan[]) => void;
		onselectStep?: (step: InteractiveStep, declName: string) => void;
		onhoverContext?: (req: ContextHoverRequest) => void;
		onleaveContext?: () => void;
		oneditStep?: (step: InteractiveStep, newEnglish: string) => void;
		onrewordStep?: (step: InteractiveStep, declName: string, newEnglish: string) => void;
		ondeleteStep?: (step: InteractiveStep) => void;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let editing = $state(false);
	let editDraft = $state('');
	let localDetailOpen = $state(false);

	const hasChildren = $derived(step.children.length > 0);
	const isLeaf = $derived(!hasChildren && !step.hasExpansion);
	const isTreeCollapsed = $derived(collapsedIds.has(step.id));
	const detailSteps = $derived(expandedDetails.get(step.id));
	const isDetailOpen = $derived(detailSteps !== undefined);
	const isDetailLoading = $derived(loadingDetails.has(step.id));

	const primarySpan = $derived(step.leanSpans[0] ?? null);
	const endSpan = $derived(
		step.leanSpans.length > 0 ? step.leanSpans[step.leanSpans.length - 1] : null
	);
	const lineKey = $derived(primarySpan ? `${declName}:${primarySpan.startLine}` : step.id);
	const customEnglish = $derived(
		userEnglishMap?.get(step.id) ?? (primarySpan ? userEnglishMap?.get(lineKey) : undefined)
	);
	const customDetails = $derived(
		userDetailsMap?.get(step.id) ?? (primarySpan ? userDetailsMap?.get(lineKey) : undefined) ?? []
	);
	const displayParts: TextPart[] = $derived(
		customEnglish ? parseRichTextParts(customEnglish) : step.text
	);
	const hasAnyDetails = $derived(step.hasExpansion || customDetails.length > 0);
	const isSelected = $derived(selectedStepId === step.id);
	const isLineActive = $derived.by(() => {
		if (activeLine === null || step.leanSpans.length === 0) return false;
		return step.leanSpans.some(
			(span) => activeLine >= span.startLine && activeLine <= span.endLine
		);
	});

	const showAfterDivider = $derived.by(() => {
		if (!showContextHover || !endSpan) return false;
		if (nextStep && stepsShareTactic(step, nextStep)) return false;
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

	function partsToPlainSource(parts: TextPart[]): string {
		return parts
			.map((p) => {
				if (p.kind === 'math') return `$${p.text}$`;
				if (p.kind === 'code') return `\`${p.text}\``;
				if (p.kind === 'atom') return partsToPlainSource(p.children);
				return p.text;
			})
			.join('');
	}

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
		editDraft = customEnglish ?? partsToPlainSource(step.text);
		editing = true;
	}

	function handleEditSubmit(text: string) {
		const trimmed = text.trim();
		if (!trimmed) return;
		if (isLeaf && oneditStep) {
			oneditStep(step, trimmed);
		} else {
			onrewordStep?.(step, declName, trimmed);
		}
		editing = false;
		editDraft = '';
	}

	function handleRewordOnly(event: MouseEvent) {
		event.stopPropagation();
		const trimmed = editDraft.trim();
		if (!trimmed) return;
		onrewordStep?.(step, declName, trimmed);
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
			if (event.target !== event.currentTarget) return;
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
				<div class="inline-edit-form">
					<MathTextInput
						bind:value={editDraft}
						autofocus={true}
						placeholder={isLeaf
							? 'Edit this leaf step in English…'
							: 'Reword this step in English…'}
						ariaLabel={isLeaf ? 'Edit leaf step' : 'Reword non-leaf step'}
						onsubmit={handleEditSubmit}
						oncancel={() => (editing = false)}
					/>
					<button
						type="button"
						class="inline-edit-btn"
						onclick={(e) => {
							e.stopPropagation();
							handleEditSubmit(editDraft);
						}}
					>
						{isLeaf ? 'Apply' : 'Reword'}
					</button>
					{#if isLeaf && onrewordStep}
						<button
							type="button"
							class="inline-edit-cancel"
							title="Update English wording only without changing Lean"
							onclick={handleRewordOnly}
						>
							Reword only
						</button>
					{/if}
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
				</div>
			{:else}
				<span class="step-text">
					<RichText parts={displayParts} {resolveAtom} {theoremLevels} />
				</span>

				{#if hasAnyDetails}
					<button
						type="button"
						class="detail-toggle"
						aria-expanded={isDetailOpen || localDetailOpen}
						disabled={isDetailLoading}
						onclick={(event) => {
							event.stopPropagation();
							const nextOpen = !(isDetailOpen || localDetailOpen);
							if (step.hasExpansion && isDetailOpen !== nextOpen) ontoggleDetail(declName, step.id);
							if (customDetails.length > 0) localDetailOpen = nextOpen;
						}}
					>
						{#if isDetailLoading}
							Loading…
						{:else if isDetailOpen || localDetailOpen}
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
				{#if isLeaf ? oneditStep : onrewordStep}
					<button
						type="button"
						class="step-action-btn"
						title={isLeaf
							? 'Edit this leaf step in English'
							: 'Reword this step (non-leaf steps can only be reworded)'}
						aria-label={isLeaf ? 'Edit leaf step' : 'Reword step'}
						onclick={startInlineEdit}
					>
						✎
					</button>
				{/if}
				{#if ondeleteStep}
					<button
						type="button"
						class="step-action-btn danger"
						title={hasChildren ? 'Delete this step and all of its children' : 'Delete this step'}
						aria-label={hasChildren ? 'Delete step and children' : 'Delete step'}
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

	{#if localDetailOpen && customDetails.length > 0}
		<ul class="step-children detail-expansion formal-details-list">
			{#each customDetails as detail, idx (idx)}
				<li class="formal-detail-item">
					<RichText parts={parseRichTextParts(detail)} {resolveAtom} {theoremLevels} />
				</li>
			{/each}
		</ul>
	{/if}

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
					{userEnglishMap}
					{userDetailsMap}
					{ontoggleTree}
					{ontoggleDetail}
					{onhoverSpans}
					{onselectStep}
					{onhoverContext}
					{onleaveContext}
					{oneditStep}
					{onrewordStep}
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
					{userEnglishMap}
					{userDetailsMap}
					{ontoggleTree}
					{ontoggleDetail}
					{onhoverSpans}
					{onselectStep}
					{onhoverContext}
					{onleaveContext}
					{oneditStep}
					{onrewordStep}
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

	.formal-details-list {
		list-style: disc;
		padding-left: 1.5rem;
		margin: 0.2rem 0 0.3rem 1.1rem;
		color: var(--color-text-muted);
		font-size: 0.9rem;
	}

	.formal-detail-item {
		padding: 2px 0;
		line-height: 1.45;
	}
</style>
