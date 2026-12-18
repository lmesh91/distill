<script module lang="ts">
	import type { InteractiveStep, RpcSpan, TextPart } from '$lib/lean/client';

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

	export function partsToPlainSource(parts: TextPart[]): string {
		return parts
			.map((p) => {
				if (p.kind === 'math') return `$${p.text}$`;
				if (p.kind === 'code') return `\`${p.text}\``;
				if (p.kind === 'atom') return partsToPlainSource(p.children);
				return p.text;
			})
			.join('');
	}
</script>

<script lang="ts">
	import MathTextInput from '$lib/components/MathTextInput.svelte';
	import RichText from '$lib/components/RichText.svelte';
	import ProofStepNode from '$lib/components/ProofStepNode.svelte';
	import type { ContextHoverRequest } from '$lib/components/ProofContextPopover.svelte';
	import type { AtomInfo, AtomKind } from '$lib/lean/client';
	import { enrichPartsWithSpanAtoms, sanitizeEnglishOnlyParts } from '$lib/richText/parse';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		declName,
		step,
		nextStep = null,
		depth = 0,
		documentRevision = 0,
		collapsedIds,
		expandedDetails,
		loadingDetails,
		selectedStepId = null,
		activeLine = null,
		activeGapLine = null,
		showContextHover = false,
		editableEnglish = false,
		hideLineRefs = false,
		ontoggleTree,
		ontoggleDetail,
		onhoverSpans,
		onselectStep,
		onselectGapTarget,
		onhoverContext,
		onleaveContext,
		oneditStep,
		onrewordStep,
		ondeleteStep,
		oninsertStepBefore,
		oninsertStepAfter,
		onpeekLean,
		resolveAtom,
		theoremLevels
	}: {
		declName: string;
		step: InteractiveStep;
		nextStep?: InteractiveStep | null;
		depth?: number;
		documentRevision?: number;
		collapsedIds: Set<string>;
		expandedDetails: Map<string, InteractiveStep[]>;
		loadingDetails: Set<string>;
		selectedStepId?: string | null;
		activeLine?: number | null;
		activeGapLine?: number | null;
		showContextHover?: boolean;
		editableEnglish?: boolean;
		hideLineRefs?: boolean;
		ontoggleTree: (stepId: string) => void;
		ontoggleDetail: (declName: string, stepId: string) => void;
		onhoverSpans?: (spans: RpcSpan[]) => void;
		onselectStep?: (step: InteractiveStep, declName: string) => void;
		onselectGapTarget?: (line: number, character: number) => void;
		onhoverContext?: (req: ContextHoverRequest) => void;
		onleaveContext?: () => void;
		oneditStep?: (step: InteractiveStep, newEnglish: string) => void;
		onrewordStep?: (step: InteractiveStep, declName: string, newEnglish: string) => void;
		ondeleteStep?: (step: InteractiveStep) => void;
		oninsertStepBefore?: (step: InteractiveStep, english: string) => void | Promise<boolean>;
		oninsertStepAfter?: (step: InteractiveStep, english: string) => void | Promise<boolean>;
		onpeekLean?: (step: InteractiveStep) => void;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let editing = $state(false);
	let editDraft = $state('');
	let insertingPos = $state<'before' | 'after' | null>(null);
	let insertDraft = $state('');

	// Reset local inline editors whenever the step identity or document revision changes
	$effect(() => {
		void step.id;
		void documentRevision;
		editing = false;
		editDraft = '';
		insertingPos = null;
		insertDraft = '';
	});

	const hasChildren = $derived(step.children.length > 0);
	const isTreeCollapsed = $derived(collapsedIds.has(step.id));
	const detailSteps = $derived(expandedDetails.get(step.id));
	const isDetailOpen = $derived(detailSteps !== undefined);
	const isDetailLoading = $derived(loadingDetails.has(step.id));

	const primarySpan = $derived(step.leanSpans[0] ?? null);
	const endSpan = $derived(
		step.leanSpans.length > 0 ? step.leanSpans[step.leanSpans.length - 1] : null
	);
	const correspondenceState = $derived(step.correspondenceStatus ?? null);
	const displayParts: TextPart[] = $derived.by(() => {
		const enriched = enrichPartsWithSpanAtoms(step.text, step.spanAtoms);
		return hideLineRefs ? sanitizeEnglishOnlyParts(enriched) : enriched;
	});
	const isSelected = $derived(selectedStepId === step.id);
	const isTargetedGap = $derived(
		step.kind === 'gap' &&
			activeGapLine !== null &&
			primarySpan !== null &&
			primarySpan.startLine === activeGapLine
	);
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

	function handleRowClick() {
		onselectStep?.(step, declName);
		if (step.kind === 'gap' && primarySpan && onselectGapTarget) {
			onselectGapTarget(primarySpan.startLine, primarySpan.startChar);
		}
	}

	function startInlineEdit(event?: MouseEvent) {
		event?.stopPropagation();
		if (!editableEnglish || !primarySpan || (!oneditStep && !onrewordStep)) return;
		insertingPos = null;
		editDraft = partsToPlainSource(displayParts);
		editing = true;
	}

	function handleEditSubmit(text: string) {
		const trimmed = text.trim();
		if (!trimmed) return;
		if (oneditStep) {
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

	async function handleInsertSubmit(text: string) {
		const trimmed = text.trim();
		if (!trimmed || !insertingPos) return;
		const pos = insertingPos;
		insertingPos = null;
		insertDraft = '';
		if (pos === 'before') {
			await oninsertStepBefore?.(step, trimmed);
		} else {
			await oninsertStepAfter?.(step, trimmed);
		}
	}
</script>

<li
	class="step-item"
	class:kind-branch={step.kind === 'branch'}
	class:kind-claim={step.kind === 'claim'}
	class:kind-gap={step.kind === 'gap'}
	class:targeted-gap={isTargetedGap}
	data-step-id={step.id}
	data-step-origin={step.origin ?? 'generated'}
	data-lean-start-line={primarySpan?.startLine}
	data-lean-end-line={primarySpan?.endLine}
>
	{#if insertingPos === 'before'}
		<div
			class="inline-insert-form"
			title="Examples: Let x ∈ A · Assume P · We have P by ... · By extensionality · Therefore P"
		>
			<MathTextInput
				bind:value={insertDraft}
				autofocus={true}
				placeholder="Insert before — e.g. Let x ∈ A, Assume P, We have P by ..., By extensionality, Therefore P"
				ariaLabel="Insert proof step before"
				onsubmit={(val) => void handleInsertSubmit(val)}
				oncancel={() => {
					insertingPos = null;
					insertDraft = '';
				}}
			/>
			<button
				type="button"
				class="inline-edit-btn"
				onclick={() => void handleInsertSubmit(insertDraft)}
			>
				Insert
			</button>
			{#if oninsertStepAfter}
				<button
					type="button"
					class="inline-link-btn"
					title="Switch to inserting after this step"
					onclick={() => (insertingPos = 'after')}
				>
					After
				</button>
			{/if}
			<button
				type="button"
				class="inline-edit-cancel"
				onclick={() => {
					insertingPos = null;
					insertDraft = '';
				}}
			>
				Cancel
			</button>
		</div>
	{/if}

	<div
		class="step-row"
		class:selected={isSelected}
		class:active={isLineActive && !isSelected}
		onmouseenter={() => onhoverSpans?.(step.leanSpans)}
		onmouseleave={() => onhoverSpans?.([])}
		onclick={handleRowClick}
		ondblclick={(event) => {
			if (editableEnglish && primarySpan && !editing) {
				startInlineEdit(event);
			}
		}}
		onkeydown={(event) => {
			if (event.target !== event.currentTarget) return;
			if (event.key === 'Enter' && isSelected && editableEnglish && primarySpan && !editing) {
				event.preventDefault();
				startInlineEdit();
			} else if (event.key === 'Enter' || event.key === ' ') {
				event.preventDefault();
				handleRowClick();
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
				<div
					class="inline-edit-form"
					title="Examples: Let x ∈ A · Assume P · We have P by ... · By extensionality · Therefore P"
				>
					<MathTextInput
						bind:value={editDraft}
						autofocus={true}
						placeholder="Edit step — e.g. Let x ∈ A, Assume P, We have P by ..., By extensionality, Therefore P"
						ariaLabel="Edit proof step"
						onsubmit={handleEditSubmit}
						oncancel={() => (editing = false)}
					/>
					<div class="inline-edit-controls">
						<button
							type="button"
							class="inline-edit-btn"
							onclick={(e) => {
								e.stopPropagation();
								handleEditSubmit(editDraft);
							}}
						>
							Save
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
						{#if onrewordStep}
							<button
								type="button"
								class="inline-link-btn"
								title="Update display wording only (marks wording as unverified)"
								onclick={handleRewordOnly}
							>
								Keep wording only
							</button>
						{/if}
					</div>
				</div>
			{:else}
				<span class="step-text">
					<RichText parts={displayParts} {resolveAtom} {theoremLevels} />
				</span>
				{#if correspondenceState === 'unverified_reword'}
					<span
						class="correspondence-pill unverified"
						title="Wording was edited without re-checking against the formal proof"
					>
						Unverified wording
					</span>
				{:else if correspondenceState === 'disputed'}
					<span
						class="correspondence-pill disputed"
						title="Underlying formal proof changed after this wording was written"
					>
						Needs check
					</span>
				{/if}
				{#if isTargetedGap}
					<span class="gap-target-pill">Active branch</span>
				{/if}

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
							Hide detail
						{:else}
							Show detail
						{/if}
					</button>
				{/if}
			{/if}
		</div>

		{#if editableEnglish && primarySpan && !editing}
			<span class="step-actions">
				{#if oneditStep || onrewordStep}
					<button
						type="button"
						class="step-action-btn"
						title="Edit step (double-click)"
						aria-label="Edit step"
						onclick={startInlineEdit}
					>
						✎
					</button>
				{/if}
				{#if (oninsertStepAfter || oninsertStepBefore) && step.kind !== 'gap'}
					<button
						type="button"
						class="step-action-btn"
						title="Insert a step after this one"
						aria-label="Insert step"
						onclick={(e) => {
							e.stopPropagation();
							editing = false;
							insertDraft = '';
							insertingPos = oninsertStepAfter ? 'after' : 'before';
						}}
					>
						+
					</button>
				{/if}
				{#if onpeekLean && hideLineRefs}
					<button
						type="button"
						class="step-action-btn"
						title="View corresponding Lean code in Split view"
						aria-label="Peek Lean code"
						onclick={(e) => {
							e.stopPropagation();
							onpeekLean?.(step);
						}}
					>
						&lt;&gt;
					</button>
				{/if}
				{#if ondeleteStep}
					<button
						type="button"
						class="step-action-btn danger"
						title={hasChildren ? 'Delete this step and all of its sub-steps' : 'Delete this step'}
						aria-label={hasChildren ? 'Delete step and sub-steps' : 'Delete step'}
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

		{#if primarySpan && !hideLineRefs}
			<span class="line-ref" title={`Lean line ${primarySpan.startLine + 1}`}>
				L{primarySpan.startLine + 1}
			</span>
		{/if}
	</div>

	{#if insertingPos === 'after'}
		<div
			class="inline-insert-form"
			title="Examples: Let x ∈ A · Assume P · We have P by ... · By extensionality · Therefore P"
		>
			<MathTextInput
				bind:value={insertDraft}
				autofocus={true}
				placeholder="Insert after — e.g. Let x ∈ A, Assume P, We have P by ..., By extensionality, Therefore P"
				ariaLabel="Insert proof step after"
				onsubmit={(val) => void handleInsertSubmit(val)}
				oncancel={() => {
					insertingPos = null;
					insertDraft = '';
				}}
			/>
			<button
				type="button"
				class="inline-edit-btn"
				onclick={() => void handleInsertSubmit(insertDraft)}
			>
				Insert
			</button>
			{#if oninsertStepBefore}
				<button
					type="button"
					class="inline-link-btn"
					title="Switch to inserting before this step"
					onclick={() => (insertingPos = 'before')}
				>
					Before
				</button>
			{/if}
			<button
				type="button"
				class="inline-edit-cancel"
				onclick={() => {
					insertingPos = null;
					insertDraft = '';
				}}
			>
				Cancel
			</button>
		</div>
	{/if}

	{#if isDetailOpen && detailSteps && detailSteps.length > 0}
		<ol class="step-children detail-expansion">
			{#each detailSteps as child, i (child.id)}
				<ProofStepNode
					{declName}
					step={child}
					nextStep={detailSteps[i + 1] ?? null}
					depth={depth + 1}
					{documentRevision}
					{collapsedIds}
					{expandedDetails}
					{loadingDetails}
					{selectedStepId}
					{activeLine}
					{activeGapLine}
					{showContextHover}
					{editableEnglish}
					{hideLineRefs}
					{ontoggleTree}
					{ontoggleDetail}
					{onhoverSpans}
					{onselectStep}
					{onselectGapTarget}
					{onhoverContext}
					{onleaveContext}
					{oneditStep}
					{onrewordStep}
					{ondeleteStep}
					{oninsertStepBefore}
					{oninsertStepAfter}
					{onpeekLean}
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
					{documentRevision}
					{collapsedIds}
					{expandedDetails}
					{loadingDetails}
					{selectedStepId}
					{activeLine}
					{activeGapLine}
					{showContextHover}
					{editableEnglish}
					{hideLineRefs}
					{ontoggleTree}
					{ontoggleDetail}
					{onhoverSpans}
					{onselectStep}
					{onselectGapTarget}
					{onhoverContext}
					{onleaveContext}
					{oneditStep}
					{onrewordStep}
					{ondeleteStep}
					{oninsertStepBefore}
					{oninsertStepAfter}
					{onpeekLean}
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
		position: relative;
		display: flex;
		align-items: baseline;
		gap: var(--space-1);
		padding: 4px 8px;
		border-radius: calc(var(--radius) - 1px);
		cursor: pointer;
		transition: background 120ms ease;
	}

	.step-row:hover {
		background: color-mix(in srgb, var(--color-surface-sunken) 75%, transparent);
	}

	.step-row.active {
		background: var(--color-brand-soft);
	}

	.step-row.selected {
		background: var(--color-brand-soft);
		outline: 1px solid color-mix(in srgb, var(--color-brand) 55%, transparent);
	}

	.kind-gap > .step-row {
		border-left: 3px solid var(--color-warning);
		background: var(--color-warning-soft);
	}

	.targeted-gap > .step-row {
		border-left: 3px solid var(--color-brand);
		outline: 1px solid var(--color-brand);
	}

	.gap-target-pill {
		display: inline-block;
		margin-left: var(--space-2);
		padding: 0 6px;
		border-radius: 999px;
		background: var(--color-brand-soft);
		color: var(--color-brand);
		font-family: var(--font-body);
		font-size: 0.68rem;
		font-weight: var(--weight-bold);
	}

	.correspondence-pill {
		display: inline-block;
		margin-left: var(--space-2);
		padding: 1px 7px;
		border-radius: 999px;
		font-family: var(--font-body);
		font-size: 0.68rem;
		font-weight: var(--weight-medium, 500);
		vertical-align: baseline;
	}

	.correspondence-pill.unverified {
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	.correspondence-pill.disputed {
		background: var(--color-error-soft);
		color: var(--color-error);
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
		flex-direction: column;
		gap: 6px;
		padding: 4px 0;
	}

	.inline-edit-controls {
		display: flex;
		align-items: center;
		gap: 6px;
	}

	.inline-insert-form {
		display: flex;
		align-items: center;
		gap: 6px;
		margin: 4px 0 4px 1.4rem;
	}

	.inline-edit-btn {
		padding: 3px 9px;
		border: none;
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-brand);
		color: var(--color-text-on-brand, #ffffff);
		font-family: var(--font-body);
		font-size: 0.72rem;
		font-weight: var(--weight-bold);
		cursor: pointer;
	}

	.inline-edit-cancel {
		padding: 3px 8px;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.72rem;
		cursor: pointer;
	}

	.inline-link-btn {
		padding: 2px 4px;
		border: none;
		background: transparent;
		color: var(--color-text-subtle);
		font-family: var(--font-body);
		font-size: 0.72rem;
		text-decoration: underline;
		text-underline-offset: 2px;
		cursor: pointer;
	}

	.inline-link-btn:hover {
		color: var(--color-text);
	}

	.step-actions {
		flex: none;
		display: inline-flex;
		align-items: center;
		gap: 2px;
		padding: 1px 4px;
		border: 1px solid var(--color-border-subtle);
		border-radius: 999px;
		background: var(--color-surface);
		opacity: 0;
		transition: opacity 120ms ease;
	}

	.step-row:hover .step-actions,
	.step-row:focus-within .step-actions {
		opacity: 1;
	}

	.step-action-btn {
		padding: 1px 5px;
		border: none;
		border-radius: 999px;
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.72rem;
		line-height: 1.3;
		cursor: pointer;
	}

	.step-action-btn:hover {
		background: var(--color-surface-sunken);
		color: var(--color-text);
	}

	.step-action-btn.danger:hover {
		color: var(--color-error);
		background: var(--color-error-soft);
	}

	.detail-toggle {
		margin-left: var(--space-2);
		padding: 1px 8px;
		border: 1px solid var(--color-border-subtle);
		border-radius: 999px;
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.7rem;
		cursor: pointer;
		vertical-align: baseline;
		transition: border-color 120ms ease, color 120ms ease, background 120ms ease;
	}

	.detail-toggle:hover:not(:disabled) {
		border-color: var(--color-brand);
		background: var(--color-brand-soft);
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
		border-left-color: color-mix(in srgb, var(--color-brand) 65%, transparent);
		background: color-mix(in srgb, var(--color-surface-sunken) 55%, transparent);
		border-radius: 0 calc(var(--radius) - 2px) calc(var(--radius) - 2px) 0;
		padding-top: 3px;
		padding-bottom: 3px;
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
