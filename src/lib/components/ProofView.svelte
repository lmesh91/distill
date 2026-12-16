<script lang="ts">
	import { SvelteMap, SvelteSet } from 'svelte/reactivity';
	import RichText from '$lib/components/RichText.svelte';
	import ProofStepNode from '$lib/components/ProofStepNode.svelte';
	import type { ContextHoverRequest } from '$lib/components/ProofContextPopover.svelte';
	import type {
		AtomInfo,
		AtomKind,
		DocumentInspection,
		InteractiveStep,
		LineTranslation,
		RpcSpan,
		VerificationSummary
	} from '$lib/lean/client';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		inspection = null,
		fallbackLines = [],
		translationError = false,
		activeLine = null,
		selectedStepId = null,
		syncScroll = $bindable(true),
		showSyncScroll = true,
		showContextHover = false,
		heading = 'English proof',
		headingId,
		onhoverSpans,
		onselectStep,
		onscrollLine,
		onhoverContext,
		onleaveContext,
		resolveAtom,
		expandStep,
		theoremLevels
	}: {
		inspection?: DocumentInspection | null;
		fallbackLines?: LineTranslation[];
		translationError?: boolean;
		activeLine?: number | null;
		selectedStepId?: string | null;
		syncScroll?: boolean;
		showSyncScroll?: boolean;
		showContextHover?: boolean;
		heading?: string;
		headingId?: string;
		onhoverSpans?: (spans: RpcSpan[]) => void;
		onselectStep?: (step: InteractiveStep, declName: string) => void;
		onscrollLine?: (line: number) => void;
		onhoverContext?: (req: ContextHoverRequest) => void;
		onleaveContext?: () => void;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		expandStep?: (declName: string, stepId: string) => Promise<InteractiveStep[]>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let scrollContainer = $state<HTMLDivElement>();
	let collapsedIds = new SvelteSet<string>();
	let expandedDetails = new SvelteMap<string, InteractiveStep[]>();
	let loadingDetails = new SvelteSet<string>();
	let suppressScrollEmitUntil = 0;

	// Clear cached expansions when the inspection document changes
	$effect(() => {
		void inspection;
		expandedDetails.clear();
		loadingDetails.clear();
	});

	function collectParentIds(steps: InteractiveStep[], out: string[] = []): string[] {
		for (const step of steps) {
			if (step.children.length > 0) {
				out.push(step.id);
				collectParentIds(step.children, out);
			}
		}
		return out;
	}

	function expandAll() {
		collapsedIds.clear();
	}

	function collapseAll() {
		if (!inspection) return;
		const ids: string[] = [];
		for (const decl of inspection.declarations) {
			collectParentIds(decl.steps, ids);
		}
		collapsedIds.clear();
		for (const id of ids) collapsedIds.add(id);
		expandedDetails.clear();
	}

	function toggleTree(stepId: string) {
		if (collapsedIds.has(stepId)) collapsedIds.delete(stepId);
		else collapsedIds.add(stepId);
	}

	async function toggleDetail(declName: string, stepId: string) {
		if (expandedDetails.has(stepId)) {
			expandedDetails.delete(stepId);
			return;
		}
		if (!expandStep || loadingDetails.has(stepId)) return;
		loadingDetails.add(stepId);
		try {
			const steps = await expandStep(declName, stepId);
			expandedDetails.set(stepId, steps);
		} finally {
			loadingDetails.delete(stepId);
		}
	}

	function verificationBadge(v: VerificationSummary): { label: string; kind: string } {
		if (v.status === 'verified' && v.proofVerified && !v.hasSorry && !v.hasGaps) {
			return { label: 'Verified', kind: 'verified' };
		}
		if (v.hasSorry) return { label: 'Partial (sorry)', kind: 'partial' };
		if (v.hasGaps || v.status === 'partial') return { label: 'Partial', kind: 'partial' };
		if (v.status === 'error') return { label: 'Error', kind: 'error' };
		return { label: 'Unverified', kind: 'unverified' };
	}

	function emitBeforeFirstStep(span: RpcSpan, event: MouseEvent | FocusEvent) {
		if (!showContextHover || !onhoverContext) return;
		const rect = (event.currentTarget as HTMLElement).getBoundingClientRect();
		onhoverContext({
			line: span.startLine,
			character: span.startChar,
			phase: 'before',
			anchorRect: { top: rect.top, bottom: rect.bottom, left: rect.left, right: rect.right }
		});
	}

	/** Scroll the proof view to align semantically with a 0-based Lean line number. */
	export function scrollToLeanLine(line: number) {
		if (!syncScroll || !scrollContainer) return;
		const nodes = Array.from(
			scrollContainer.querySelectorAll<HTMLElement>('[data-lean-start-line]')
		);
		if (nodes.length === 0) return;

		let best: HTMLElement | null = null;
		let bestDist = Infinity;
		for (const node of nodes) {
			const start = Number(node.dataset.leanStartLine);
			const end = Number(node.dataset.leanEndLine ?? start);
			if (Number.isNaN(start)) continue;
			if (line >= start && line <= end) {
				best = node;
				break;
			}
			const dist = Math.abs(start - line);
			if (dist < bestDist) {
				bestDist = dist;
				best = node;
			}
		}

		if (best) {
			suppressScrollEmitUntil = Date.now() + 260;
			const containerRect = scrollContainer.getBoundingClientRect();
			const nodeRect = best.getBoundingClientRect();
			const targetTop = scrollContainer.scrollTop + (nodeRect.top - containerRect.top) - 24;
			scrollContainer.scrollTo({ top: Math.max(0, targetTop), behavior: 'auto' });
		}
	}

	function handleScroll() {
		if (!syncScroll || !onscrollLine || !scrollContainer) return;
		if (Date.now() < suppressScrollEmitUntil) return;
		const containerTop = scrollContainer.getBoundingClientRect().top + 16;
		const nodes = scrollContainer.querySelectorAll<HTMLElement>('[data-lean-start-line]');
		for (const node of nodes) {
			const rect = node.getBoundingClientRect();
			if (rect.bottom >= containerTop) {
				const line = Number(node.dataset.leanStartLine);
				if (!Number.isNaN(line)) onscrollLine(line);
				break;
			}
		}
	}
</script>

<div class="proof-view">
	<div class="proof-toolbar">
		{#if heading}
			<h2 id={headingId} class="panel-heading">{heading}</h2>
		{/if}
		{#if inspection && inspection.declarations.length > 0}
			<div class="toolbar-right">
				<div class="toolbar-buttons">
					<button type="button" class="mini-btn" onclick={expandAll}>Expand all</button>
					<button type="button" class="mini-btn" onclick={collapseAll}>Collapse</button>
				</div>
				{#if showSyncScroll}
					<label class="sync-toggle">
						<input type="checkbox" bind:checked={syncScroll} />
						<span>Sync</span>
					</label>
				{/if}
			</div>
		{/if}
	</div>

	<div class="proof-scroll" bind:this={scrollContainer} onscroll={handleScroll}>
		{#if translationError}
			<p class="notice" role="status">
				Translation unavailable. Ensure you import Distill as your first line.
			</p>
		{/if}

		{#if inspection && inspection.declarations.length > 0}
			{#each inspection.declarations as decl (decl.id)}
				{@const badge = verificationBadge(decl.verification)}
				{@const firstSpan = decl.steps[0]?.leanSpans[0] ?? null}
				<article
					class="decl-block"
					data-lean-start-line={decl.span.startLine}
					data-lean-end-line={decl.span.endLine}
				>
					<header class="decl-header">
						<div class="decl-title">
							<span class="decl-role">{decl.role}</span>
							{#if decl.declName && !decl.declName.startsWith('_example')}
								<code class="decl-name">{decl.declName}</code>
							{/if}
						</div>
						<span class="verify-badge verify-{badge.kind}">{badge.label}</span>
					</header>

					{#if decl.statement && decl.statement.length > 0}
						<div class="decl-statement">
							<RichText parts={decl.statement} {resolveAtom} {theoremLevels} />
						</div>
					{/if}

					{#if decl.steps.length > 0}
						<div class="proof-heading">Proof.</div>
						{#if showContextHover && firstSpan}
							<button
								type="button"
								class="context-divider"
								aria-label={`Inspect initial proof context before line ${firstSpan.startLine + 1}`}
								onmouseenter={(e) => emitBeforeFirstStep(firstSpan, e)}
								onmouseleave={() => onleaveContext?.()}
								onfocus={(e) => emitBeforeFirstStep(firstSpan, e)}
								onblur={() => onleaveContext?.()}
							>
								<span class="divider-line" aria-hidden="true"></span>
								<span class="divider-pill" aria-hidden="true">⊢</span>
								<span class="divider-line" aria-hidden="true"></span>
							</button>
						{/if}
						<ol class="step-root">
							{#each decl.steps as step, i (step.id)}
								<ProofStepNode
									declName={decl.declName}
									{step}
									nextStep={decl.steps[i + 1] ?? null}
									{collapsedIds}
									{expandedDetails}
									{loadingDetails}
									{selectedStepId}
									{activeLine}
									{showContextHover}
									ontoggleTree={toggleTree}
									ontoggleDetail={toggleDetail}
									{onhoverSpans}
									{onselectStep}
									{onhoverContext}
									{onleaveContext}
									{resolveAtom}
									{theoremLevels}
								/>
							{/each}
						</ol>
					{/if}
				</article>
			{/each}
		{:else if fallbackLines.length > 0}
			<ol class="fallback-lines">
				{#each fallbackLines as { line, english }, index (index)}
					<li data-lean-start-line={line} data-lean-end-line={line}>
						<span class="line-number">{line + 1}</span>
						<span class="english">
							<RichText parts={english} {resolveAtom} {theoremLevels} />
						</span>
					</li>
				{/each}
			</ol>
		{:else if !translationError}
			<p class="empty">Write a Lean theorem or proof to see its interactive English exposition.</p>
		{/if}
	</div>
</div>

<style>
	.proof-view {
		display: flex;
		flex-direction: column;
		height: 100%;
		min-height: 0;
	}

	.proof-toolbar {
		display: flex;
		flex: none;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		padding: var(--space-2) var(--space-3);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
		font-family: var(--font-body);
		font-size: var(--text-xs);
	}

	.panel-heading {
		margin: 0;
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
		line-height: 1.4;
		white-space: nowrap;
	}

	.toolbar-right {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2);
	}

	.toolbar-buttons {
		display: flex;
		gap: var(--space-1);
	}

	.mini-btn {
		padding: 2px 6px;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface);
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.72rem;
		cursor: pointer;
	}

	.mini-btn:hover {
		color: var(--color-text);
		border-color: var(--color-border);
	}

	.sync-toggle {
		display: inline-flex;
		align-items: center;
		gap: 5px;
		color: var(--color-text-muted);
		cursor: pointer;
		user-select: none;
	}

	.proof-scroll {
		flex: 1 1 auto;
		min-height: 0;
		overflow-y: auto;
		padding: var(--space-3);
	}

	.decl-block {
		margin-bottom: var(--space-4);
	}

	.decl-header {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		margin-bottom: var(--space-2);
	}

	.decl-title {
		display: flex;
		align-items: baseline;
		gap: var(--space-2);
		min-width: 0;
	}

	.decl-role {
		font-family: var(--font-body);
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
		color: var(--color-text);
	}

	.decl-name {
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		color: var(--color-text-muted);
		overflow-wrap: anywhere;
	}

	.verify-badge {
		flex: none;
		padding: 1px 7px;
		border-radius: 999px;
		font-family: var(--font-body);
		font-size: 0.7rem;
		font-weight: var(--weight-bold);
	}

	.verify-verified {
		background: var(--color-success-soft);
		color: var(--color-success);
	}

	.verify-partial {
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	.verify-error {
		background: var(--color-error-soft);
		color: var(--color-error);
	}

	.verify-unverified {
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
	}

	.decl-statement {
		margin-bottom: var(--space-2);
		padding: var(--space-2) var(--space-3);
		border-left: 3px solid var(--color-brand);
		background: var(--color-surface-sunken);
		border-radius: 0 calc(var(--radius) - 2px) calc(var(--radius) - 2px) 0;
	}

	.proof-heading {
		font-style: italic;
		font-weight: var(--weight-bold);
		color: var(--color-text-muted);
		margin: var(--space-2) 0 var(--space-1);
		font-size: var(--text-sm);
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
		margin: 0 6px 2px 1.4rem;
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

	.step-root {
		margin: 0;
		padding: 0;
		list-style: none;
	}

	.fallback-lines {
		margin: 0;
		padding: 0;
		list-style: none;
	}

	.fallback-lines li {
		display: flex;
		gap: var(--space-3);
		margin-bottom: var(--space-2);
	}

	.line-number {
		flex: none;
		min-width: 1.5rem;
		color: var(--color-text-subtle);
		font-family: var(--font-body);
		font-variant-numeric: tabular-nums;
		text-align: right;
	}

	.english {
		min-width: 0;
		overflow-wrap: anywhere;
	}

	.notice,
	.empty {
		margin: var(--space-2) 0;
		color: var(--color-text-subtle);
		font-family: var(--font-body);
		font-size: var(--text-sm);
	}
</style>
