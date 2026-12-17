<script lang="ts">
	import { SvelteMap, SvelteSet } from 'svelte/reactivity';
	import EnglishComposer from '$lib/components/EnglishComposer.svelte';
	import MathTextInput from '$lib/components/MathTextInput.svelte';
	import RichText from '$lib/components/RichText.svelte';
	import ProofStepNode from '$lib/components/ProofStepNode.svelte';
	import type { ContextHoverRequest } from '$lib/components/ProofContextPopover.svelte';
	import type {
		ApplyEnglishStepResult,
		AtomInfo,
		AtomKind,
		ComposedDeclKind,
		DocumentInspection,
		InteractiveDecl,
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
		editableEnglish = false,
		typewriterBusy = false,
		lastEnglishResult = null,
		permissionDeclId = null,
		heading = 'English proof',
		headingId,
		onhoverSpans,
		onselectStep,
		onscrollLine,
		onhoverContext,
		onleaveContext,
		onsubmitEnglishStep,
		onselectCandidate,
		oninsertGap,
		userEnglishMap,
		userDetailsMap,
		oneditStep,
		onrewordStep,
		ondeleteStep,
		onallowHole,
		ondismissPermission,
		oncomposeDecl,
		onfocusDecl,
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
		editableEnglish?: boolean;
		typewriterBusy?: boolean;
		lastEnglishResult?: ApplyEnglishStepResult | null;
		permissionDeclId?: string | null;
		heading?: string;
		headingId?: string;
		onhoverSpans?: (spans: RpcSpan[]) => void;
		onselectStep?: (step: InteractiveStep, declName: string) => void;
		onscrollLine?: (line: number) => void;
		onhoverContext?: (req: ContextHoverRequest) => void;
		onleaveContext?: () => void;
		onsubmitEnglishStep?: (decl: InteractiveDecl, english: string) => void | Promise<boolean>;
		onselectCandidate?: (decl: InteractiveDecl, english: string, candidateId: string) => void;
		oninsertGap?: (decl: InteractiveDecl) => void;
		userEnglishMap?: Map<string, string>;
		userDetailsMap?: Map<string, string[]>;
		oneditStep?: (step: InteractiveStep, newEnglish: string) => void;
		onrewordStep?: (step: InteractiveStep, declName: string, newEnglish: string) => void;
		ondeleteStep?: (step: InteractiveStep) => void;
		onallowHole?: (decl: InteractiveDecl, english: string) => void;
		ondismissPermission?: () => void;
		oncomposeDecl?: (
			kind: ComposedDeclKind,
			name: string,
			statement: string,
			extra: string
		) => Promise<boolean> | boolean;
		onfocusDecl?: (decl: InteractiveDecl) => void;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		expandStep?: (declName: string, stepId: string) => Promise<InteractiveStep[]>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let scrollContainer = $state<HTMLDivElement>();
	let collapsedIds = new SvelteSet<string>();
	let expandedDetails = new SvelteMap<string, InteractiveStep[]>();
	let loadingDetails = new SvelteSet<string>();
	let composerOpen = $state(false);
	let pinnedDeclId = $state<string | null>(null);
	let prevDeclCount = 0;
	let inlineDraftByDecl = new SvelteMap<string, string>();

	$effect(() => {
		const count = inspection?.declarations.length ?? 0;
		if (count > prevDeclCount && prevDeclCount > 0) {
			pinnedDeclId = null;
		}
		prevDeclCount = count;
	});
	let suppressScrollEmitUntil = 0;

	const PROSE_ROLES = new Set(['Passage', 'Note']);
	const NON_PROOF_ROLES = new Set([
		'Passage',
		'Note',
		'Definition',
		'Structure',
		'Inductive',
		'Axiom',
		'Concept',
		'Notation'
	]);

	function isProseRole(role: string): boolean {
		return PROSE_ROLES.has(role);
	}

	function isProofRole(role: string): boolean {
		return !NON_PROOF_ROLES.has(role);
	}

	/** Which proof declaration currently hosts the English typewriter. */
	const activeProofDeclId = $derived.by(() => {
		if (!editableEnglish || !inspection) return null;
		const proofDecls = inspection.declarations.filter((d) => isProofRole(d.role));
		if (proofDecls.length === 0) return null;
		if (pinnedDeclId && proofDecls.some((d) => d.id === pinnedDeclId)) {
			return pinnedDeclId;
		}
		if (activeLine !== null) {
			const atCursor = proofDecls.find(
				(d) => activeLine >= d.span.startLine && activeLine <= d.span.endLine
			);
			if (atCursor) return atCursor.id;
		}
		const firstPartial = proofDecls.find(
			(d) =>
				d.verification.hasSorry || d.verification.hasGaps || d.verification.status !== 'verified'
		);
		return (firstPartial ?? proofDecls[0]).id;
	});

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
		<div class="toolbar-right">
			{#if editableEnglish && oncomposeDecl}
				<button
					type="button"
					class="mini-btn accent"
					aria-expanded={composerOpen}
					onclick={() => (composerOpen = !composerOpen)}
				>
					{composerOpen ? 'Close composer' : '+ Add to document'}
				</button>
			{/if}
			{#if inspection && inspection.declarations.length > 0}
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
			{/if}
		</div>
	</div>

	<div class="proof-scroll" bind:this={scrollContainer} onscroll={handleScroll}>
		{#if editableEnglish && oncomposeDecl}
			<EnglishComposer bind:open={composerOpen} oninsert={oncomposeDecl} />
		{/if}

		{#if translationError}
			<p class="notice" role="status">
				Translation unavailable. Ensure you import Distill as your first line.
			</p>
		{/if}

		{#if inspection && inspection.declarations.length > 0}
			{#each inspection.declarations as decl (decl.id)}
				{#if isProseRole(decl.role)}
					<div
						class="prose-block"
						class:is-note={decl.role === 'Note'}
						data-lean-start-line={decl.span.startLine}
						data-lean-end-line={decl.span.endLine}
					>
						{#if decl.role === 'Note'}
							<span class="note-label">Note.</span>
						{/if}
						{#if decl.statement && decl.statement.length > 0}
							<RichText parts={decl.statement} {resolveAtom} {theoremLevels} />
						{/if}
					</div>
				{:else if !isProofRole(decl.role)}
					<article
						class="decl-block textbook-box role-{decl.role.toLowerCase()}"
						data-lean-start-line={decl.span.startLine}
						data-lean-end-line={decl.span.endLine}
					>
						<header class="decl-header">
							<div class="decl-title">
								<span class="decl-role">{decl.role}</span>
								{#if decl.declName && !decl.declName.startsWith('_')}
									<code class="decl-name">{decl.declName}</code>
								{/if}
							</div>
							{#if decl.role === 'Concept'}
								<span class="verify-badge verify-concept">Distill concept</span>
							{:else if decl.role === 'Axiom'}
								<span class="verify-badge verify-axiom">Axiom</span>
							{/if}
						</header>

						{#if decl.statement && decl.statement.length > 0}
							<div class="decl-statement textbook-statement">
								<RichText parts={decl.statement} {resolveAtom} {theoremLevels} />
							</div>
						{/if}

						{#if decl.steps.length > 0}
							<ul class="decl-members">
								{#each decl.steps as member (member.id)}
									<li>
										<RichText parts={member.text} {resolveAtom} {theoremLevels} />
									</li>
								{/each}
							</ul>
						{/if}
					</article>
				{:else}
					{@const badge = verificationBadge(decl.verification)}
					{@const firstSpan = decl.steps[0]?.leanSpans[0] ?? null}
					{@const isActiveProof = activeProofDeclId === decl.id}
					<article
						class="decl-block"
						class:active-proof={editableEnglish && isActiveProof}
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
							<div class="decl-header-right">
								{#if editableEnglish && !isActiveProof}
									<button
										type="button"
										class="mini-btn"
										onclick={() => {
											pinnedDeclId = decl.id;
											onfocusDecl?.(decl);
										}}
									>
										Edit proof
									</button>
								{/if}
								<span class="verify-badge verify-{badge.kind}">{badge.label}</span>
							</div>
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
										{editableEnglish}
										ontoggleTree={toggleTree}
										ontoggleDetail={toggleDetail}
										{onhoverSpans}
										{onselectStep}
										{onhoverContext}
										{onleaveContext}
										{userEnglishMap}
										{userDetailsMap}
										{oneditStep}
										{onrewordStep}
										{ondeleteStep}
										{resolveAtom}
										{theoremLevels}
									/>
								{/each}
							</ol>
						{/if}

						{#if editableEnglish && isActiveProof && onsubmitEnglishStep}
							<div class="inline-leaf-author">
								<MathTextInput
									bind:value={
										() => inlineDraftByDecl.get(decl.id) ?? '',
										(v) => inlineDraftByDecl.set(decl.id, v)
									}
									disabled={typewriterBusy}
									placeholder="Write the next proof step in English…"
									ariaLabel={`Write next proof step for ${decl.declName}`}
									onsubmit={async (english) => {
										inlineDraftByDecl.set(decl.id, english);
										const ok = await onsubmitEnglishStep(decl, english);
										if (ok) inlineDraftByDecl.set(decl.id, '');
									}}
								/>
							</div>
						{/if}
						{#if editableEnglish && lastEnglishResult?.needsPermission && (permissionDeclId ? permissionDeclId === decl.id : isActiveProof)}
							<div class="permission-bar" role="status">
								<p class="permission-msg">
									{lastEnglishResult.permissionPrompt ??
										'Distill needs your permission before modifying Lean.'}
								</p>
								<div class="permission-actions">
									{#each lastEnglishResult.intent.candidates as cand (cand.id)}
										<button
											type="button"
											class="perm-btn"
											disabled={typewriterBusy}
											onclick={() => {
												if (cand.id === 'allow-hole' && onallowHole) {
													onallowHole(decl, lastEnglishResult.intent.surface);
												} else {
													onselectCandidate?.(decl, lastEnglishResult.intent.surface, cand.id);
												}
												inlineDraftByDecl.set(decl.id, '');
											}}
										>
											{cand.label}
										</button>
									{/each}
									{#if lastEnglishResult.intent.candidates.length === 0 && oninsertGap}
										<button
											type="button"
											class="perm-btn"
											disabled={typewriterBusy}
											onclick={() => {
												oninsertGap(decl);
												inlineDraftByDecl.set(decl.id, '');
											}}
										>
											Add proof hole (sorry)
										</button>
									{/if}
									<button
										type="button"
										class="perm-dismiss"
										onclick={() => ondismissPermission?.()}
									>
										Dismiss
									</button>
								</div>
							</div>
						{/if}
					</article>
				{/if}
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

	.mini-btn.accent {
		border-color: var(--color-brand);
		background: var(--color-brand-soft);
		color: var(--color-brand);
		font-weight: var(--weight-bold);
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

	/* Textbook narrative passages & notes */
	.prose-block {
		margin: 0 0 var(--space-3);
		line-height: 1.6;
		color: var(--color-text);
		font-size: var(--text-sm);
	}

	.prose-block.is-note {
		padding: var(--space-2) var(--space-3);
		border-left: 2px solid var(--color-border);
		color: var(--color-text-muted);
		font-size: 0.85rem;
		background: var(--color-surface-sunken);
		border-radius: 0 calc(var(--radius) - 2px) calc(var(--radius) - 2px) 0;
	}

	.note-label {
		font-style: italic;
		font-weight: var(--weight-bold);
		margin-right: 4px;
	}

	.decl-block {
		margin-bottom: var(--space-4);
	}

	.decl-block.textbook-box {
		padding: var(--space-2) var(--space-3);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
		background: var(--color-surface);
	}

	.decl-block.role-concept {
		border-left: 3px solid var(--color-brand);
		background: color-mix(in srgb, var(--color-brand-soft) 35%, var(--color-surface));
	}

	.decl-block.role-definition,
	.decl-block.role-structure,
	.decl-block.role-inductive,
	.decl-block.role-notation {
		border-left: 3px solid var(--color-border);
	}

	.decl-block.active-proof {
		padding: var(--space-2);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
	}

	.decl-header {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-1) var(--space-2);
		margin-bottom: var(--space-2);
	}

	.decl-header-right {
		display: flex;
		align-items: center;
		gap: var(--space-1);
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
		white-space: nowrap;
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

	.verify-unverified,
	.verify-axiom {
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
	}

	.verify-concept {
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}

	.decl-statement {
		margin-bottom: var(--space-2);
		padding: var(--space-2) var(--space-3);
		border-left: 3px solid var(--color-brand);
		background: var(--color-surface-sunken);
		border-radius: 0 calc(var(--radius) - 2px) calc(var(--radius) - 2px) 0;
	}

	.decl-statement.textbook-statement {
		border-left: none;
		background: transparent;
		padding: 0;
		margin-bottom: var(--space-1);
	}

	.decl-members {
		margin: var(--space-1) 0 0;
		padding-left: 1.25rem;
		font-size: var(--text-sm);
		color: var(--color-text);
	}

	.decl-members li {
		margin-bottom: 3px;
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

	.inline-leaf-author {
		margin-top: 4px;
		padding: 2px 6px 2px 26px;
	}

	.permission-bar {
		margin: 6px 6px 2px 26px;
		padding: 8px 10px;
		border-radius: var(--radius-sm);
		border: 1px solid var(--color-border);
		background: var(--color-surface-sunken);
		display: flex;
		flex-direction: column;
		gap: 6px;
		font-size: 0.84rem;
	}

	.permission-msg {
		margin: 0;
		color: var(--color-text);
	}

	.permission-actions {
		display: flex;
		flex-wrap: wrap;
		gap: 6px;
	}

	.perm-btn {
		padding: 3px 9px;
		font-size: 0.8rem;
		border: 1px solid var(--color-accent);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-accent);
		cursor: pointer;
	}

	.perm-btn:hover {
		background: color-mix(in srgb, var(--color-accent) 10%, var(--color-surface));
	}

	.perm-dismiss {
		padding: 3px 8px;
		font-size: 0.78rem;
		border: 1px solid transparent;
		background: transparent;
		color: var(--color-text-muted);
		cursor: pointer;
	}
</style>
