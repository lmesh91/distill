<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import { sanitizeEnglishOnlyParts } from '$lib/richText/parse';
	import type {
		AtomInfo,
		AtomKind,
		EnglishContextItem,
		GoalAtResult,
		GoalContext,
		HypContext
	} from '$lib/lean/client';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		goalAt = null,
		loading = false,
		status = '',
		langMode = 'both',
		initialPhase = 'after',
		compact = false,
		showHeader = true,
		heading = 'Proof context',
		headingId,
		resolveAtom,
		theoremLevels
	}: {
		goalAt?: GoalAtResult | null;
		loading?: boolean;
		status?: string;
		langMode?: 'both' | 'english' | 'lean';
		initialPhase?: 'after' | 'before';
		compact?: boolean;
		showHeader?: boolean;
		heading?: string;
		headingId?: string;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let phase = $state<'after' | 'before'>('after');
	let selectedGoalIndex = $state(0);
	let syncedLeanNames = $state<string[]>([]);

	$effect(() => {
		phase = initialPhase;
	});

	$effect(() => {
		void goalAt;
		void phase;
		selectedGoalIndex = 0;
	});

	const hasBefore = $derived((goalAt?.goalsBefore.length ?? 0) > 0);
	const hasAfter = $derived((goalAt?.goalsAfter.length ?? 0) > 0);

	const activeGoals = $derived.by((): GoalContext[] => {
		if (!goalAt || !goalAt.found) return [];
		if (phase === 'before') {
			return goalAt.goalsBefore.length > 0 ? goalAt.goalsBefore : goalAt.goalsAfter;
		}
		return goalAt.goalsAfter;
	});

	const safeGoalIndex = $derived(
		activeGoals.length > 0 ? Math.min(selectedGoalIndex, activeGoals.length - 1) : 0
	);
	const currentGoal = $derived(activeGoals[safeGoalIndex] ?? null);

	function getEnglishItems(goal: GoalContext): EnglishContextItem[] {
		if (goal.englishItems && goal.englishItems.length > 0) return goal.englishItems;
		return goal.hypotheses
			.filter((h) => h.english.length > 0)
			.map((h, i) => ({
				id: `fallback-${i}-${h.name}`,
				text: h.english,
				isProp: h.isProp,
				leanNames: [h.name]
			}));
	}

	function isLeanSynced(hyp: HypContext): boolean {
		return syncedLeanNames.includes(hyp.name);
	}

	function isEnglishSynced(item: EnglishContextItem): boolean {
		if (syncedLeanNames.length === 0) return false;
		return item.leanNames.some((n) => syncedLeanNames.includes(n));
	}

	function highlightLean(name: string) {
		syncedLeanNames = [name];
	}

	function highlightEnglish(names: string[]) {
		syncedLeanNames = names;
	}

	function clearHighlight() {
		syncedLeanNames = [];
	}

	function friendlyCaseTag(tag: string): string {
		if (langMode !== 'english') return tag;
		const low = tag.trim().toLowerCase();
		if (low === 'inl') return 'First case';
		if (low === 'inr') return 'Second case';
		if (low === 'mp') return 'Forward direction';
		if (low === 'mpr') return 'Reverse direction';
		if (low === 'left') return 'Left part';
		if (low === 'right') return 'Right part';
		return tag.replace(/_/g, ' ');
	}
</script>

<div class="proof-context" class:compact class:no-header={!showHeader}>
	{#if showHeader}
		<div class="context-bar">
			<div class="bar-left">
				{#if heading}
					<h2 id={headingId} class="panel-heading">{heading}</h2>
				{/if}
				{#if goalAt?.found && langMode !== 'english'}
					<span class="pos-pill">L{goalAt.line + 1}:{goalAt.character + 1}</span>
					{#if goalAt.tactic}
						<code class="tactic-pill">{goalAt.tactic}</code>
					{/if}
				{:else if status && status !== 'Done'}
					<span class="status-text">{status}</span>
				{/if}
				{#if loading}
					<span class="loading-dot" aria-live="polite">Updating…</span>
				{/if}
			</div>

			{#if goalAt?.found && (hasBefore || hasAfter)}
				<div class="context-controls">
					<div class="segmented" role="group" aria-label="Step state">
						<button
							type="button"
							class:active={phase === 'before'}
							onclick={() => (phase = 'before')}
						>
							Before
						</button>
						<button
							type="button"
							class:active={phase === 'after'}
							onclick={() => (phase = 'after')}
						>
							After
						</button>
					</div>
				</div>
			{/if}
		</div>
	{/if}

	<div class="context-body">
		{#if !goalAt || !goalAt.found}
			<p class="empty">
				{#if loading}
					Loading proof context…
				{:else if !showHeader}
					No proof state at this position.
				{:else}
					Place the cursor inside a proof or select an English step to inspect the proof context.
				{/if}
			</p>
		{:else if !currentGoal}
			<div class="accomplished" role="status">
				<span aria-hidden="true">✓</span> Goals accomplished
			</div>
		{:else}
			{@const englishItems = getEnglishItems(currentGoal)}
			{@const hasContext = currentGoal.hypotheses.length > 0 || englishItems.length > 0}
			<article class="goal-card">
				{#if activeGoals.length > 1 || currentGoal.tag}
					<header class="goal-header">
						{#if activeGoals.length > 1}
							<div class="goal-tabs" role="tablist" aria-label="Active goals">
								{#each activeGoals as g, i (i)}
									<button
										type="button"
										role="tab"
										class="goal-tab"
										class:active={i === safeGoalIndex}
										aria-selected={i === safeGoalIndex}
										onclick={() => (selectedGoalIndex = i)}
									>
										Goal {i + 1}{#if g.tag}&nbsp;{#if langMode === 'english'}<span class="tab-tag">({friendlyCaseTag(g.tag)})</span>{:else}<code class="tab-tag">{g.tag}</code>{/if}{/if}
									</button>
								{/each}
							</div>
						{:else if currentGoal.tag}
							{#if langMode === 'english'}<span class="case-tag">{friendlyCaseTag(currentGoal.tag)}</span>{:else}<code class="case-tag">case {currentGoal.tag}</code>{/if}
						{/if}
					</header>
				{/if}

				{#if hasContext}
					<div class="ctx-section">
						<div class="ctx-label">Context</div>
						{#if langMode === 'both'}
							<div class="dual-columns">
								<div class="dual-col">
									<div class="col-subhead">Lean</div>
									<ul class="hyp-list">
										{#each currentGoal.hypotheses as hyp, i (`lean-${i}-${hyp.name}`)}
											<li
												class="sync-row"
												class:synced={isLeanSynced(hyp)}
												onmouseenter={() => highlightLean(hyp.name)}
												onmouseleave={clearHighlight}
											>
												<code class="lean-line">
													<span class="hyp-name">{hyp.name}</span> : {hyp.leanType}{#if hyp.value}
														:= {hyp.value}{/if}
												</code>
											</li>
										{/each}
									</ul>
								</div>
								<div class="dual-col">
									<div class="col-subhead">English</div>
									<ul class="hyp-list">
										{#each englishItems as item (item.id)}
											<li
												class="sync-row"
												class:synced={isEnglishSynced(item)}
												onmouseenter={() => highlightEnglish(item.leanNames)}
												onmouseleave={clearHighlight}
											>
												<span class="english-line">
													<RichText parts={item.text} {resolveAtom} {theoremLevels} />
												</span>
											</li>
										{/each}
									</ul>
								</div>
							</div>
						{:else if langMode === 'lean'}
							<ul class="hyp-list">
								{#each currentGoal.hypotheses as hyp, i (`lean-only-${i}-${hyp.name}`)}
									<li>
										<code class="lean-line">
											<span class="hyp-name">{hyp.name}</span> : {hyp.leanType}{#if hyp.value}
												:= {hyp.value}{/if}
										</code>
									</li>
								{/each}
							</ul>
						{:else}
							<ul class="hyp-list">
								{#each englishItems as item (item.id)}
									<li>
										<span class="english-line">
											<RichText parts={item.text} {resolveAtom} {theoremLevels} />
										</span>
									</li>
								{/each}
							</ul>
						{/if}
					</div>
				{/if}

				<div class="ctx-section target-section">
					<div class="ctx-label">Goal</div>
					{#if langMode === 'both'}
						<div class="dual-columns">
							<div class="dual-col">
								<code class="lean-target">⊢ {currentGoal.targetLean}</code>
							</div>
							<div class="dual-col">
								{#if currentGoal.targetEnglish.length > 0}
									<div class="english-target">
										<RichText parts={currentGoal.targetEnglish} {resolveAtom} {theoremLevels} />
									</div>
								{/if}
							</div>
						</div>
					{:else if langMode === 'lean'}
						<code class="lean-target">⊢ {currentGoal.targetLean}</code>
					{:else if currentGoal.targetEnglish.length > 0}
						<div class="english-target">
							<RichText parts={currentGoal.targetEnglish} {resolveAtom} {theoremLevels} />
						</div>
					{/if}
				</div>
			</article>
		{/if}
	</div>
</div>

<style>
	.proof-context {
		display: flex;
		flex-direction: column;
		height: 100%;
		min-height: 0;
		font-family: var(--font-body);
		font-size: var(--text-sm);
	}

	.proof-context.compact {
		height: auto;
	}

	.context-bar {
		flex: none;
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		padding: var(--space-2) var(--space-3);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
	}

	.compact .context-bar {
		padding: 6px 10px;
	}

	.bar-left {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2);
		min-width: 0;
	}

	.panel-heading {
		margin: 0;
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
		line-height: 1.4;
		white-space: nowrap;
	}

	.compact .panel-heading {
		font-size: var(--text-xs);
	}

	.pos-pill {
		font-size: var(--text-xs);
		color: var(--color-text-muted);
		font-variant-numeric: tabular-nums;
	}

	.status-text {
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}

	.tactic-pill {
		padding: 1px 6px;
		border-radius: 4px;
		background: var(--color-surface);
		border: 1px solid var(--color-border-subtle);
		font-family: var(--font-mono);
		font-size: 0.72rem;
		color: var(--color-text);
		max-width: 14rem;
		overflow: hidden;
		text-overflow: ellipsis;
		white-space: nowrap;
	}

	.loading-dot {
		font-size: var(--text-xs);
		font-style: italic;
		color: var(--color-text-subtle);
	}

	.context-controls {
		display: flex;
		align-items: center;
		gap: var(--space-2);
	}

	.segmented {
		display: inline-flex;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		overflow: hidden;
		background: var(--color-surface);
	}

	.segmented button {
		padding: 2px 8px;
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.72rem;
		font-weight: var(--weight-medium, 500);
		cursor: pointer;
	}

	.segmented button + button {
		border-left: 1px solid var(--color-border-subtle);
	}

	.segmented button.active {
		background: var(--color-brand-soft);
		color: var(--color-brand);
		font-weight: var(--weight-bold);
	}

	.context-body {
		flex: 1 1 auto;
		min-height: 0;
		overflow-y: auto;
		padding: var(--space-3);
	}

	.compact .context-body {
		padding: 8px 10px;
	}

	.compact.no-header .context-body {
		padding: 0;
	}

	.empty {
		margin: var(--space-1) 0;
		color: var(--color-text-subtle);
		font-size: var(--text-sm);
	}

	.compact.no-header .empty {
		margin: 0;
		padding: 10px 12px;
		font-size: var(--text-xs);
	}

	.accomplished {
		display: inline-flex;
		align-items: center;
		gap: var(--space-2);
		padding: var(--space-2) var(--space-3);
		border-radius: var(--radius);
		background: var(--color-success-soft);
		color: var(--color-success);
		font-weight: var(--weight-bold);
		font-size: var(--text-sm);
	}

	.compact.no-header .accomplished {
		display: flex;
		border-radius: 0;
		padding: 10px 12px;
		font-size: var(--text-xs);
	}

	.goal-card {
		display: flex;
		flex-direction: column;
		gap: var(--space-2);
		padding: var(--space-3);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
		background: var(--color-surface-sunken);
	}

	.compact .goal-card {
		padding: 8px 10px;
	}

	.compact.no-header .goal-card {
		border: none;
		border-radius: 0;
		background: var(--color-surface);
		padding: 10px 12px;
	}

	.goal-header {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		padding-bottom: var(--space-2);
		border-bottom: 1px solid var(--color-border-subtle);
	}

	.goal-tabs {
		display: flex;
		flex-wrap: wrap;
		gap: 4px;
	}

	.goal-tab {
		display: inline-flex;
		align-items: baseline;
		gap: 4px;
		padding: 2px 8px;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface);
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.72rem;
		font-weight: var(--weight-medium, 500);
		cursor: pointer;
	}

	.goal-tab:hover {
		color: var(--color-text);
		border-color: var(--color-border);
	}

	.goal-tab.active {
		background: var(--color-brand-soft);
		border-color: var(--color-brand);
		color: var(--color-brand);
		font-weight: var(--weight-bold);
	}

	.tab-tag {
		font-family: var(--font-mono);
		font-size: 0.68rem;
		opacity: 0.85;
	}

	.case-tag {
		font-family: var(--font-mono);
		font-size: 0.72rem;
		color: var(--color-brand);
	}

	.ctx-section {
		display: flex;
		flex-direction: column;
		gap: 6px;
	}

	.ctx-label {
		font-size: 0.68rem;
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		letter-spacing: 0.05em;
		color: var(--color-text-subtle);
	}

	.dual-columns {
		display: grid;
		grid-template-columns: minmax(0, 1fr) minmax(0, 1fr);
		gap: var(--space-3);
		align-items: start;
	}

	.dual-col {
		min-width: 0;
	}

	.dual-col + .dual-col {
		padding-left: var(--space-3);
		border-left: 1px solid var(--color-border-subtle);
	}

	.col-subhead {
		margin-bottom: 4px;
		font-size: 0.66rem;
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		letter-spacing: 0.04em;
		color: var(--color-text-subtle);
	}

	.hyp-list {
		margin: 0;
		padding: 0;
		list-style: none;
		display: flex;
		flex-direction: column;
		gap: 4px;
	}

	.sync-row {
		padding: 2px 5px;
		margin: 0 -5px;
		border-radius: 4px;
		transition: background-color 120ms ease;
	}

	.sync-row:hover,
	.sync-row.synced {
		background: var(--color-brand-soft);
	}

	.lean-line,
	.lean-target {
		display: block;
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		line-height: 1.45;
		color: var(--color-text);
		overflow-wrap: anywhere;
	}

	.hyp-name {
		color: var(--color-code-type, var(--color-brand));
		font-weight: var(--weight-bold);
	}

	.english-line,
	.english-target {
		display: block;
		font-family: var(--font-reading);
		font-size: var(--text-sm);
		line-height: 1.45;
		color: var(--color-text);
		overflow-wrap: anywhere;
	}

	.target-section {
		padding-top: var(--space-2);
		border-top: 1px solid var(--color-border-subtle);
	}

	.lean-target {
		font-weight: var(--weight-bold);
	}

	@media (max-width: 640px) {
		.dual-columns {
			grid-template-columns: 1fr;
		}
		.dual-col + .dual-col {
			padding-left: 0;
			padding-top: var(--space-2);
			border-left: none;
			border-top: 1px solid var(--color-border-subtle);
		}
	}
</style>
