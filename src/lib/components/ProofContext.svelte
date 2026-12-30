<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import { isNotShown, neededFacts } from '$lib/editor/notShown';
	import type {
		AtomInfo,
		AtomKind,
		EnglishContextItem,
		GoalAtResult,
		GoalContext,
		HypContext
	} from '$lib/lean/client';
	import type { LevelLink } from '$lib/navigation/links';

	let {
		goalAt = null,
		loading = false,
		status = '',
		langMode = 'both',
		notShown = new Set(),
		heading = 'Proof context',
		headingId,
		resolveAtom,
		theoremLevels
	}: {
		goalAt?: GoalAtResult | null;
		loading?: boolean;
		status?: string;
		langMode?: 'both' | 'english' | 'lean';
		/** The names of facts that a step only claims. */
		notShown?: Set<string>;
		heading?: string;
		headingId?: string;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, LevelLink>;
	} = $props();

	let phase = $state<'after' | 'before'>('after');
	let syncedLeanNames = $state<string[]>([]);

	const hasBefore = $derived((goalAt?.goalsBefore.length ?? 0) > 0);
	const hasAfter = $derived((goalAt?.goalsAfter.length ?? 0) > 0);

	const activeGoals = $derived.by((): GoalContext[] => {
		if (!goalAt || !goalAt.found) return [];
		if (phase === 'before') {
			return goalAt.goalsBefore.length > 0 ? goalAt.goalsBefore : goalAt.goalsAfter;
		}
		return goalAt.goalsAfter;
	});

	function hasSorryText(s?: string | null): boolean {
		if (!s) return false;
		return /\bsorryAx\b/.test(s) || /\bsorry\b/.test(s);
	}

	function sanitizeParts(
		parts: import('$lib/lean/client').TextPart[]
	): import('$lib/lean/client').TextPart[] {
		return parts.map((p) => {
			if (p.kind === 'math' && hasSorryText(p.text)) {
				return { kind: 'text', text: '⋯' };
			}
			if (p.kind === 'text' && /\bsorryAx\b/.test(p.text)) {
				return { kind: 'text', text: p.text.replace(/\bsorryAx\b[^.,;)]*/g, '⋯') };
			}
			if (p.kind === 'atom') {
				return { ...p, children: sanitizeParts(p.children) };
			}
			return p;
		});
	}

	function cleanHypotheses(goal: GoalContext): HypContext[] {
		return goal.hypotheses.filter((h) => !hasSorryText(h.leanType) && !hasSorryText(h.value));
	}

	function getEnglishItems(goal: GoalContext): EnglishContextItem[] {
		const raw: EnglishContextItem[] =
			goal.englishItems && goal.englishItems.length > 0
				? goal.englishItems
				: cleanHypotheses(goal)
						.filter((h) => h.english.length > 0)
						.map((h, i) => ({
							id: `fallback-${i}-${h.name}`,
							text: h.english,
							isProp: h.isProp,
							leanNames: [h.name]
						}));
		const items = langMode === 'english' ? neededFacts(raw, notShown) : raw;
		return items.map((item) => ({ ...item, text: sanitizeParts(item.text) }));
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
</script>

<div class="proof-context">
	<div class="context-bar">
		<div class="bar-left">
			{#if heading}
				<h2 id={headingId} class="panel-heading">{heading}</h2>
			{/if}
			{#if goalAt?.found}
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
					<button type="button" class:active={phase === 'after'} onclick={() => (phase = 'after')}>
						After
					</button>
				</div>
			</div>
		{/if}
	</div>

	<div class="context-body">
		{#if !goalAt || !goalAt.found}
			<p class="empty">
				Place the cursor inside a proof or select an English step to inspect the proof context.
			</p>
		{:else if activeGoals.length === 0}
			<div class="accomplished" role="status">
				<span aria-hidden="true">✓</span> Goals accomplished
			</div>
		{:else}
			<div class="goals-list" class:single-goal={activeGoals.length === 1}>
				{#each activeGoals as goal, index (index)}
					{@const englishItems = getEnglishItems(goal)}
					{@const hasContext = goal.hypotheses.length > 0 || englishItems.length > 0}
					<article class="goal-card">
						{#if activeGoals.length > 1 || goal.tag}
							<header class="goal-header">
								<span class="goal-index">
									Goal {index + 1}{activeGoals.length > 1 ? ` of ${activeGoals.length}` : ''}
								</span>
								{#if goal.tag}
									<code class="case-tag">case {goal.tag}</code>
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
												{#each cleanHypotheses(goal) as hyp, i (`lean-${i}-${hyp.name}`)}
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
															<RichText
																parts={item.text}
																{resolveAtom}
																{theoremLevels}
															/>{#if isNotShown(item, notShown)}<span class="not-shown"
																	>&nbsp;(not shown yet)</span
																>{/if}
														</span>
													</li>
												{/each}
											</ul>
										</div>
									</div>
								{:else if langMode === 'lean'}
									<ul class="hyp-list">
										{#each cleanHypotheses(goal) as hyp, i (`lean-only-${i}-${hyp.name}`)}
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
													<RichText
														parts={item.text}
														{resolveAtom}
														{theoremLevels}
													/>{#if isNotShown(item, notShown)}<span class="not-shown"
															>&nbsp;(not shown yet)</span
														>{/if}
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
										<code class="lean-target"
											>⊢ {goal.targetLean.replace(/\bsorryAx\b[^\s)]*/g, 'sorry')}</code
										>
									</div>
									<div class="dual-col">
										{#if goal.targetEnglish.length > 0}
											<div class="english-target">
												<RichText
													parts={sanitizeParts(goal.targetEnglish)}
													{resolveAtom}
													{theoremLevels}
												/>
											</div>
										{/if}
									</div>
								</div>
							{:else if langMode === 'lean'}
								<code class="lean-target"
									>⊢ {goal.targetLean.replace(/\bsorryAx\b[^\s)]*/g, 'sorry')}</code
								>
							{:else if goal.targetEnglish.length > 0}
								<div class="english-target">
									<RichText
										parts={sanitizeParts(goal.targetEnglish)}
										{resolveAtom}
										{theoremLevels}
									/>
								</div>
							{/if}
						</div>
					</article>
				{/each}
			</div>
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

	.pos-pill {
		font-size: var(--text-xs);
		color: var(--color-text-muted);
		font-variant-numeric: tabular-nums;
	}

	.not-shown {
		color: var(--color-text-muted);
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
		display: flex;
		flex-direction: column;
		overflow: hidden;
		padding: var(--space-3);
	}

	.empty {
		margin: var(--space-1) 0;
		color: var(--color-text-subtle);
		font-size: var(--text-sm);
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

	.goals-list {
		flex: 1 1 auto;
		min-height: 0;
		display: flex;
		flex-direction: column;
		gap: var(--space-3);
		overflow-y: auto;
	}

	.goal-card {
		flex: 0 0 auto;
		display: flex;
		flex-direction: column;
		gap: var(--space-2);
		padding: var(--space-3);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
		background: var(--color-surface-sunken);
	}

	.goals-list.single-goal .goal-card {
		flex: 1 1 auto;
		min-height: 0;
		overflow: hidden;
	}

	.goal-header {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-3);
		padding-bottom: var(--space-1);
		border-bottom: 1px solid var(--color-border-subtle);
	}

	.goal-index {
		font-size: 0.72rem;
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		letter-spacing: 0.04em;
		color: var(--color-text-muted);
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

	.ctx-section:not(.target-section) {
		flex: 1 1 auto;
		min-height: 0;
		overflow-y: auto;
		padding-right: 4px;
	}

	.target-section {
		flex: none;
		background: var(--color-surface);
		padding: var(--space-2) var(--space-3);
		margin: 0 calc(-1 * var(--space-3)) calc(-1 * var(--space-3));
		border-top: 1px solid var(--color-border-subtle);
		border-bottom-left-radius: var(--radius);
		border-bottom-right-radius: var(--radius);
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
