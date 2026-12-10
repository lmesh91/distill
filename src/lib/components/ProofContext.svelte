<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import type { AtomInfo, AtomKind, GoalAtResult, GoalContext } from '$lib/lean/client';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		goalAt = null,
		loading = false,
		status = '',
		resolveAtom,
		theoremLevels
	}: {
		goalAt?: GoalAtResult | null;
		loading?: boolean;
		status?: string;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let langMode = $state<'both' | 'english' | 'lean'>('both');
	let phase = $state<'after' | 'before'>('after');

	const hasBefore = $derived((goalAt?.goalsBefore.length ?? 0) > 0);
	const hasAfter = $derived((goalAt?.goalsAfter.length ?? 0) > 0);

	const activeGoals = $derived.by((): GoalContext[] => {
		if (!goalAt || !goalAt.found) return [];
		if (phase === 'before') {
			return goalAt.goalsBefore.length > 0 ? goalAt.goalsBefore : goalAt.goalsAfter;
		}
		return goalAt.goalsAfter;
	});
</script>

<div class="proof-context">
	<div class="context-bar">
		<div class="context-meta">
			{#if goalAt?.found}
				<span class="pos-pill">Line {goalAt.line + 1}, col {goalAt.character + 1}</span>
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

		<div class="context-controls">
			{#if goalAt?.found && (hasBefore || hasAfter)}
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
			{/if}

			<div class="segmented" role="group" aria-label="Context language">
				<button
					type="button"
					class:active={langMode === 'both'}
					onclick={() => (langMode = 'both')}
				>
					Both
				</button>
				<button
					type="button"
					class:active={langMode === 'english'}
					onclick={() => (langMode = 'english')}
				>
					English
				</button>
				<button
					type="button"
					class:active={langMode === 'lean'}
					onclick={() => (langMode = 'lean')}
				>
					Lean
				</button>
			</div>
		</div>
	</div>

	{#if !goalAt || !goalAt.found}
		<p class="empty">
			Place the cursor inside a proof or select an English step to inspect the proof context.
		</p>
	{:else if activeGoals.length === 0}
		<div class="accomplished" role="status">
			<span aria-hidden="true">✓</span> Goals accomplished
		</div>
	{:else}
		<div class="goals-list">
			{#each activeGoals as goal, index (index)}
				{@const objects = goal.hypotheses.filter((h) => !h.isProp)}
				{@const assumptions = goal.hypotheses.filter((h) => h.isProp)}
				<article class="goal-card">
					{#if activeGoals.length > 1 || goal.tag}
						<header class="goal-header">
							<span class="goal-index">
								Goal {index + 1}{#if activeGoals.length > 1}
									of {activeGoals.length}{/if}
							</span>
							{#if goal.tag}
								<code class="case-tag">case {goal.tag}</code>
							{/if}
						</header>
					{/if}

					{#if objects.length > 0}
						<div class="ctx-section">
							<div class="ctx-label">Objects</div>
							<ul class="hyp-list">
								{#each objects as hyp, i (`obj-${i}-${hyp.name}`)}
									<li>
										{#if langMode !== 'english'}
											<code class="lean-line">
												<span class="hyp-name">{hyp.name}</span> : {hyp.leanType}{#if hyp.value}
													:= {hyp.value}{/if}
											</code>
										{/if}
										{#if langMode !== 'lean' && hyp.english.length > 0}
											<span class="english-line">
												<RichText parts={hyp.english} {resolveAtom} {theoremLevels} />
											</span>
										{/if}
									</li>
								{/each}
							</ul>
						</div>
					{/if}

					{#if assumptions.length > 0}
						<div class="ctx-section">
							<div class="ctx-label">Assumptions</div>
							<ul class="hyp-list">
								{#each assumptions as hyp, i (`hyp-${i}-${hyp.name}`)}
									<li>
										{#if langMode !== 'english'}
											<code class="lean-line">
												<span class="hyp-name">{hyp.name}</span> : {hyp.leanType}
											</code>
										{/if}
										{#if langMode !== 'lean' && hyp.english.length > 0}
											<span class="english-line">
												<RichText parts={hyp.english} {resolveAtom} {theoremLevels} />
											</span>
										{/if}
									</li>
								{/each}
							</ul>
						</div>
					{/if}

					<div class="ctx-section target-section">
						<div class="ctx-label">Goal</div>
						{#if langMode !== 'english'}
							<code class="lean-target">⊢ {goal.targetLean}</code>
						{/if}
						{#if langMode !== 'lean' && goal.targetEnglish.length > 0}
							<div class="english-target">
								<RichText parts={goal.targetEnglish} {resolveAtom} {theoremLevels} />
							</div>
						{/if}
					</div>
				</article>
			{/each}
		</div>
	{/if}
</div>

<style>
	.proof-context {
		display: flex;
		flex-direction: column;
		gap: var(--space-2);
		font-family: var(--font-body);
		font-size: var(--text-sm);
	}

	.context-bar {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		padding-bottom: var(--space-2);
		border-bottom: 1px solid var(--color-border-subtle);
	}

	.context-meta {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2);
		font-size: var(--text-xs);
		color: var(--color-text-muted);
	}

	.pos-pill {
		font-variant-numeric: tabular-nums;
	}

	.tactic-pill {
		padding: 1px 6px;
		border-radius: 4px;
		background: var(--color-surface-sunken);
		border: 1px solid var(--color-border-subtle);
		font-family: var(--font-mono);
		font-size: 0.72rem;
		color: var(--color-text);
	}

	.loading-dot {
		font-style: italic;
		color: var(--color-text-subtle);
	}

	.context-controls {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2);
	}

	.segmented {
		display: inline-flex;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		overflow: hidden;
		background: var(--color-surface-sunken);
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
		background: var(--color-surface);
		color: var(--color-text);
		font-weight: var(--weight-bold);
	}

	.empty {
		margin: var(--space-2) 0;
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
		display: flex;
		flex-direction: column;
		gap: var(--space-3);
	}

	.goal-card {
		display: flex;
		flex-direction: column;
		gap: var(--space-2);
		padding: var(--space-2) var(--space-3);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
		background: var(--color-surface-sunken);
	}

	.goal-header {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		padding-bottom: var(--space-1);
		border-bottom: 1px solid var(--color-border-subtle);
	}

	.goal-index {
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		letter-spacing: 0.05em;
		color: var(--color-text-muted);
	}

	.case-tag {
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		color: var(--color-brand);
	}

	.ctx-section {
		display: flex;
		flex-direction: column;
		gap: 4px;
	}

	.ctx-label {
		font-size: 0.68rem;
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		letter-spacing: 0.06em;
		color: var(--color-text-subtle);
	}

	.hyp-list {
		list-style: none;
		margin: 0;
		padding: 0;
		display: flex;
		flex-direction: column;
		gap: 4px;
	}

	.hyp-list li {
		display: flex;
		flex-direction: column;
		gap: 1px;
	}

	.lean-line,
	.lean-target {
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		white-space: pre-wrap;
		overflow-wrap: anywhere;
		color: var(--color-text);
	}

	.hyp-name {
		font-weight: var(--weight-bold);
		color: var(--color-brand);
	}

	.english-line,
	.english-target {
		font-family: var(--font-reading);
		font-size: var(--text-sm);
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
</style>
