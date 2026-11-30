<script lang="ts">
	import { resolve } from '$app/paths';
	import type { PageProps } from './$types';

	let { data }: PageProps = $props();
</script>

<svelte:head><title>Administrator dashboard · Distill</title></svelte:head>

<main class="dashboard">
	<header>
		<h1 class="display">Administrator dashboard</h1>
		<p class="muted">Create levels and manage what learners can play.</p>
	</header>

	<section aria-labelledby="overview-heading">
		<h2 id="overview-heading" class="display">Level overview</h2>
		<dl class="stats">
			<div class="card">
				<dt>Total levels</dt>
				<dd>{data.counts.total}</dd>
			</div>
			<div class="card">
				<dt>Enabled</dt>
				<dd>{data.counts.enabled}</dd>
			</div>
			<div class="card">
				<dt>Disabled</dt>
				<dd>{data.counts.disabled}</dd>
			</div>
		</dl>
		{#if data.counts.total === 0}
			<p class="muted">No levels yet. Create your first level to get started.</p>
		{/if}
	</section>

	<section class="tools" aria-label="Administrator tools">
		<article class="card tool">
			<h2 class="display">Manage levels</h2>
			<p>
				Browse all levels, including drafts. Enable a level to make it available to learners, or
				disable it without deleting it.
			</p>
			<a class="button" href={resolve('/admin/levels')}>View levels</a>
		</article>
		<article class="card tool">
			<h2 class="display">Create a level</h2>
			<p>
				Set up the goal, starter code, and proof verification. Save a draft or publish it for
				learners.
			</p>
			<a class="button primary" href={resolve('/admin/levels/new')}>New level</a>
		</article>
	</section>
</main>

<style>
	.dashboard {
		max-width: var(--page-width);
		margin-inline: auto;
		padding: var(--space-6) var(--page-gutter) var(--space-8);
		display: grid;
		gap: var(--space-6);
	}

	h1 {
		margin: 0;
		font-size: var(--text-3xl);
	}

	h2 {
		margin: 0 0 var(--space-3);
		font-size: var(--text-2xl);
	}

	header p {
		margin: var(--space-2) 0 0;
	}

	.stats,
	.tools {
		display: grid;
		grid-template-columns: repeat(auto-fit, minmax(min(100%, 15rem), 1fr));
		gap: var(--space-4);
		margin: 0;
	}

	.card {
		padding: var(--space-5);
	}

	dt {
		color: var(--color-text-muted);
		font-weight: var(--weight-medium);
	}

	dd {
		margin: var(--space-2) 0 0;
		font-family: var(--font-display);
		font-size: var(--text-3xl);
		line-height: var(--leading-tight);
	}

	.tool {
		display: flex;
		flex-direction: column;
		align-items: flex-start;
	}

	.tool p {
		margin: 0 0 var(--space-5);
		color: var(--color-text-muted);
	}

	.tool a {
		margin-top: auto;
	}
</style>
