<script lang="ts">
	import { resolve } from '$app/paths';
	import AdminLevelsTable from '$lib/components/AdminLevelsTable.svelte';
	import type { PageProps } from './$types';

	let { data, form }: PageProps = $props();
</script>

<svelte:head>
	<title>Levels · Admin · Distill</title>
</svelte:head>

<main class="admin-levels">
	<header class="page-header">
		<div>
			<p class="eyebrow muted">Administrator dashboard</p>
			<h1 class="display">Levels</h1>
		</div>
		<a class="button primary" href={resolve('/admin/levels/new')}>New level</a>
	</header>

	<section class="summary" aria-label="Level counts">
		<dl class="stats">
			<div class="card stat">
				<dt>Total levels</dt>
				<dd>{data.counts.total}</dd>
			</div>
			<div class="card stat">
				<dt>Enabled</dt>
				<dd>{data.counts.enabled}</dd>
			</div>
			<div class="card stat">
				<dt>Disabled</dt>
				<dd>{data.counts.disabled}</dd>
			</div>
		</dl>
	</section>

	{#if form?.error}
		<p class="banner error" role="alert">{form.error}</p>
	{:else if form?.toggled}
		<p class="banner success" role="status">
			{form.toggled.title} is now {form.toggled.published ? 'enabled' : 'disabled'}.
		</p>
	{/if}

	<section aria-labelledby="levels-heading">
		<h2 id="levels-heading" class="section-heading">Existing levels</h2>
		<AdminLevelsTable
			levels={data.levels}
			labelledBy="levels-heading"
			toggleAction="?/togglePublished"
		/>
	</section>
</main>

<style>
	.admin-levels {
		max-inline-size: var(--page-width);
		margin-inline: auto;
		padding: var(--space-6) var(--page-gutter) var(--space-8);
		display: grid;
		gap: var(--space-6);
	}

	.page-header {
		display: flex;
		flex-wrap: wrap;
		align-items: flex-end;
		justify-content: space-between;
		gap: var(--space-4);
	}

	.eyebrow {
		margin: 0 0 var(--space-1);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		letter-spacing: 0.06em;
		text-transform: uppercase;
	}

	h1 {
		margin: 0;
		font-size: var(--text-3xl);
	}

	.stats {
		margin: 0;
		display: grid;
		grid-template-columns: repeat(auto-fit, minmax(11rem, 1fr));
		gap: var(--space-4);
	}

	.stat {
		padding: var(--space-4);
		display: grid;
		gap: var(--space-1);
	}

	.stat dt {
		color: var(--color-text-muted);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		letter-spacing: 0.06em;
		text-transform: uppercase;
	}

	.stat dd {
		margin: 0;
		font-family: var(--font-display);
		font-size: var(--text-2xl);
		line-height: 1;
	}

	.section-heading {
		margin: 0 0 var(--space-3);
		color: var(--color-text-muted);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		letter-spacing: 0.06em;
		text-transform: uppercase;
	}

	.banner {
		margin: 0;
		padding: var(--space-3) var(--space-4);
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		font-size: var(--text-sm);
		font-weight: var(--weight-medium);
	}

	.banner.success {
		background: var(--color-success-soft);
		color: var(--color-success);
	}

	.banner.error {
		background: var(--color-error-soft);
		color: var(--color-error);
	}
</style>
