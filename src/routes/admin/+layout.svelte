<script lang="ts">
	import { resolve } from '$app/paths';
	import { page } from '$app/state';
	import type { LayoutProps } from './$types';

	let { children }: LayoutProps = $props();
	const links = [
		{ label: 'Dashboard', route: '/admin' },
		{ label: 'Levels', route: '/admin/levels' },
		{ label: 'New level', route: '/admin/levels/new' }
	] as const;
</script>

<nav class="admin-nav" aria-label="Administrator">
	{#each links as link (link.route)}
		<a href={resolve(link.route)} aria-current={page.route.id === link.route ? 'page' : undefined}>
			{link.label}
		</a>
	{/each}
</nav>

{@render children()}

<style>
	.admin-nav {
		display: flex;
		flex-wrap: wrap;
		gap: var(--space-2);
		max-width: var(--page-width);
		margin-inline: auto;
		padding: var(--space-4) var(--page-gutter) 0;
	}

	a {
		padding: var(--space-2) var(--space-3);
		border-radius: var(--radius-sm);
		font-weight: var(--weight-medium);
		text-decoration: none;
	}

	a:hover {
		background: var(--color-surface-sunken);
	}

	a[aria-current='page'] {
		background: var(--color-highlight);
		color: var(--color-on-highlight);
		font-weight: var(--weight-bold);
	}
</style>
