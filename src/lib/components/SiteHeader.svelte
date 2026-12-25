<script lang="ts">
	import type { Snippet } from 'svelte';
	import logo from '$lib/assets/distill-logo.png';

	// the bar with the logo at the top of every page. what is in it depends on the site or app
	let {
		home,
		children,
		end
	}: {
		/** where the logo leads, if there is another page to go to */
		home?: string;
		/** the links next to the logo */
		children?: Snippet;
		/** the controls on the right */
		end: Snippet;
	} = $props();
</script>

{#snippet brand()}
	<img src={logo} alt="Distill" width="92" height="32" />
{/snippet}

<header class="site-header">
	<nav class="site-nav" aria-label="Primary">
		{#if home}
			<!-- eslint-disable-next-line svelte/no-navigation-without-resolve -- resolved by the caller -->
			<a class="brand" href={home}>{@render brand()}</a>
		{:else}
			<span class="brand">{@render brand()}</span>
		{/if}
		{@render children?.()}
		<div class="end">{@render end()}</div>
	</nav>
</header>

<style>
	.site-header {
		border-bottom: var(--border-width) solid var(--color-border);
		background: var(--color-surface);
	}

	.site-nav {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2) var(--space-6);
		max-width: var(--page-width);
		margin: 0 auto;
		padding: var(--space-3) var(--page-gutter);
	}

	.brand {
		display: inline-flex;
		align-items: center;
	}

	.brand img {
		display: block;
		width: auto;
		height: 2rem;
		/* the logo is pixel art, so keep its edges sharp when scaled */
		image-rendering: pixelated;
	}

	/* the logo blue is dark on dark backgrounds, so lift it a little */
	:global(:root[data-theme='dark']) .brand img {
		filter: brightness(1.45);
	}

	@media (prefers-color-scheme: dark) {
		:global(:root:not([data-theme='light'])) .brand img {
			filter: brightness(1.45);
		}
	}

	.end {
		display: flex;
		align-items: center;
		gap: var(--space-2);
		margin-left: auto;
	}
</style>
