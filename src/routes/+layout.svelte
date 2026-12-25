<script lang="ts">
	import type { Snippet } from 'svelte';
	import { ClerkProvider } from 'svelte-clerk';
	import '$lib/styles';
	import SiteNav from '$lib/components/SiteNav.svelte';
	import { clerkAppearance } from '$lib/styles/clerk';
	import { setPlatform } from '$lib/platform/platform';
	import { web } from '$lib/platform/web';

	let { children, data }: { children: Snippet; data?: { skipClerk?: boolean } } = $props();
	setPlatform(web);
</script>

{#if data?.skipClerk}
	<div class="e2e-app">
		{@render children()}
	</div>
{:else}
	<!-- signing out from the account menu returns to the signed-out home page -->
	<ClerkProvider appearance={clerkAppearance} afterSignOutUrl="/">
		<div class="app">
			<SiteNav />
			<div class="page">
				{@render children()}
			</div>
		</div>
	</ClerkProvider>
{/if}

<style>
	.app {
		display: grid;
		grid-template-rows: auto minmax(0, 1fr);
		min-height: 100dvh;
	}

	.e2e-app {
		min-height: 100dvh;
		padding-top: var(--space-3);
	}
</style>
