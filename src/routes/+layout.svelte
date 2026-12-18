<script lang="ts">
	import type { Snippet } from 'svelte';
	import { ClerkProvider } from 'svelte-clerk';
	import '@fontsource/jersey-10';
	import '@fontsource-variable/space-grotesk';
	import '@fontsource-variable/source-serif-4';
	import '$lib/styles/global.css';
	import SiteNav from '$lib/components/SiteNav.svelte';
	import { clerkAppearance } from '$lib/styles/clerk';

	let { children, data }: { children: Snippet; data?: { skipClerk?: boolean } } = $props();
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
