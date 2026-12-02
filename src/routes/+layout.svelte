<script lang="ts">
	import { onMount, type Snippet } from 'svelte';
	import { initializeMotion } from '$lib/motion';
	import { ClerkProvider } from 'svelte-clerk';
	import '@fontsource/jersey-10';
	import '@fontsource-variable/space-grotesk';
	import '@fontsource-variable/source-serif-4';
	import '$lib/styles/global.css';
	import SiteNav from '$lib/components/SiteNav.svelte';
	import { clerkAppearance } from '$lib/styles/clerk';

	let { children }: { children: Snippet } = $props();
	onMount(initializeMotion);
</script>

<!-- signing out from the account menu returns to the signed-out home page -->
<ClerkProvider appearance={clerkAppearance} afterSignOutUrl="/">
	<div class="app">
		<SiteNav />
		<div class="page">
			{@render children()}
		</div>
	</div>
</ClerkProvider>

<style>
	.app {
		display: grid;
		grid-template-rows: auto minmax(0, 1fr);
		min-height: 100dvh;
	}
</style>
