<script lang="ts">
	import { onMount, type Snippet } from 'svelte';
	import '$lib/styles';
	import { getMusicPlayer } from '$lib/audio/player';
	import MusicControl from '$lib/components/MusicControl.svelte';
	import SiteHeader from '$lib/components/SiteHeader.svelte';
	import ThemeToggle from '$lib/components/ThemeToggle.svelte';
	import { setPlatform } from '$lib/platform/platform';
	import { desktop } from '../platform';

	let { children }: { children: Snippet } = $props();
	setPlatform(desktop);

	// The same music as in the sandbox on the site.
	onMount(() => {
		const music = getMusicPlayer();
		music.enter('concentration');
		return () => music.leave('concentration');
	});

	/** A file that is dropped or pasted would go into the document unseen. Files are opened in the File menu. */
	function keepFilesOut(event: DragEvent | ClipboardEvent) {
		const data = 'dataTransfer' in event ? event.dataTransfer : event.clipboardData;
		if (!data?.types.includes('Files')) return;
		event.preventDefault();
		event.stopPropagation();
	}
</script>

<svelte:window
	ondragovercapture={keepFilesOut}
	ondropcapture={keepFilesOut}
	onpastecapture={keepFilesOut}
/>

<div class="app">
	<SiteHeader>
		{#snippet end()}
			<MusicControl />
			<ThemeToggle />
		{/snippet}
	</SiteHeader>
	<div class="page">
		{@render children()}
	</div>
</div>

<style>
	.app {
		display: grid;
		grid-template-rows: auto minmax(0, 1fr);
		height: 100dvh;
		overflow: hidden;
	}
</style>
