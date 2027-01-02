<script lang="ts">
	import { onMount, type Snippet } from 'svelte';
	import { getMusicPlayer } from '$lib/audio/player';

	let { children }: { children: Snippet } = $props();

	// the original "Distill" track (#175) plays on game/level pages and stops when the user leaves
	onMount(() => {
		const music = getMusicPlayer();
		music.enter('distill');
		return () => music.leave('distill');
	});
</script>

{@render children()}
