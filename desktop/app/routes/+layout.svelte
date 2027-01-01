<script lang="ts">
	import type { Snippet } from 'svelte';
	import '$lib/styles';
	import { setPlatform } from '$lib/platform/platform';
	import { desktop } from '../platform';

	let { children }: { children: Snippet } = $props();
	setPlatform(desktop);
</script>

{@render children()}
