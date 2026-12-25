<script lang="ts">
	import type { Snippet } from 'svelte';
	import '$lib/styles';
	import { setPlatform } from '$lib/platform/platform';
	import { desktop } from '../platform';

	let { children }: { children: Snippet } = $props();
	setPlatform(desktop);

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

{@render children()}
