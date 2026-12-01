<script lang="ts">
	import { onMount } from 'svelte';
	import { initializeMotion, motion, setAnimations } from '$lib/motion';
	onMount(initializeMotion);
</script>

<button
	class="button ghost small"
	type="button"
	aria-pressed={$motion.enabled}
	aria-label="Animations"
	title={$motion.reduced
		? 'Animations are off because your system prefers reduced motion'
		: 'Turn game animations on or off'}
	disabled={!$motion.ready || $motion.reduced}
	onclick={() => setAnimations(!$motion.chosen)}
>
	Animations <span aria-hidden="true">{$motion.enabled ? 'on' : 'off'}</span>
</button>
