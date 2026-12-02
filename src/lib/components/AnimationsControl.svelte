<script lang="ts">
	import { onMount } from 'svelte';
	import { initializeMotion, motion, setAnimations } from '$lib/motion';
	const id = $props.id();
	onMount(initializeMotion);
</script>

<div class="motion-setting">
	<div class="setting-label">
		<input
			{id}
			name="animations"
			type="checkbox"
			checked={$motion.enabled}
			disabled={!$motion.ready || $motion.reduced}
			aria-describedby={`${id}-help`}
			onchange={(event) => setAnimations(event.currentTarget.checked)}
		/>
		<label for={id}>Animations</label>
	</div>
	<p id={`${id}-help`}>
		{#if $motion.reduced}
			Your system's reduced-motion preference is on, so animations are disabled.
		{:else}
			Show animated dialogue, text effects, and completion celebrations. Changes are saved
			automatically in this browser.
		{/if}
	</p>
</div>

<style>
	.setting-label {
		display: flex;
		align-items: center;
		gap: var(--space-3);
		min-height: 3rem;
	}
	input {
		width: 1.25rem;
		height: 1.25rem;
		margin: 0;
		accent-color: var(--color-brand);
		flex: none;
	}
	label {
		display: flex;
		align-items: center;
		min-height: 3rem;
		font-weight: var(--weight-bold);
		cursor: pointer;
	}
	input:disabled + label {
		cursor: default;
	}
	p {
		margin: 0;
		color: var(--color-text-muted);
		font-size: var(--text-sm);
	}
</style>
