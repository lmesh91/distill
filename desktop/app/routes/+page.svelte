<script lang="ts">
	import Logo from '$lib/components/Logo.svelte';
	import Sandbox from '$lib/components/Sandbox.svelte';
	import Protection from '../Protection.svelte';
	import ThemeToggle from '$lib/components/ThemeToggle.svelte';
</script>

<!-- The sandbox is all there is, so its bar is the only one. -->
<div class="app">
	<Sandbox>
		{#snippet barStart()}
			<Logo />
		{/snippet}
		{#snippet barEnd()}
			<Protection />
			<ThemeToggle />
		{/snippet}
	</Sandbox>
</div>

<style>
	.app {
		--sandbox-height: 100dvh;
	}
</style>
