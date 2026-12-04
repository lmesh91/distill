<script lang="ts">
	import TranslatorPlayground from '$lib/components/TranslatorPlayground.svelte';
</script>

<svelte:head><title>Playground · Distill</title></svelte:head>

<main class="sandbox">
	<header>
		<h1>Proof playground</h1>
		<p>Try Lean and read its English translation. Nothing here is saved or scored.</p>
	</header>
	<TranslatorPlayground />
</main>

<style>
	.sandbox {
		max-inline-size: var(--page-width);
		margin-inline: auto;
		padding: var(--space-7) var(--page-gutter);
	}
	h1 {
		margin: 0 0 var(--space-2);
		font-size: var(--text-2xl);
		letter-spacing: -0.04em;
	}
	header p {
		margin: 0 0 var(--space-6);
		color: var(--color-text-muted);
	}
</style>
