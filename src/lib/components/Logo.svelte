<script lang="ts">
	import logo from '$lib/assets/distill-logo.png';
</script>

<img src={logo} alt="Distill" width="92" height="32" />

<style>
	img {
		display: block;
		width: auto;
		height: 2rem;
		/* the logo is pixel art, so keep its edges sharp when scaled */
		image-rendering: pixelated;
	}

	/* the logo blue is dark on dark backgrounds, so lift it a little */
	:global(:root[data-theme='dark']) img {
		filter: brightness(1.45);
	}

	@media (prefers-color-scheme: dark) {
		:global(:root:not([data-theme='light'])) img {
			filter: brightness(1.45);
		}
	}
</style>
