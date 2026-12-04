<script lang="ts">
	import { onMount } from 'svelte';
	import PixelIcon from './PixelIcon.svelte';
	import { currentTheme, setTheme, type Theme } from '$lib/theme';

	// null until mounted, since the server can't know the visitor's theme
	let theme = $state<Theme | null>(null);

	onMount(() => {
		theme = currentTheme();
		// keep the icon right if the system setting changes and nothing was picked
		const media = matchMedia('(prefers-color-scheme: dark)');
		const follow = () => (theme = currentTheme());
		media.addEventListener('change', follow);
		return () => media.removeEventListener('change', follow);
	});

	function toggle() {
		const next = theme === 'dark' ? 'light' : 'dark';
		setTheme(next);
		theme = next;
	}

	const label = $derived(theme === 'dark' ? 'Switch to light theme' : 'Switch to dark theme');
</script>

<button
	class="theme-toggle button ghost small"
	type="button"
	onclick={toggle}
	aria-label={label}
	title={label}
	disabled={theme === null}
>
	<PixelIcon name={theme === 'dark' ? 'sun' : 'moon'} />
</button>

<style>
	.theme-toggle {
		min-inline-size: 40px;
		min-block-size: 40px;
		padding: 8px;
	}
</style>
