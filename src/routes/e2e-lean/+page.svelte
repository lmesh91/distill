<script lang="ts">
	import { page } from '$app/state';
	import Sandbox from '$lib/components/Sandbox.svelte';
</script>

<Sandbox account={page.url.searchParams.get('account')} isTested />
