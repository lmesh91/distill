<script lang="ts">
	import { page } from '$app/state';
	import LeanSandboxPage from '../app/lean/+page.svelte';
</script>

<LeanSandboxPage data={{ userId: page.url.searchParams.get('account') }} />
