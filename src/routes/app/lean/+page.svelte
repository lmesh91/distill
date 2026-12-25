<script lang="ts">
	import Sandbox from '$lib/components/Sandbox.svelte';

	let { data }: { data: { userId: string | null } } = $props();
</script>

<Sandbox account={data.userId} />
