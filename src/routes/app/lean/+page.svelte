<script lang="ts">
	import Sandbox from '$lib/components/Sandbox.svelte';

	let { data }: { data: { userId: string | null } } = $props();
</script>

<!-- What is open belongs to who has it open. Somebody else begins with a page of their own. -->
{#key data.userId}
	<Sandbox account={data.userId} />
{/key}
