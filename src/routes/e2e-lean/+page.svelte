<script lang="ts">
	import { page } from '$app/state';
	import Sandbox from '$lib/components/Sandbox.svelte';
	import LevelPage from '../app/levels/[slug]/+page.svelte';
	import type { PageProps } from './$types';

	let { data }: PageProps = $props();

	const code = `import Distill
open Distill Distill.Set Distill.English

distill theorem subsets of subsets
  Let A, B, and C be sets. Suppose A ⊆ B and B ⊆ C. Then A ⊆ C.
proof
  Let x ∈ A.
  So x ∈ C.
`;
	/** A level as the database would give it: `/e2e-lean?level` */
	const level = {
		userId: 'tester',
		level: {
			id: '000000000000000000000001',
			slug: 'subsets',
			order: 1,
			title: 'Subsets of subsets',
			description: '',
			type: 'guided' as const,
			statement: '',
			starterCode: code,
			lockedLines: [],
			hints: []
		},
		initialCode: code,
		lockedLines: [],
		lastSavedAt: null,
		serverNow: Date.now(),
		completed: false,
		nextLevelSlug: null,
		theoremLevels: {}
	};
</script>

{#if page.url.searchParams.has('level')}
	<LevelPage data={{ ...data, ...level }} params={{ slug: 'subsets' }} form={undefined} />
{:else}
	<Sandbox account={page.url.searchParams.get('account')} isTested />
{/if}
