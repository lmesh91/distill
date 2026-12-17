<script lang="ts">
	import { onMount } from 'svelte';
	import { SvelteSet } from 'svelte/reactivity';
	import type { ProjectFileNode } from '../../routes/api/lean/project/+server';

	let {
		activePath = null,
		onselectFile
	}: {
		activePath?: string | null;
		onselectFile: (path: string, content: string, source: 'distill' | 'local') => void;
	} = $props();

	let projectName = $state('Distill (lean/)');
	let sourceKind = $state<'distill' | 'local'>('distill');
	let tree = $state<ProjectFileNode[]>([]);
	let localFiles = $state<Record<string, string>>({});
	let loading = $state(false);
	let errorMsg = $state<string | null>(null);
	let filter = $state('');
	let expandedDirs = new SvelteSet<string>(['Distill', 'Distill/Definitions', 'Distill/Levels']);
	let folderInput = $state<HTMLInputElement>();

	async function loadDistillProject() {
		loading = true;
		errorMsg = null;
		try {
			const res = await fetch('/api/lean/project');
			if (!res.ok) throw new Error('Could not load Lean project');
			const data = (await res.json()) as { projectName: string; tree: ProjectFileNode[] };
			projectName = data.projectName;
			tree = data.tree;
			sourceKind = 'distill';
			localFiles = {};
		} catch (e) {
			errorMsg = e instanceof Error ? e.message : 'Failed to load project';
		} finally {
			loading = false;
		}
	}

	async function openFile(filePath: string) {
		if (sourceKind === 'local') {
			const content = localFiles[filePath];
			if (content !== undefined) onselectFile(filePath, content, 'local');
			return;
		}
		try {
			const res = await fetch(`/api/lean/project?path=${encodeURIComponent(filePath)}`);
			if (!res.ok) throw new Error('Could not read file');
			const data = (await res.json()) as { path: string; content: string };
			onselectFile(data.path, data.content, 'distill');
		} catch (e) {
			errorMsg = e instanceof Error ? e.message : 'Failed to open file';
		}
	}

	function buildTreeFromPaths(paths: string[]): ProjectFileNode[] {
		const root: ProjectFileNode[] = [];
		for (const fullPath of paths.sort()) {
			const parts = fullPath.split('/');
			let cur = root;
			let acc = '';
			for (let i = 0; i < parts.length; i++) {
				const name = parts[i];
				acc = acc ? `${acc}/${name}` : name;
				const isFile = i === parts.length - 1;
				let existing = cur.find((n) => n.name === name && n.kind === (isFile ? 'file' : 'dir'));
				if (!existing) {
					existing = isFile
						? { name, path: fullPath, kind: 'file' }
						: { name, path: acc, kind: 'dir', children: [] };
					cur.push(existing);
				}
				if (!isFile && existing.children) cur = existing.children;
			}
		}
		return root;
	}

	async function handleLocalFolder(event: Event) {
		const input = event.currentTarget as HTMLInputElement;
		const files = Array.from(input.files ?? []).filter((f) => f.name.endsWith('.lean'));
		if (files.length === 0) {
			errorMsg = 'No .lean files found in the selected folder.';
			input.value = '';
			return;
		}
		loading = true;
		errorMsg = null;
		const map: Record<string, string> = {};
		const firstRel = files[0].webkitRelativePath || files[0].name;
		const topFolder = firstRel.includes('/') ? firstRel.split('/')[0] : 'Local project';
		for (const f of files) {
			const rel = f.webkitRelativePath || f.name;
			map[rel] = await f.text();
		}
		localFiles = map;
		projectName = topFolder;
		sourceKind = 'local';
		tree = buildTreeFromPaths(Object.keys(map));
		expandedDirs.clear();
		expandedDirs.add(topFolder);
		loading = false;
		input.value = '';
		const firstPath = Object.keys(map).sort()[0];
		if (firstPath) onselectFile(firstPath, map[firstPath], 'local');
	}

	function toggleDir(dirPath: string) {
		if (expandedDirs.has(dirPath)) expandedDirs.delete(dirPath);
		else expandedDirs.add(dirPath);
	}

	function flattenFiltered(nodes: ProjectFileNode[], query: string): ProjectFileNode[] {
		const q = query.trim().toLowerCase();
		const out: ProjectFileNode[] = [];
		function walk(list: ProjectFileNode[]) {
			for (const n of list) {
				if (n.kind === 'file' && n.path.toLowerCase().includes(q)) out.push(n);
				if (n.children) walk(n.children);
			}
		}
		walk(nodes);
		return out;
	}

	const filteredFiles = $derived(filter.trim() ? flattenFiltered(tree, filter) : []);

	onMount(() => {
		void loadDistillProject();
	});
</script>

{#snippet renderNodes(nodes: ProjectFileNode[], depth: number)}
	{#each nodes as node (node.path)}
		{#if node.kind === 'dir'}
			{@const isOpen = expandedDirs.has(node.path)}
			<button
				type="button"
				class="tree-row dir-row"
				style:padding-left={`${8 + depth * 14}px`}
				onclick={() => toggleDir(node.path)}
				aria-expanded={isOpen}
			>
				<span class="chev">{isOpen ? '▾' : '▸'}</span>
				<span class="node-label">{node.name}</span>
			</button>
			{#if isOpen && node.children}
				{@render renderNodes(node.children, depth + 1)}
			{/if}
		{:else}
			<button
				type="button"
				class="tree-row file-row"
				class:active={activePath === node.path}
				style:padding-left={`${22 + depth * 14}px`}
				onclick={() => void openFile(node.path)}
				title={node.path}
			>
				<span class="file-dot"></span>
				<span class="node-label">{node.name}</span>
			</button>
		{/if}
	{/each}
{/snippet}

<aside class="project-explorer" aria-label="Lean project files">
	<div class="explorer-head">
		<div class="explorer-title">
			<span class="eyebrow">Project</span>
			<strong class="project-name" title={projectName}>{projectName}</strong>
		</div>
		<div class="explorer-actions">
			<button
				type="button"
				class="mini-btn"
				onclick={() => folderInput?.click()}
				title="Open a local Lean project folder from your computer"
			>
				Open folder
			</button>
			{#if sourceKind === 'local'}
				<button type="button" class="mini-btn" onclick={() => void loadDistillProject()}>
					Distill
				</button>
			{/if}
			<input
				bind:this={folderInput}
				type="file"
				webkitdirectory
				multiple
				class="sr-only"
				onchange={handleLocalFolder}
			/>
		</div>
	</div>

	<div class="search-wrap">
		<input
			type="search"
			class="search-input"
			bind:value={filter}
			placeholder="Filter .lean files…"
			aria-label="Filter Lean project files"
		/>
	</div>

	{#if errorMsg}
		<p class="explorer-error">{errorMsg}</p>
	{/if}

	<div class="tree-scroll">
		{#if loading}
			<p class="explorer-muted">Loading project…</p>
		{:else if filter.trim()}
			{#if filteredFiles.length === 0}
				<p class="explorer-muted">No matching .lean files.</p>
			{:else}
				{#each filteredFiles as file (file.path)}
					<button
						type="button"
						class="tree-row file-row flat"
						class:active={activePath === file.path}
						onclick={() => void openFile(file.path)}
						title={file.path}
					>
						<span class="node-label">{file.path}</span>
					</button>
				{/each}
			{/if}
		{:else if tree.length === 0}
			<p class="explorer-muted">No .lean files found.</p>
		{:else}
			{@render renderNodes(tree, 0)}
		{/if}
	</div>
</aside>

<style>
	.project-explorer {
		display: flex;
		flex-direction: column;
		height: 100%;
		min-height: 0;
		background: var(--color-surface);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-md);
		overflow: hidden;
	}

	.explorer-head {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: 8px;
		padding: 10px 12px;
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
	}

	.explorer-title {
		display: flex;
		flex-direction: column;
		min-width: 0;
	}

	.eyebrow {
		font-size: 10px;
		text-transform: uppercase;
		letter-spacing: 0.08em;
		color: var(--color-text-subtle);
	}

	.project-name {
		font-size: 0.85rem;
		font-weight: 600;
		white-space: nowrap;
		overflow: hidden;
		text-overflow: ellipsis;
	}

	.explorer-actions {
		display: flex;
		gap: 4px;
		flex-shrink: 0;
	}

	.mini-btn {
		padding: 3px 8px;
		font-size: 0.74rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		cursor: pointer;
	}

	.mini-btn:hover {
		background: var(--color-surface-sunken);
	}

	.search-wrap {
		padding: 8px;
		border-bottom: 1px solid var(--color-border-subtle);
	}

	.search-input {
		width: 100%;
		padding: 5px 8px;
		font-size: 0.8rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
	}

	.tree-scroll {
		flex: 1 1 auto;
		overflow-y: auto;
		padding: 6px 4px;
	}

	.tree-row {
		display: flex;
		align-items: center;
		gap: 6px;
		width: 100%;
		padding: 4px 8px;
		border: none;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text);
		font-size: 0.82rem;
		text-align: left;
		cursor: pointer;
	}

	.tree-row:hover {
		background: var(--color-surface-sunken);
	}

	.dir-row {
		font-weight: 500;
		color: var(--color-text-muted);
	}

	.file-row.active {
		background: color-mix(in srgb, var(--color-accent, #2563eb) 14%, transparent);
		color: var(--color-accent, #2563eb);
		font-weight: 600;
	}

	.file-row.flat {
		padding-left: 10px;
	}

	.chev {
		font-size: 0.72rem;
		width: 10px;
		text-align: center;
		flex-shrink: 0;
	}

	.file-dot {
		width: 5px;
		height: 5px;
		border-radius: 999px;
		background: currentColor;
		opacity: 0.45;
		flex-shrink: 0;
	}

	.node-label {
		overflow: hidden;
		text-overflow: ellipsis;
		white-space: nowrap;
	}

	.explorer-muted {
		padding: 12px;
		font-size: 0.82rem;
		color: var(--color-text-subtle);
	}

	.explorer-error {
		margin: 6px 8px 0;
		padding: 6px 8px;
		font-size: 0.78rem;
		border-radius: var(--radius-sm);
		background: color-mix(in srgb, #dc2626 10%, transparent);
		color: #b91c1c;
	}

	.sr-only {
		position: absolute;
		width: 1px;
		height: 1px;
		overflow: hidden;
		clip: rect(0 0 0 0);
		white-space: nowrap;
	}
</style>
