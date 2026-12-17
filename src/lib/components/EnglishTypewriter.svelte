<script lang="ts">
	import RichText from '$lib/components/RichText.svelte';
	import type {
		ApplyEnglishStepResult,
		EnglishSuggestion,
		GoalContext,
		SemanticInterpretation
	} from '$lib/lean/client';

	let {
		goal = null,
		suggestions = [],
		showLeanPreview = true,
		busy = false,
		lastResult = null,
		placeholder = 'Write the next step in English… e.g. "Let x ∈ A." or "Hence x ∈ A."',
		onsubmit,
		onselectCandidate,
		oninsertGap,
		onqueryChange
	}: {
		goal?: GoalContext | null;
		suggestions?: EnglishSuggestion[];
		showLeanPreview?: boolean;
		busy?: boolean;
		lastResult?: ApplyEnglishStepResult | null;
		placeholder?: string;
		onsubmit: (english: string) => void;
		onselectCandidate?: (english: string, candidateId: string) => void;
		oninsertGap?: () => void;
		onqueryChange?: (query: string) => void;
	} = $props();

	let inputText = $state('');
	let inputEl = $state<HTMLInputElement>();
	let dropdownOpen = $state(false);
	let activeIdx = $state(0);

	const MATH_SYMBOLS = ['∈', '∉', '⊆', '∩', '∪', '∧', '∨', '→', '=', '∀'];

	const filteredSuggestions = $derived.by(() => {
		const q = inputText.trim().toLowerCase();
		if (!q) return suggestions.slice(0, 6);
		const matches = suggestions.filter(
			(s) =>
				s.english.toLowerCase().includes(q) ||
				s.label.toLowerCase().includes(q) ||
				s.leanPreview.toLowerCase().includes(q)
		);
		return (matches.length > 0 ? matches : suggestions).slice(0, 6);
	});

	const ambiguousCandidates = $derived<SemanticInterpretation[]>(
		lastResult?.intent.elaboration.kind === 'ambiguous' ? lastResult.intent.candidates : []
	);

	const unresolvedHint = $derived<string | null>(
		lastResult?.intent.elaboration.kind === 'unresolved' ? lastResult.intent.elaboration.hint : null
	);

	function submitCurrent() {
		const trimmed = inputText.trim();
		if (!trimmed || busy) return;
		onsubmit(trimmed);
		inputText = '';
		dropdownOpen = false;
		activeIdx = 0;
	}

	function applySuggestion(s: EnglishSuggestion) {
		if (busy) return;
		onsubmit(s.english);
		inputText = '';
		dropdownOpen = false;
		activeIdx = 0;
	}

	function insertSymbol(sym: string) {
		if (!inputEl) {
			inputText += sym;
			return;
		}
		const start = inputEl.selectionStart ?? inputText.length;
		const end = inputEl.selectionEnd ?? inputText.length;
		inputText = inputText.slice(0, start) + sym + inputText.slice(end);
		onqueryChange?.(inputText);
		requestAnimationFrame(() => {
			if (!inputEl) return;
			inputEl.focus();
			inputEl.setSelectionRange(start + sym.length, start + sym.length);
		});
	}

	function handleKeydown(e: KeyboardEvent) {
		if (e.key === 'ArrowDown') {
			e.preventDefault();
			dropdownOpen = true;
			if (filteredSuggestions.length > 0) {
				activeIdx = (activeIdx + 1) % filteredSuggestions.length;
			}
		} else if (e.key === 'ArrowUp') {
			e.preventDefault();
			dropdownOpen = true;
			if (filteredSuggestions.length > 0) {
				activeIdx = (activeIdx - 1 + filteredSuggestions.length) % filteredSuggestions.length;
			}
		} else if (e.key === 'Tab' && filteredSuggestions.length > 0 && dropdownOpen) {
			e.preventDefault();
			inputText = filteredSuggestions[activeIdx]?.english ?? inputText;
			onqueryChange?.(inputText);
		} else if (e.key === 'Enter') {
			e.preventDefault();
			submitCurrent();
		} else if (e.key === 'Escape') {
			dropdownOpen = false;
		}
	}
</script>

<div class="english-typewriter">
	{#if goal}
		<div class="goal-strip">
			<span class="goal-label">Current goal</span>
			<span class="goal-expr">
				{#if goal.targetEnglish.length > 0}
					<RichText parts={goal.targetEnglish} />
				{:else}
					<code>{goal.targetLean}</code>
				{/if}
			</span>
			{#if goal.englishItems.length > 0}
				<div class="facts-strip">
					<span class="facts-label">Known:</span>
					{#each goal.englishItems.slice(0, 4) as item (item.id)}
						<span class="fact-pill"><RichText parts={item.text} /></span>
					{/each}
				</div>
			{/if}
		</div>
	{/if}

	<div class="input-row">
		<div class="input-box">
			<input
				bind:this={inputEl}
				type="text"
				class="step-input"
				bind:value={inputText}
				{placeholder}
				disabled={busy}
				onfocus={() => (dropdownOpen = true)}
				onblur={() => setTimeout(() => (dropdownOpen = false), 160)}
				oninput={() => {
					dropdownOpen = true;
					activeIdx = 0;
					onqueryChange?.(inputText);
				}}
				onkeydown={handleKeydown}
				aria-label="Enter next English proof step"
			/>
			{#if dropdownOpen && filteredSuggestions.length > 0}
				<ul class="ac-menu" role="listbox" aria-label="Suggested English steps">
					{#each filteredSuggestions as s, i (s.id)}
						<li>
							<button
								type="button"
								class="ac-item"
								class:selected={i === activeIdx}
								onmousedown={(e) => {
									e.preventDefault();
									applySuggestion(s);
								}}
							>
								<div class="ac-main">
									<span class="ac-english">{s.english}</span>
									<span class="ac-detail">{s.detail}</span>
								</div>
								{#if showLeanPreview}
									<code class="ac-lean">{s.leanPreview}</code>
								{/if}
							</button>
						</li>
					{/each}
				</ul>
			{/if}
		</div>
		<button
			type="button"
			class="run-btn"
			disabled={busy || !inputText.trim()}
			onclick={submitCurrent}
		>
			{busy ? 'Checking…' : 'Add step'}
		</button>
	</div>

	<div class="toolbar-row">
		<div class="symbol-strip" aria-label="Insert math symbol">
			{#each MATH_SYMBOLS as sym (sym)}
				<button
					type="button"
					class="sym-btn"
					onclick={() => insertSymbol(sym)}
					title={`Insert ${sym}`}
				>
					{sym}
				</button>
			{/each}
		</div>
		<span class="hint-key">Tab to autocomplete · Enter to run</span>
	</div>

	{#if suggestions.length > 0 && !dropdownOpen}
		<div class="quick-chips" aria-label="Quick proof moves">
			{#each suggestions.slice(0, 4) as s (s.id)}
				<button
					type="button"
					class="chip-btn cat-{s.category}"
					onclick={() => applySuggestion(s)}
					title={s.detail}
				>
					<span class="chip-label">{s.label}</span>
					{#if showLeanPreview}
						<code class="chip-lean">{s.leanPreview}</code>
					{/if}
				</button>
			{/each}
		</div>
	{/if}

	{#if ambiguousCandidates.length > 0 && lastResult}
		<div class="intent-card ambiguous">
			<p class="intent-title">
				Which meaning did you intend for “{lastResult.intent.surface}”?
			</p>
			<div class="candidate-list">
				{#each ambiguousCandidates as cand (cand.id)}
					<button
						type="button"
						class="cand-btn"
						onclick={() => onselectCandidate?.(lastResult.intent.surface, cand.id)}
					>
						<strong>{cand.label}</strong>
						{#if cand.explanation}
							<span class="cand-expl">{cand.explanation}</span>
						{/if}
						{#if showLeanPreview}
							<code>{cand.leanCode}</code>
						{/if}
					</button>
				{/each}
			</div>
		</div>
	{:else if unresolvedHint}
		<div class="intent-card unresolved">
			<p class="intent-title">{unresolvedHint}</p>
			{#if oninsertGap}
				<button type="button" class="gap-btn" onclick={oninsertGap}>
					Insert as proof gap (sorry)
				</button>
			{/if}
		</div>
	{/if}
</div>

<style>
	.english-typewriter {
		margin-top: 10px;
		padding: 10px 12px;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-md);
		background: var(--color-surface-sunken);
		display: flex;
		flex-direction: column;
		gap: 8px;
	}

	.goal-strip {
		display: flex;
		flex-wrap: wrap;
		align-items: baseline;
		gap: 6px 10px;
		font-size: 0.86rem;
	}

	.goal-label {
		font-size: 0.72rem;
		font-weight: 700;
		text-transform: uppercase;
		letter-spacing: 0.06em;
		color: var(--color-accent, #2563eb);
	}

	.goal-expr {
		font-weight: 500;
	}

	.facts-strip {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: 4px;
		width: 100%;
		margin-top: 2px;
	}

	.facts-label {
		font-size: 0.75rem;
		color: var(--color-text-subtle);
	}

	.fact-pill {
		display: inline-flex;
		align-items: center;
		padding: 1px 7px;
		font-size: 0.78rem;
		border-radius: 999px;
		background: var(--color-surface);
		border: 1px solid var(--color-border-subtle);
	}

	.input-row {
		display: flex;
		gap: 8px;
		align-items: stretch;
	}

	.input-box {
		position: relative;
		flex: 1 1 auto;
	}

	.step-input {
		width: 100%;
		padding: 8px 10px;
		font-size: 0.9rem;
		font-family: var(--font-serif, inherit);
		border: 1px solid var(--color-border);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
	}

	.step-input:focus {
		outline: 2px solid color-mix(in srgb, var(--color-accent, #2563eb) 35%, transparent);
		border-color: var(--color-accent, #2563eb);
	}

	.run-btn {
		padding: 0 14px;
		border: none;
		border-radius: var(--radius-sm);
		background: var(--color-accent, #2563eb);
		color: #fff;
		font-size: 0.84rem;
		font-weight: 600;
		cursor: pointer;
		white-space: nowrap;
	}

	.run-btn:disabled {
		opacity: 0.5;
		cursor: default;
	}

	.ac-menu {
		position: absolute;
		left: 0;
		right: 0;
		top: calc(100% + 4px);
		z-index: 30;
		list-style: none;
		margin: 0;
		padding: 4px;
		background: var(--color-surface);
		border: 1px solid var(--color-border);
		border-radius: var(--radius-md);
		box-shadow: 0 8px 24px rgba(0, 0, 0, 0.14);
		max-height: 240px;
		overflow-y: auto;
	}

	.ac-item {
		width: 100%;
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: 10px;
		padding: 6px 8px;
		border: none;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text);
		text-align: left;
		cursor: pointer;
	}

	.ac-item:hover,
	.ac-item.selected {
		background: color-mix(in srgb, var(--color-accent, #2563eb) 12%, transparent);
	}

	.ac-main {
		display: flex;
		flex-direction: column;
		min-width: 0;
	}

	.ac-english {
		font-size: 0.86rem;
		font-weight: 500;
	}

	.ac-detail {
		font-size: 0.74rem;
		color: var(--color-text-subtle);
	}

	.ac-lean {
		font-size: 0.74rem;
		padding: 2px 6px;
		border-radius: var(--radius-sm);
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
		flex-shrink: 0;
	}

	.toolbar-row {
		display: flex;
		align-items: center;
		justify-content: space-between;
		flex-wrap: wrap;
		gap: 6px;
	}

	.symbol-strip {
		display: flex;
		flex-wrap: wrap;
		gap: 3px;
	}

	.sym-btn {
		padding: 2px 7px;
		font-size: 0.82rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		cursor: pointer;
	}

	.sym-btn:hover {
		border-color: var(--color-accent, #2563eb);
	}

	.hint-key {
		font-size: 0.72rem;
		color: var(--color-text-subtle);
	}

	.quick-chips {
		display: flex;
		flex-wrap: wrap;
		gap: 6px;
	}

	.chip-btn {
		display: inline-flex;
		align-items: center;
		gap: 6px;
		padding: 4px 9px;
		font-size: 0.78rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: 999px;
		background: var(--color-surface);
		color: var(--color-text);
		cursor: pointer;
	}

	.chip-btn:hover {
		border-color: var(--color-accent, #2563eb);
		background: color-mix(in srgb, var(--color-accent, #2563eb) 8%, var(--color-surface));
	}

	.chip-lean {
		font-size: 0.7rem;
		color: var(--color-text-subtle);
	}

	.intent-card {
		padding: 8px 10px;
		border-radius: var(--radius-sm);
		font-size: 0.82rem;
	}

	.intent-card.ambiguous {
		background: color-mix(in srgb, #d97706 10%, var(--color-surface));
		border: 1px solid color-mix(in srgb, #d97706 35%, transparent);
	}

	.intent-card.unresolved {
		background: color-mix(in srgb, #dc2626 8%, var(--color-surface));
		border: 1px solid color-mix(in srgb, #dc2626 30%, transparent);
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: 8px;
		flex-wrap: wrap;
	}

	.intent-title {
		margin: 0;
		font-weight: 500;
	}

	.candidate-list {
		display: flex;
		flex-direction: column;
		gap: 4px;
		margin-top: 6px;
	}

	.cand-btn {
		display: flex;
		flex-direction: column;
		align-items: flex-start;
		gap: 2px;
		padding: 6px 8px;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		cursor: pointer;
		text-align: left;
	}

	.cand-btn:hover {
		border-color: var(--color-accent, #2563eb);
	}

	.cand-expl {
		font-size: 0.75rem;
		color: var(--color-text-subtle);
	}

	.gap-btn {
		padding: 4px 10px;
		font-size: 0.76rem;
		border: 1px solid var(--color-border);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-text);
		cursor: pointer;
	}
</style>
