<script lang="ts">
	import { createGoalTracker } from '$lib/editor/goalTracker';
	import { onDestroy, onMount, untrack } from 'svelte';
	import { navigating } from '$app/state';
	import { resolve } from '$app/paths';
	import { playSound } from '$lib/audio/player';
	import EnglishEditor from '$lib/components/EnglishEditor.svelte';
	import LeanEditor from '$lib/components/LeanEditor.svelte';
	import LeanResults from '$lib/components/LeanResults.svelte';
	import LevelLayout from '$lib/components/LevelLayout.svelte';
	import LevelComplete from '$lib/components/LevelComplete.svelte';
	import ProofContext from '$lib/components/ProofContext.svelte';
	import { notShownAt } from '$lib/editor/notShown';
	import RichText from '$lib/components/RichText.svelte';
	import SaveStatus from '$lib/components/SaveStatus.svelte';
	import ProofCheckStatus from '$lib/components/ProofCheckStatus.svelte';
	import {
		applyBlockOp,
		createUnstructuredDocument,
		mapViewChangeToOp,
		projectView,
		reconcileInspection,
		withDetails,
		type BlockDocument
	} from '$lib/document/hybridDocument';
	import { proofTrees, withFold, type Fold } from '$lib/document/levels';
	import { createDetailLoader } from '$lib/document/detailLoader';
	import { computeDocumentStatus } from '$lib/document/status';
	import { buildPreviewMeta, type LivePreviewMeta } from '$lib/editor/livePreview';
	import { createProofChecker, type ProofCheckState } from '$lib/levels/proofCheck';
	import { findLockedLines } from '$lib/levels/lockedLines';
	import { formatDuration, levelScore, type LevelScore } from '$lib/levels/score';
	import type { Diagnostic, DocumentInspection, GoalAtResult, RpcSpan } from '$lib/lean/client';
	import {
		createAutosaver,
		saveLevelCode,
		syncClock,
		type Autosaver,
		type SaveState
	} from '$lib/levels/autosave';
	import type { PageProps } from './$types';

	let { data }: PageProps = $props();
	let code = $state(untrack(() => data.initialCode));
	/** The lines that nobody can change in the text that was put there last, which is the author's own or the level's */
	let lockedLines = $state(untrack(() => data.lockedLines));
	let hybrid = $state<BlockDocument>(untrack(() => createUnstructuredDocument(data.initialCode)));
	let langMode = $state<'both' | 'english' | 'lean'>('both');
	let status = $state('Connecting…');
	let leanDiagnostics = $state<Diagnostic[]>([]);
	let inspection = $state<DocumentInspection | null>(null);
	let goalAt = $state<GoalAtResult | null>(null);
	let goalLoading = $state(false);
	let cursorPos = $state<{ line: number; character: number }>({ line: 0, character: 0 });
	let hoveredHybridLine = $state<number | null>(null);

	let leanEditor = $state<LeanEditor>();

	const englishProj = $derived(projectView(hybrid, 'english'));
	const leanProj = $derived(projectView(hybrid, 'lean'));

	const theoremLevels = $derived(
		Object.fromEntries(
			Object.entries(data.theoremLevels).map(([name, { slug, title }]) => [
				name,
				{ title, href: resolve('/app/levels/[slug]', { slug }) }
			])
		)
	);

	/** The text that Lean's last answer is about */
	let inspectedCode = $state<string | null>(null);
	const verdict = $derived(
		computeDocumentStatus({
			leanDiagnostics,
			leanViewDiagnostics: [],
			leanStatus: status,
			leanViewStatus: 'idle',
			structuredFromLean: hybrid.structuredFromLean,
			inspection,
			inspectionIsCurrent: inspectedCode === code,
			hybridSource: code,
			lastEditAt: 0
		})
	);

	const trees = $derived(proofTrees(hybrid, englishProj));
	const handleFold = (fold: Fold) =>
		(hybrid = { ...hybrid, folds: withFold(hybrid.folds, trees, fold) });
	/** Counts the edits. */
	let codeVersion = 0;
	const details = createDetailLoader({
		ask: (declName, leanId) => leanEditor?.expandStep(declName, leanId) ?? Promise.resolve(null),
		version: () => codeVersion,
		onload: (stepId, leanId, found) => (hybrid = withDetails(hybrid, stepId, leanId, found))
	});

	const previewMeta = $derived.by((): LivePreviewMeta => buildPreviewMeta(hybrid, englishProj));

	const highlightedEnglishLines = $derived(
		hoveredHybridLine !== null ? (englishProj.hybridToViewLines.get(hoveredHybridLine) ?? []) : []
	);

	const highlightedLeanSpans = $derived.by((): RpcSpan[] => {
		if (hoveredHybridLine === null) return [];
		const vLines = leanProj.hybridToViewLines.get(hoveredHybridLine) ?? [];
		const lines = code.split('\n');
		return vLines.map((ln) => ({
			startLine: ln,
			startChar: 0,
			endLine: ln,
			endChar: (lines[ln] ?? '').length
		}));
	});

	// the post-completion dialog, opened when a proof check is accepted
	let showCompletion = $state(false);
	// set once a check is accepted here, so the completed note shows without reloading the page
	let solvedNow = $state(false);
	// the score from the accepted check, shown in the completion dialog
	let score = $state<LevelScore | null>(null);
	const completed = $derived(data.completed || solvedNow);
	let saveState = $state<SaveState>({ kind: 'idle' });
	// true while SvelteKit loads another level and its saved code
	const loadingLevel = $derived(navigating.to?.route.id === '/app/levels/[slug]');
	let check = $state<ProofCheckState>({ kind: 'idle' });
	const checker = createProofChecker({
		onstate: (next) => {
			check = next;
			if (next.kind === 'accepted') {
				score = levelScore(next.result.progress);
				solvedNow = true;
				showCompletion = true;
			}
		}
	});
	const checking = $derived(check.kind === 'waiting' || check.kind === 'running');
	const canCheck = $derived(!loadingLevel && !checking && code.trim().length > 0);

	const goalTracker = createGoalTracker({
		ask: (place) =>
			leanEditor?.goalAt(place.line, place.character) ?? Promise.resolve<GoalAtResult | null>(null),
		// The code is the document here, and every change of it is reported.
		version: () => codeVersion,
		onchange: ({ goal, loading }) => {
			goalAt = goal;
			goalLoading = loading;
		},
		delayMs: 120
	});
	// Before the editors hear of the new text, and ask about it
	$effect.pre(() => {
		void code;
		untrack(() => {
			codeVersion++;
			goalTracker.edited();
		});
	});

	function handleCursor(pos: { line: number; character: number }) {
		cursorPos = pos;
		goalTracker.moved(pos);
	}

	function handleEnglishCursor(pos: { line: number; character: number }) {
		const owner = englishProj.owners[pos.line];
		const targetLine = owner?.hybridLine ?? pos.line;
		cursorPos = { line: targetLine, character: 0 };
		goalTracker.moved(cursorPos);
	}

	function handleHoverEnglishLine(viewLine: number | null) {
		if (viewLine === null) {
			hoveredHybridLine = null;
			return;
		}
		hoveredHybridLine = englishProj.owners[viewLine]?.hybridLine ?? null;
	}

	function handleHoverLeanLine(viewLine: number | null) {
		if (viewLine === null) {
			hoveredHybridLine = null;
			return;
		}
		hoveredHybridLine = leanProj.owners[viewLine]?.hybridLine ?? viewLine;
	}

	function checkProof() {
		if (!canCheck || checker.checking) return;
		playSound('click');
		void checker.check(data.level.slug, code);
	}

	onDestroy(() => {
		goalTracker.dispose();
		details.dispose();
		checker.cancel();
	});

	// the code the autosaver last saw, so loading a level's code isn't saved back as an edit
	let lastSeenCode = untrack(() => data.initialCode);
	let autosaver: Autosaver | undefined;
	// autosavers for levels the user already left that still have code to save
	// eslint-disable-next-line svelte/prefer-svelte-reactivity -- nothing on the page shows it
	const leaving = new Set<Autosaver>();
	const allSavers = () => [...(autosaver ? [autosaver] : []), ...leaving];

	function loadedSaveState(lastSavedAt: number | null): SaveState {
		return lastSavedAt ? { kind: 'saved', at: lastSavedAt } : { kind: 'idle' };
	}

	// runs before the editor mounts, including when SvelteKit reuses this page for another slug
	$effect.pre(() => {
		syncClock(data.serverNow);
		code = data.initialCode;
		lockedLines = data.lockedLines;
		hybrid = createUnstructuredDocument(data.initialCode);
		lastSeenCode = data.initialCode;
		saveState = loadedSaveState(data.lastSavedAt);
		status = 'Connecting…';
		leanDiagnostics = [];
		inspection = null;
		inspectedCode = null;
		goalTracker.edited();
		hoveredHybridLine = null;
		checker.cancel();
		showCompletion = false;
		solvedNow = false;
		score = null;
	});

	// starts the level over from its starter code
	function retry() {
		checker.cancel();
		if (code === data.level.starterCode) return leanEditor?.goTo(0, 0);
		// What Lean has said was about the proof that goes away now.
		leanDiagnostics = [];
		inspection = null;
		inspectedCode = null;
		code = data.level.starterCode;
		lockedLines = findLockedLines(code, data.level.lockedLines, code);
		hybrid = createUnstructuredDocument(data.level.starterCode);
		leanEditor?.goTo(0, 0);
	}

	// one autosaver per level. Its save function is bound to this level's id, so when the user
	// switches levels, the old autosaver flushes any waiting edit to the level it came from
	$effect(() => {
		const levelId = data.level.id;
		const saver = createAutosaver({
			save: (nextCode, savedAt, options) => saveLevelCode(levelId, nextCode, savedAt, options),
			onstate: (state) => {
				if (autosaver === saver) saveState = state;
				else if (!saver.hasUnsaved) leaving.delete(saver);
			}
		});
		autosaver = saver;

		return () => {
			if (autosaver === saver) autosaver = undefined;
			// keep it until its code is stored, so a failed save while switching levels still
			// retries and still counts when the tab closes
			leaving.add(saver);
			void saver.dispose().then(() => {
				if (!saver.hasUnsaved) leaving.delete(saver);
			});
		};
	});

	onMount(() => {
		// save right away if the tab is closed, hidden, or reloaded, including levels just left
		const flushAll = () => {
			for (const saver of allSavers()) void saver.flush({ keepalive: true });
		};
		const flushOnHide = () => {
			if (document.visibilityState === 'hidden') flushAll();
		};
		// ask before closing if some code isn't stored yet (e.g. a failed or in-progress save)
		const warnIfUnsaved = (event: BeforeUnloadEvent) => {
			if (allSavers().some((saver) => saver.hasUnsaved)) event.preventDefault();
		};
		document.addEventListener('visibilitychange', flushOnHide);
		window.addEventListener('pagehide', flushAll);
		window.addEventListener('beforeunload', warnIfUnsaved);
		return () => {
			document.removeEventListener('visibilitychange', flushOnHide);
			window.removeEventListener('pagehide', flushAll);
			window.removeEventListener('beforeunload', warnIfUnsaved);
		};
	});

	// every edit updates the hybrid projection and restarts the 500 ms autosave timer
	$effect(() => {
		const current = code;
		untrack(() => {
			if (current === lastSeenCode) return;
			lastSeenCode = current;
			const lp = projectView(hybrid, 'lean');
			const curLines = current.split('\n');
			let pref = 0;
			while (pref < lp.lines.length && pref < curLines.length && lp.lines[pref] === curLines[pref])
				pref++;
			let oEnd = lp.lines.length;
			let nEnd = curLines.length;
			while (oEnd > pref && nEnd > pref && lp.lines[oEnd - 1] === curLines[nEnd - 1]) {
				oEnd--;
				nEnd--;
			}
			const op = mapViewChangeToOp(hybrid, 'lean', lp, {
				fromLine: pref,
				toLineExclusive: oEnd,
				replacementLines: curLines.slice(pref, nEnd),
				fullText: current
			});
			if (op) hybrid = applyBlockOp(hybrid, op);
			// A verdict applies only to the submitted text, including while waiting for Lean.
			checker.cancel();
			autosaver?.schedule(current);
		});
	});
</script>

<svelte:head><title>{data.level.title} · Distill</title></svelte:head>

{#snippet proofHelp()}
	<h2>Build your proof</h2>
	<p>
		Write a Lean proof of the target statement in the editor. Replace any
		<code>sorry</code> placeholders with your own proof steps. Type backslash abbreviations like
		<code>\in</code> or <code>\sub</code> for Unicode symbols, hover wavy underlines for errors, and use
		the Proof context panel to inspect goals in both English and Lean.
	</p>
	<p>When you’re ready, select Check proof in the top right to verify your solution.</p>
{/snippet}

<LevelLayout title={data.level.title} {langMode} help={proofHelp}>
	{#snippet toolbar()}
		<div class="mode-switch" role="group" aria-label="Language view">
			<button type="button" class:active={langMode === 'both'} onclick={() => (langMode = 'both')}>
				Both
			</button>
			<button
				type="button"
				class:active={langMode === 'english'}
				onclick={() => (langMode = 'english')}
			>
				English
			</button>
			<button type="button" class:active={langMode === 'lean'} onclick={() => (langMode = 'lean')}>
				Lean
			</button>
		</div>
		<ProofCheckStatus {check} />
		{#if data.level.type !== 'from-scratch' && data.level.hints.length > 0}
			<button class="button small" type="button">Hints</button>
		{/if}
		<button class="check-proof" type="button" disabled={!canCheck} onclick={checkProof}>
			Check proof
		</button>
	{/snippet}

	{#snippet goal()}
		{#if data.level.type === 'guided' && data.level.targetProof}
			<p>Write Lean whose translation matches this proof:</p>
			<blockquote class="target-proof"><RichText text={data.level.targetProof} /></blockquote>
		{:else}
			<div class="statement"><RichText text={data.level.statement} /></div>
		{/if}
	{/snippet}

	{#snippet brief()}
		{#if completed}
			<div class="completed" role="note">
				<p><span aria-hidden="true">✓</span> You've completed this level.</p>
				{#if data.nextLevelSlug}
					<a href={resolve('/app/levels/[slug]', { slug: data.nextLevelSlug })}>
						Next level <span aria-hidden="true">→</span>
					</a>
				{/if}
			</div>
		{/if}

		<h2>Description</h2>
		<div class="description"><RichText text={data.level.description} /></div>
	{/snippet}

	{#snippet editor()}
		{#key data.level.id}
			<LeanEditor
				bind:this={leanEditor}
				bind:value={code}
				{lockedLines}
				highlightedSpans={highlightedLeanSpans}
				onstatus={(nextStatus) => (status = nextStatus)}
				ondiagnostics={(nextDiags) => {
					leanDiagnostics = nextDiags;
					if (inspection) {
						hybrid = reconcileInspection(hybrid, inspection, nextDiags);
					}
				}}
				oninspection={(nextInspection) => {
					inspection = nextInspection;
					inspectedCode = code;
					if (nextInspection) {
						hybrid = reconcileInspection(hybrid, nextInspection, leanDiagnostics);
						goalTracker.refresh();
					}
				}}
				oncursor={handleCursor}
				onhoverline={handleHoverLeanLine}
			>
				{#snippet titleBar()}
					<SaveStatus {saveState} loading={loadingLevel} />
				{/snippet}
			</LeanEditor>
		{/key}
	{/snippet}

	{#snippet output()}
		<ProofContext
			{goalAt}
			loading={goalLoading}
			{status}
			{langMode}
			notShown={notShownAt(inspection, goalAt?.line ?? 0)}
			heading="Proof context"
			resolveAtom={(kind, leanName, title) =>
				leanEditor?.resolveAtom(kind, leanName, title) ?? Promise.resolve(null)}
			{theoremLevels}
		/>
	{/snippet}

	{#snippet diagnostics()}
		<LeanResults
			{status}
			outcome={inspection?.isDraft && !leanDiagnostics.some((d) => d.severity === 1)
				? 'checking'
				: undefined}
			diagnostics={leanDiagnostics}
			onselect={(line, character) => {
				if (langMode === 'english') langMode = 'both';
				leanEditor?.goTo(line, character);
			}}
		/>
	{/snippet}

	{#snippet translation()}
		<EnglishEditor
			code={englishProj.text}
			{verdict}
			readonly={true}
			{previewMeta}
			{trees}
			onfold={handleFold}
			details={inspectedCode === code && !inspection?.isDraft ? details : undefined}
			highlightedLines={highlightedEnglishLines}
			placeholderText="Your proof will appear here in English as you write Lean."
			oncursor={handleEnglishCursor}
			onhoverline={handleHoverEnglishLine}
		/>
	{/snippet}
</LevelLayout>

<LevelComplete
	bind:open={showCompletion}
	title={data.level.title}
	nextLevelSlug={data.nextLevelSlug}
	onretry={retry}
>
	{#snippet details()}
		{#if score && (score.attempts !== null || score.seconds !== null)}
			<dl class="score">
				{#if score.attempts !== null}
					<div>
						<dt>Attempts</dt>
						<dd>{score.attempts}</dd>
					</div>
				{/if}
				{#if score.seconds !== null}
					<div>
						<dt>Time</dt>
						<dd>{formatDuration(score.seconds)}</dd>
					</div>
				{/if}
			</dl>
		{/if}
	{/snippet}
</LevelComplete>

<style>
	.mode-switch {
		display: inline-flex;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		overflow: hidden;
		background: var(--color-surface-sunken);
	}

	.mode-switch button {
		padding: 5px 10px;
		border: none;
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		font-weight: var(--weight-medium, 500);
		cursor: pointer;
	}

	.mode-switch button + button {
		border-left: 1px solid var(--color-border-subtle);
	}

	.mode-switch button.active {
		background: var(--color-surface);
		color: var(--color-text);
		font-weight: var(--weight-bold);
	}

	.check-proof {
		padding: 0.42rem 0.9rem;
		border: 2px solid var(--color-border, #1b1b1f);
		border-radius: var(--radius, 6px);
		background: var(--color-brand, #1a6db8);
		color: #fff;
		font: inherit;
		font-size: var(--text-sm);
		font-weight: var(--weight-bold, 650);
		cursor: pointer;
		white-space: nowrap;
	}

	.check-proof:not(:disabled):hover {
		filter: brightness(0.92);
	}

	.check-proof:disabled {
		opacity: 0.5;
		cursor: not-allowed;
	}

	.check-proof:focus-visible {
		outline: 2px solid var(--color-brand, #1a6db8);
		outline-offset: 2px;
	}

	.statement,
	.description {
		margin: 1em 0;
		white-space: pre-wrap;
		overflow-wrap: anywhere;
	}

	/* the score in the completion dialog: one tile per stat */
	.score {
		display: flex;
		justify-content: center;
		gap: var(--space-3);
		margin: 0 0 var(--space-5);
	}

	.score div {
		min-width: 6.5rem;
		padding: var(--space-2) var(--space-3);
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface-sunken);
	}

	.score dt {
		color: var(--color-text-muted);
		font-size: var(--text-xs);
		font-weight: var(--weight-bold);
		text-transform: uppercase;
		letter-spacing: 0.06em;
	}

	.score dd {
		margin: 0;
		font-family: var(--font-display);
		font-size: var(--text-2xl);
		line-height: 1.1;
	}

	.completed {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2) var(--space-4);
		margin: 0 0 var(--space-4);
		padding: var(--space-2) var(--space-3);
		border: var(--border-width) solid var(--color-success);
		border-radius: var(--radius);
		background: var(--color-success-soft);
		color: var(--color-text);
		font-size: var(--text-sm);
	}

	.completed p {
		margin: 0;
		font-weight: var(--weight-bold);
	}

	.completed a {
		color: inherit;
		font-weight: var(--weight-bold);
	}

	.target-proof {
		margin: 0 0 var(--space-4);
		padding-left: var(--space-3);
		border-left: 3px solid var(--color-border);
		white-space: pre-wrap;
	}
</style>
