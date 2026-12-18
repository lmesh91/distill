<script lang="ts">
	import { tick } from 'svelte';
	import { SvelteMap, SvelteSet } from 'svelte/reactivity';
	import EnglishComposer, { type ComposerEditTarget } from '$lib/components/EnglishComposer.svelte';
	import MathTextInput from '$lib/components/MathTextInput.svelte';
	import RichText from '$lib/components/RichText.svelte';
	import ProofStepNode, { partsToPlainSource } from '$lib/components/ProofStepNode.svelte';
	import type { ContextHoverRequest } from '$lib/components/ProofContextPopover.svelte';
	import type {
		ApplyEnglishStepResult,
		AtomInfo,
		AtomKind,
		ComposedDeclKind,
		Diagnostic,
		DocumentInspection,
		InteractiveDecl,
		InteractiveStep,
		LineTranslation,
		RpcSpan,
		TextPart,
		VerificationSummary
	} from '$lib/lean/client';
	import { translateDiagnosticForEnglishOnly } from '$lib/lean/results';
	import { parseRichTextParts, sanitizeEnglishOnlyParts } from '$lib/richText/parse';
	import type { TheoremLevelRef } from '$lib/server/levelTheorems';

	let {
		inspection = null,
		fallbackLines = [],
		translationError = false,
		activeLine = null,
		activeGapLine = null,
		selectedStepId = null,
		syncScroll = $bindable(true),
		showSyncScroll = true,
		showContextHover = false,
		editableEnglish = false,
		typewriterBusy = false,
		lastEnglishResult = null,
		permissionDeclId = null,
		heading = 'English proof',
		headingId,
		onhoverSpans,
		onselectStep,
		onselectGapTarget,
		onscrollLine,
		onhoverContext,
		onleaveContext,
		onsubmitEnglishStep,
		onselectCandidate,
		oninsertGap,
		documentRevision = 0,
		calmCanvas = false,
		diagnostics = [],
		code = '',
		oneditStep,
		onrewordStep,
		ondeleteStep,
		oninsertStepBefore,
		oninsertStepAfter,
		onallowHole,
		ondismissPermission,
		oncomposeDecl,
		oneditDecl,
		ondeleteDecl,
		onrenameDecl,
		onfocusDecl,
		onpeekLean,
		resolveAtom,
		expandStep,
		theoremLevels
	}: {
		inspection?: DocumentInspection | null;
		fallbackLines?: LineTranslation[];
		translationError?: boolean;
		activeLine?: number | null;
		activeGapLine?: number | null;
		selectedStepId?: string | null;
		syncScroll?: boolean;
		showSyncScroll?: boolean;
		showContextHover?: boolean;
		editableEnglish?: boolean;
		typewriterBusy?: boolean;
		lastEnglishResult?: ApplyEnglishStepResult | null;
		permissionDeclId?: string | null;
		heading?: string;
		headingId?: string;
		onhoverSpans?: (spans: RpcSpan[]) => void;
		onselectStep?: (step: InteractiveStep, declName: string) => void;
		onselectGapTarget?: (decl: InteractiveDecl, line: number, character: number) => void;
		onscrollLine?: (line: number) => void;
		onhoverContext?: (req: ContextHoverRequest) => void;
		onleaveContext?: () => void;
		onsubmitEnglishStep?: (decl: InteractiveDecl, english: string) => void | Promise<boolean>;
		onselectCandidate?: (decl: InteractiveDecl, english: string, candidateId: string) => void;
		oninsertGap?: (decl: InteractiveDecl) => void;
		documentRevision?: number;
		calmCanvas?: boolean;
		diagnostics?: Diagnostic[];
		code?: string;
		oneditStep?: (step: InteractiveStep, newEnglish: string) => void;
		onrewordStep?: (step: InteractiveStep, declName: string, newEnglish: string) => void;
		ondeleteStep?: (step: InteractiveStep) => void;
		oninsertStepBefore?: (step: InteractiveStep, english: string) => void | Promise<boolean>;
		oninsertStepAfter?: (step: InteractiveStep, english: string) => void | Promise<boolean>;
		onallowHole?: (decl: InteractiveDecl, english: string) => void;
		ondismissPermission?: () => void;
		oncomposeDecl?: (
			kind: ComposedDeclKind,
			name: string,
			statement: string,
			extra: string,
			insertAfterLine?: number | null
		) => Promise<boolean> | boolean;
		oneditDecl?: (
			decl: InteractiveDecl,
			newStatement: string,
			newTitle: string
		) => Promise<boolean> | boolean;
		ondeleteDecl?: (decl: InteractiveDecl) => void;
		onrenameDecl?: (decl: InteractiveDecl, newName: string) => void | Promise<boolean>;
		onfocusDecl?: (decl: InteractiveDecl) => void;
		onpeekLean?: (step: InteractiveStep) => void;
		resolveAtom?: (kind: AtomKind, leanName: string, title: string) => Promise<AtomInfo | null>;
		expandStep?: (declName: string, stepId: string) => Promise<InteractiveStep[]>;
		theoremLevels?: Record<string, TheoremLevelRef>;
	} = $props();

	let scrollContainer = $state<HTMLDivElement>();
	let composerAnchorEl = $state<HTMLDivElement>();
	let collapsedIds = new SvelteSet<string>();
	let expandedDetails = new SvelteMap<string, InteractiveStep[]>();
	let loadingDetails = new SvelteSet<string>();
	let composerOpen = $state(false);
	let composerInsertAfterLine = $state<number | null>(null);
	let composerPositionLabel = $state<string | null>(null);
	let editingDecl = $state<InteractiveDecl | null>(null);
	let renamingDeclId = $state<string | null>(null);
	let renameDraft = $state('');
	let pinnedDeclId = $state<string | null>(null);
	let prevDeclCount = 0;
	let inlineDraftByDecl = new SvelteMap<string, string>();

	const isEnglishOnly = $derived(!showSyncScroll);

	const stepFeedbackMessage = $derived.by(() => {
		if (!lastEnglishResult) return null;
		if (lastEnglishResult.ambiguity) return lastEnglishResult.ambiguity;
		if (lastEnglishResult.permissionPrompt) return lastEnglishResult.permissionPrompt;
		const conflictMsg = lastEnglishResult.conflicts.find(
			(c) => c.message.trim().length > 0
		)?.message;
		if (conflictMsg) return conflictMsg;
		if (lastEnglishResult.intent.elaboration.kind === 'rejected') {
			const diag = lastEnglishResult.intent.elaboration.diagnostics.find(
				(d) => d.trim().length > 0
			);
			if (diag) return diag;
		}
		return null;
	});

	const hasStepFeedback = $derived(
		Boolean(
			lastEnglishResult &&
				(lastEnglishResult.needsPermission ||
					lastEnglishResult.ambiguity ||
					lastEnglishResult.conflicts.length > 0 ||
					lastEnglishResult.intent.elaboration.kind === 'rejected')
		)
	);

	$effect(() => {
		const count = inspection?.declarations.length ?? 0;
		if (count > prevDeclCount && prevDeclCount > 0) {
			pinnedDeclId = null;
		}
		prevDeclCount = count;
	});
	let suppressScrollEmitUntil = 0;

	const PROSE_ROLES = new Set(['Passage', 'Note']);
	const NON_PROOF_ROLES = new Set([
		'Passage',
		'Note',
		'Definition',
		'Structure',
		'Inductive',
		'Axiom',
		'Concept',
		'Notation'
	]);

	function isProseRole(role: string): boolean {
		return PROSE_ROLES.has(role);
	}

	function isProofRole(role: string): boolean {
		return !NON_PROOF_ROLES.has(role);
	}

	function roleToComposedKind(role: string): ComposedDeclKind {
		const low = role.toLowerCase();
		if (low === 'lemma') return 'lemma';
		if (low === 'definition' || low === 'structure' || low === 'inductive') return 'definition';
		if (low === 'concept') return 'concept';
		if (low === 'passage' || low === 'note') return 'note';
		return 'theorem';
	}

	const editingTarget = $derived<ComposerEditTarget | null>(
		editingDecl
			? {
					kind: roleToComposedKind(editingDecl.role),
					name: editingDecl.declName,
					title: '',
					statement: editingDecl.statement ? partsToPlainSource(editingDecl.statement) : ''
				}
			: null
	);

	function scrollComposerIntoView() {
		void tick().then(() => {
			composerAnchorEl?.scrollIntoView({ block: 'nearest', behavior: 'smooth' });
		});
	}

	export function resetViewState() {
		collapsedIds.clear();
		expandedDetails.clear();
		loadingDetails.clear();
		inlineDraftByDecl.clear();
		pinnedDeclId = null;
		renamingDeclId = null;
		editingDecl = null;
		composerOpen = false;
		composerInsertAfterLine = null;
		composerPositionLabel = null;
	}

	export function openComposer(afterLine: number | null = null, label: string | null = null) {
		openInsertComposer(afterLine, label);
	}

	function openInsertComposer(afterLine: number | null, label: string | null) {
		editingDecl = null;
		composerInsertAfterLine = afterLine;
		composerPositionLabel = label;
		composerOpen = true;
		scrollComposerIntoView();
	}

	function openEditComposer(decl: InteractiveDecl) {
		composerInsertAfterLine = null;
		composerPositionLabel = null;
		editingDecl = decl;
		composerOpen = true;
		scrollComposerIntoView();
	}

	function handleDeleteClick(event: MouseEvent, decl: InteractiveDecl) {
		event.stopPropagation();
		if (editingDecl?.id === decl.id) {
			editingDecl = null;
			composerOpen = false;
		} else if (composerOpen && !editingDecl && composerInsertAfterLine === decl.span.endLine) {
			composerOpen = false;
			composerInsertAfterLine = null;
			composerPositionLabel = null;
		}
		ondeleteDecl?.(decl);
	}

	function displayTextParts(parts: TextPart[]): TextPart[] {
		return isEnglishOnly ? sanitizeEnglishOnlyParts(parts) : parts;
	}

	function formatDiagMessage(raw: string): string {
		return isEnglishOnly ? translateDiagnosticForEnglishOnly(raw) : raw;
	}

	const errorDiagnostics = $derived(diagnostics.filter((d) => d.severity === 1));

	function errorsForDecl(decl: InteractiveDecl): Diagnostic[] {
		if (errorDiagnostics.length === 0) return [];
		const direct = errorDiagnostics.filter(
			(d) => d.range.start.line >= decl.span.startLine && d.range.start.line <= decl.span.endLine
		);
		if (direct.length > 0) return direct;
		// If Lean dropped a broken theorem/def next to a Concept card (distill_citation),
		// associate adjacent unclaimed error diagnostics with this card so it never silently
		// degrades into a read-only Concept with no edit path.
		if (decl.role === 'Concept' && code) {
			const decls = inspection?.declarations ?? [];
			const windowStart = Math.max(0, decl.span.startLine - 6);
			const windowEnd = decl.span.endLine + 6;
			const lines = code.split('\n');
			const hasBrokenDeclNearby = lines
				.slice(windowStart, Math.min(lines.length, windowEnd + 1))
				.some((l) => /^\s*(theorem|lemma|def|example)\b/.test(l));
			if (hasBrokenDeclNearby) {
				return errorDiagnostics.filter((d) => {
					const ln = d.range.start.line;
					if (ln < windowStart || ln > windowEnd) return false;
					return !decls.some(
						(other) =>
							other.id !== decl.id && ln >= other.span.startLine && ln <= other.span.endLine
					);
				});
			}
		}
		return [];
	}

	function uniqueErrorMessages(diags: Diagnostic[]): string[] {
		const seen = new Set<string>();
		const out: string[] = [];
		for (const d of diags) {
			const msg = formatDiagMessage(d.message).trim();
			if (!msg || seen.has(msg)) continue;
			seen.add(msg);
			out.push(msg);
			if (out.length >= 2) break;
		}
		return out;
	}

	const composerAtTop = $derived(
		composerOpen && !editingDecl && composerInsertAfterLine === -1
	);
	const composerAtBottom = $derived(
		composerOpen &&
			!editingDecl &&
			(composerInsertAfterLine === null ||
				!inspection?.declarations.some((d) => d.span.endLine === composerInsertAfterLine))
	);

	function startRename(decl: InteractiveDecl) {
		renamingDeclId = decl.id;
		renameDraft = decl.declName;
	}

	function submitRename(decl: InteractiveDecl) {
		const trimmed = renameDraft.trim();
		renamingDeclId = null;
		if (!trimmed || trimmed === decl.declName) return;
		onrenameDecl?.(decl, trimmed);
	}

	/** Which proof declaration currently hosts the English typewriter. */
	const activeProofDeclId = $derived.by(() => {
		if (!editableEnglish || !inspection) return null;
		const proofDecls = inspection.declarations.filter((d) => isProofRole(d.role));
		if (proofDecls.length === 0) return null;
		if (pinnedDeclId && proofDecls.some((d) => d.id === pinnedDeclId)) {
			return pinnedDeclId;
		}
		if (activeLine !== null) {
			const atCursor = proofDecls.find(
				(d) => activeLine >= d.span.startLine && activeLine <= d.span.endLine
			);
			if (atCursor) return atCursor.id;
		}
		const firstPartial = proofDecls.find(
			(d) =>
				d.verification.hasSorry || d.verification.hasGaps || d.verification.status !== 'verified'
		);
		return (firstPartial ?? proofDecls[0]).id;
	});

	// Clear cached expansions when the inspection document changes
	$effect(() => {
		void inspection;
		expandedDetails.clear();
		loadingDetails.clear();
	});

	function collectParentIds(steps: InteractiveStep[], out: string[] = []): string[] {
		for (const step of steps) {
			if (step.children.length > 0) {
				out.push(step.id);
				collectParentIds(step.children, out);
			}
		}
		return out;
	}

	function expandAll() {
		collapsedIds.clear();
	}

	function collapseAll() {
		if (!inspection) return;
		const ids: string[] = [];
		for (const decl of inspection.declarations) {
			collectParentIds(decl.steps, ids);
		}
		collapsedIds.clear();
		for (const id of ids) collapsedIds.add(id);
		expandedDetails.clear();
	}

	function toggleTree(stepId: string) {
		if (collapsedIds.has(stepId)) collapsedIds.delete(stepId);
		else collapsedIds.add(stepId);
	}

	async function toggleDetail(declName: string, stepId: string) {
		if (expandedDetails.has(stepId)) {
			expandedDetails.delete(stepId);
			return;
		}
		if (!expandStep || loadingDetails.has(stepId)) return;
		loadingDetails.add(stepId);
		try {
			const steps = await expandStep(declName, stepId);
			expandedDetails.set(stepId, steps);
		} finally {
			loadingDetails.delete(stepId);
		}
	}

	function verificationBadge(v: VerificationSummary): { label: string; kind: string } {
		if (v.status === 'verified' && v.proofVerified && !v.hasSorry && !v.hasGaps) {
			return { label: 'Verified', kind: 'verified' };
		}
		if (v.hasSorry) {
			return { label: isEnglishOnly ? 'Incomplete' : 'Partial (sorry)', kind: 'partial' };
		}
		if (v.hasGaps || v.status === 'partial') {
			return { label: isEnglishOnly ? 'Incomplete' : 'Partial', kind: 'partial' };
		}
		if (v.status === 'error') {
			return { label: isEnglishOnly ? 'Needs attention' : 'Error', kind: 'error' };
		}
		return { label: 'Unverified', kind: 'unverified' };
	}

	function emitBeforeFirstStep(span: RpcSpan, event: MouseEvent | FocusEvent) {
		if (!showContextHover || !onhoverContext) return;
		const rect = (event.currentTarget as HTMLElement).getBoundingClientRect();
		onhoverContext({
			line: span.startLine,
			character: span.startChar,
			phase: 'before',
			anchorRect: { top: rect.top, bottom: rect.bottom, left: rect.left, right: rect.right }
		});
	}

	/** Scroll the proof view to a 0-based Lean line even when syncScroll is off (e.g. after inserting). */
	export function focusLine(line: number) {
		if (!scrollContainer) return;
		const nodes = Array.from(
			scrollContainer.querySelectorAll<HTMLElement>('[data-lean-start-line]')
		);
		if (nodes.length === 0) return;
		let best: HTMLElement | null = null;
		let bestDist = Infinity;
		for (const node of nodes) {
			const start = Number(node.dataset.leanStartLine);
			const end = Number(node.dataset.leanEndLine ?? start);
			if (Number.isNaN(start)) continue;
			if (line >= start && line <= end) {
				best = node;
				break;
			}
			const dist = Math.abs(start - line);
			if (dist < bestDist) {
				bestDist = dist;
				best = node;
			}
		}
		if (best) {
			suppressScrollEmitUntil = Date.now() + 260;
			best.scrollIntoView({ block: 'nearest', behavior: 'smooth' });
		}
	}

	/** Scroll the proof view to align semantically with a 0-based Lean line number. */
	export function scrollToLeanLine(line: number) {
		if (!syncScroll || !scrollContainer) return;
		const nodes = Array.from(
			scrollContainer.querySelectorAll<HTMLElement>('[data-lean-start-line]')
		);
		if (nodes.length === 0) return;

		let best: HTMLElement | null = null;
		let bestDist = Infinity;
		for (const node of nodes) {
			const start = Number(node.dataset.leanStartLine);
			const end = Number(node.dataset.leanEndLine ?? start);
			if (Number.isNaN(start)) continue;
			if (line >= start && line <= end) {
				best = node;
				break;
			}
			const dist = Math.abs(start - line);
			if (dist < bestDist) {
				bestDist = dist;
				best = node;
			}
		}

		if (best) {
			suppressScrollEmitUntil = Date.now() + 260;
			const containerRect = scrollContainer.getBoundingClientRect();
			const nodeRect = best.getBoundingClientRect();
			const targetTop = scrollContainer.scrollTop + (nodeRect.top - containerRect.top) - 24;
			scrollContainer.scrollTo({ top: Math.max(0, targetTop), behavior: 'auto' });
		}
	}

	function handleScroll() {
		if (!syncScroll || !onscrollLine || !scrollContainer) return;
		if (Date.now() < suppressScrollEmitUntil) return;
		const containerTop = scrollContainer.getBoundingClientRect().top + 16;
		const nodes = scrollContainer.querySelectorAll<HTMLElement>('[data-lean-start-line]');
		for (const node of nodes) {
			const rect = node.getBoundingClientRect();
			if (rect.bottom >= containerTop) {
				const line = Number(node.dataset.leanStartLine);
				if (!Number.isNaN(line)) onscrollLine(line);
				break;
			}
		}
	}
</script>

<div class="proof-view" class:calm-canvas={calmCanvas}>
	{#if !calmCanvas}
	<div class="proof-toolbar">
		{#if heading}
			<h2 id={headingId} class="panel-heading">{heading}</h2>
		{/if}
		<div class="toolbar-right">
			{#if editableEnglish && oncomposeDecl}
				<button
					type="button"
					class="mini-btn accent"
					aria-expanded={composerOpen}
					onclick={() => {
						if (composerOpen) {
							composerOpen = false;
							editingDecl = null;
						} else {
							openInsertComposer(null, null);
						}
					}}
				>
					{composerOpen ? 'Close composer' : '+ Add to document'}
				</button>
			{/if}
			{#if inspection && inspection.declarations.length > 0}
				<div class="toolbar-buttons">
					<button type="button" class="mini-btn" onclick={expandAll}>Expand all</button>
					<button type="button" class="mini-btn" onclick={collapseAll}>Collapse</button>
				</div>
				{#if showSyncScroll}
					<label class="sync-toggle">
						<input type="checkbox" bind:checked={syncScroll} />
						<span>Sync</span>
					</label>
				{/if}
			{/if}
		</div>
	</div>
	{/if}

	{#snippet composerPanel()}
		{#if editableEnglish && oncomposeDecl}
			<div class="composer-anchor" bind:this={composerAnchorEl}>
				<EnglishComposer
					bind:open={composerOpen}
					insertAfterLine={composerInsertAfterLine}
					insertPositionLabel={composerPositionLabel}
					{editingTarget}
					oninsert={oncomposeDecl}
					onupdate={async (newStatement, newTitle) => {
						if (!editingDecl || !oneditDecl) return false;
						return await oneditDecl(editingDecl, newStatement, newTitle);
					}}
					onclose={() => {
						editingDecl = null;
						composerInsertAfterLine = null;
						composerPositionLabel = null;
					}}
				/>
			</div>
		{/if}
	{/snippet}

	<div class="proof-scroll" bind:this={scrollContainer} onscroll={handleScroll}>
		{#if composerAtTop}
			{@render composerPanel()}
		{/if}

		{#if translationError}
			<p class="notice" role="status">
				{isEnglishOnly
					? 'Verification service is currently unavailable.'
					: 'Translation unavailable. Ensure you import Distill as your first line.'}
			</p>
		{/if}

		{#if inspection && inspection.declarations.length > 0}
			{#if editableEnglish && oncomposeDecl}
				<div class="insert-slot">
					<button
						type="button"
						class="insert-here-btn"
						title="Insert a block at the top of the document"
						aria-label="Insert block at top"
						onclick={() => openInsertComposer(-1, 'at top of document')}
					>
						{calmCanvas ? '+' : '+ Insert here'}
					</button>
				</div>
			{/if}

			{#each inspection.declarations as decl (decl.id)}
				{#if isProseRole(decl.role)}
					<div
						class="prose-block"
						class:is-note={decl.role === 'Note'}
						data-decl-id={decl.id}
						data-decl-role={decl.role.toLowerCase()}
						data-lean-start-line={decl.span.startLine}
						data-lean-end-line={decl.span.endLine}
					>
						<div class="prose-body">
							{#if decl.role === 'Note'}
								<span class="note-label">Note.</span>
							{/if}
							{#if decl.statement && decl.statement.length > 0}
								<RichText parts={displayTextParts(decl.statement)} {resolveAtom} {theoremLevels} />
							{/if}
						</div>
						{#if editableEnglish && (oneditDecl || ondeleteDecl)}
							<div class="decl-inline-actions">
								{#if oneditDecl}
									<button
										type="button"
										class="decl-action-btn"
										title="Edit passage"
										aria-label="Edit passage"
										onclick={() => openEditComposer(decl)}
									>
										✎
									</button>
								{/if}
								{#if ondeleteDecl}
									<button
										type="button"
										class="decl-action-btn danger"
										title="Delete passage"
										aria-label="Delete passage"
										onclick={(e) => handleDeleteClick(e, decl)}
									>
										×
									</button>
								{/if}
							</div>
						{/if}
					</div>
				{:else if !isProofRole(decl.role)}
					{@const declErrors = errorsForDecl(decl)}
					{@const declErrMsgs = uniqueErrorMessages(declErrors)}
					<article
						class="decl-block textbook-box role-{decl.role.toLowerCase()}"
						class:has-statement-error={declErrMsgs.length > 0}
						data-lean-start-line={decl.span.startLine}
						data-lean-end-line={decl.span.endLine}
					>
						<header class="decl-header">
							<div class="decl-title">
								<span
									class="decl-role"
									title={isEnglishOnly && decl.declName && !decl.declName.startsWith('_')
										? decl.declName
										: undefined}
								>{decl.role}</span>
								{#if renamingDeclId === decl.id}
									<form
										class="rename-form"
										onsubmit={(e) => {
											e.preventDefault();
											submitRename(decl);
										}}
									>
										<input
											type="text"
											class="rename-input"
											bind:value={renameDraft}
											aria-label={`Rename ${decl.declName}`}
										/>
										<button type="submit" class="mini-btn accent">Save</button>
										<button
											type="button"
											class="mini-btn"
											onclick={() => (renamingDeclId = null)}
										>
											Cancel
										</button>
									</form>
								{:else if !isEnglishOnly && decl.declName && !decl.declName.startsWith('_')}
									<code class="decl-name">{decl.declName}</code>
								{/if}
							</div>
							<div class="decl-header-right">
								{#if editableEnglish}
									{#if oneditDecl}
										<button
											type="button"
											class="decl-action-btn"
											title={`Edit ${decl.role.toLowerCase()}`}
											aria-label={`Edit ${decl.declName || decl.role}`}
											onclick={() => openEditComposer(decl)}
										>
											✎
										</button>
									{/if}
									{#if onrenameDecl && decl.declName && !decl.declName.startsWith('_')}
										<button
											type="button"
											class="mini-btn"
											title={`Rename ${decl.declName}`}
											onclick={() => startRename(decl)}
										>
											Rename
										</button>
									{/if}
									{#if ondeleteDecl}
										<button
											type="button"
											class="decl-action-btn danger"
											title={`Delete ${decl.role.toLowerCase()}`}
											aria-label={`Delete ${decl.declName || decl.role}`}
											onclick={(e) => handleDeleteClick(e, decl)}
										>
											×
										</button>
									{/if}
								{/if}
								{#if declErrMsgs.length > 0}
									<span class="verify-badge verify-error">
										{isEnglishOnly ? 'Needs attention' : 'Error'}
									</span>
								{:else if decl.role === 'Concept'}
									<span class="verify-badge verify-concept">
										{isEnglishOnly ? 'Concept' : 'Distill concept'}
									</span>
								{:else if decl.role === 'Axiom'}
									<span class="verify-badge verify-axiom">Axiom</span>
								{/if}
							</div>
						</header>

						{#if decl.statement && decl.statement.length > 0}
							<div class="decl-statement textbook-statement">
								<RichText parts={displayTextParts(decl.statement)} {resolveAtom} {theoremLevels} />
							</div>
						{/if}

						{#if declErrMsgs.length > 0}
							<div class="decl-error-callout" role="alert">
								<div class="decl-error-copy">
									{#each declErrMsgs as msg, idx (idx)}
										<p>{msg}</p>
									{/each}
								</div>
								{#if editableEnglish && oneditDecl}
									<button
										type="button"
										class="mini-btn accent"
										onclick={() => openEditComposer(decl)}
									>
										Edit statement
									</button>
								{/if}
							</div>
						{/if}

						{#if decl.steps.length > 0}
							<ul class="decl-members">
								{#each decl.steps as member (member.id)}
									<li>
										<RichText parts={displayTextParts(member.text)} {resolveAtom} {theoremLevels} />
									</li>
								{/each}
							</ul>
						{/if}
					</article>
				{:else}
					{@const badge = verificationBadge(decl.verification)}
					{@const firstSpan = decl.steps[0]?.leanSpans[0] ?? null}
					{@const isActiveProof = activeProofDeclId === decl.id}
					{@const proofErrors = uniqueErrorMessages(errorsForDecl(decl))}
					<article
						class="decl-block"
						class:active-proof={editableEnglish && isActiveProof}
						data-lean-start-line={decl.span.startLine}
						data-lean-end-line={decl.span.endLine}
					>
						<header class="decl-header">
							<div class="decl-title">
								<span
									class="decl-role"
									title={isEnglishOnly && decl.declName && !decl.declName.startsWith('_example')
										? decl.declName
										: undefined}
								>{decl.role}</span>
								{#if renamingDeclId === decl.id}
									<form
										class="rename-form"
										onsubmit={(e) => {
											e.preventDefault();
											submitRename(decl);
										}}
									>
										<input
											type="text"
											class="rename-input"
											bind:value={renameDraft}
											aria-label={`Rename ${decl.declName}`}
										/>
										<button type="submit" class="mini-btn accent">Save</button>
										<button
											type="button"
											class="mini-btn"
											onclick={() => (renamingDeclId = null)}
										>
											Cancel
										</button>
									</form>
								{:else if !isEnglishOnly && decl.declName && !decl.declName.startsWith('_example')}
									<code class="decl-name">{decl.declName}</code>
								{/if}
							</div>
							<div class="decl-header-right">
								{#if editableEnglish}
									{#if !isActiveProof}
										<button
											type="button"
											class="mini-btn"
											onclick={() => {
												pinnedDeclId = decl.id;
												onfocusDecl?.(decl);
											}}
										>
											Edit proof
										</button>
									{/if}
									{#if oneditDecl}
										<button
											type="button"
											class="decl-action-btn"
											title={`Edit ${decl.role.toLowerCase()} statement`}
											aria-label={`Edit statement of ${decl.declName || decl.role}`}
											onclick={() => openEditComposer(decl)}
										>
											✎
										</button>
									{/if}
									{#if onrenameDecl && decl.declName && !decl.declName.startsWith('_example')}
										<button
											type="button"
											class="mini-btn"
											title={`Rename ${decl.declName}`}
											onclick={() => startRename(decl)}
										>
											Rename
										</button>
									{/if}
									{#if ondeleteDecl}
										<button
											type="button"
											class="decl-action-btn danger"
											title={`Delete ${decl.role.toLowerCase()}`}
											aria-label={`Delete ${decl.declName || decl.role}`}
											onclick={(e) => handleDeleteClick(e, decl)}
										>
											×
										</button>
									{/if}
								{/if}
								<span class="verify-badge verify-{badge.kind}">{badge.label}</span>
							</div>
						</header>

						{#if decl.statement && decl.statement.length > 0}
							<div class="decl-statement">
								<RichText parts={displayTextParts(decl.statement)} {resolveAtom} {theoremLevels} />
							</div>
						{/if}

						{#if proofErrors.length > 0}
							<div class="decl-error-callout" role="alert">
								<div class="decl-error-copy">
									{#each proofErrors as msg, idx (idx)}
										<p>{msg}</p>
									{/each}
								</div>
								{#if editableEnglish && oneditDecl}
									<button
										type="button"
										class="mini-btn accent"
										onclick={() => openEditComposer(decl)}
									>
										Edit statement
									</button>
								{/if}
							</div>
						{/if}

						{#if decl.steps.length > 0}
							<div class="proof-heading">Proof.</div>
							{#if showContextHover && firstSpan}
								<button
									type="button"
									class="context-divider"
									aria-label={`Inspect initial proof context before line ${firstSpan.startLine + 1}`}
									onmouseenter={(e) => emitBeforeFirstStep(firstSpan, e)}
									onmouseleave={() => onleaveContext?.()}
									onfocus={(e) => emitBeforeFirstStep(firstSpan, e)}
									onblur={() => onleaveContext?.()}
								>
									<span class="divider-line" aria-hidden="true"></span>
									<span class="divider-pill" aria-hidden="true">⊢</span>
									<span class="divider-line" aria-hidden="true"></span>
								</button>
							{/if}
							<ol class="step-root">
								{#each decl.steps as step, i (step.id)}
									<ProofStepNode
										declName={decl.declName}
										{step}
										nextStep={decl.steps[i + 1] ?? null}
										{collapsedIds}
										{expandedDetails}
										{loadingDetails}
										{selectedStepId}
										{activeLine}
										{activeGapLine}
										{showContextHover}
										{editableEnglish}
										hideLineRefs={isEnglishOnly}
										ontoggleTree={toggleTree}
										ontoggleDetail={toggleDetail}
										{onhoverSpans}
										{onselectStep}
										onselectGapTarget={(line, character) => {
											pinnedDeclId = decl.id;
											onselectGapTarget?.(decl, line, character);
										}}
										{onhoverContext}
										{onleaveContext}
										{documentRevision}
										{onpeekLean}
										{oneditStep}
										{onrewordStep}
										{ondeleteStep}
										{oninsertStepBefore}
										{oninsertStepAfter}
										{resolveAtom}
										{theoremLevels}
									/>
								{/each}
							</ol>
						{/if}

						{#if editableEnglish && isActiveProof && onsubmitEnglishStep}
							<div
								class="inline-leaf-author"
								title="Examples: Let x ∈ A · Assume P · We have P by ... · By extensionality · Therefore P"
							>
								<MathTextInput
									bind:value={
										() => inlineDraftByDecl.get(decl.id) ?? '',
										(v) => inlineDraftByDecl.set(decl.id, v)
									}
									disabled={typewriterBusy}
									placeholder="Next step — e.g. Let x ∈ A, Assume P, We have P by ..., By extensionality, Therefore P"
									ariaLabel={`Write next proof step for ${decl.declName}`}
									onsubmit={async (english) => {
										inlineDraftByDecl.set(decl.id, english);
										const ok = await onsubmitEnglishStep(decl, english);
										if (ok) inlineDraftByDecl.set(decl.id, '');
									}}
								/>
							</div>
						{/if}
						{#if editableEnglish && hasStepFeedback && lastEnglishResult && (permissionDeclId ? permissionDeclId === decl.id : isActiveProof)}
							<div class="permission-bar" role="status">
								<p class="permission-msg">
									<RichText
										parts={displayTextParts(
											parseRichTextParts(
												stepFeedbackMessage ??
													'Please choose how to proceed with this step.'
											)
										)}
										{resolveAtom}
										{theoremLevels}
									/>
								</p>
								{#if stepFeedbackMessage && lastEnglishResult.rawError}
									<details class="raw-lean-error">
										<summary>Show raw Lean error</summary>
										<pre class="raw-lean-error-pre"><code>{lastEnglishResult.rawError}</code></pre>
									</details>
								{/if}
								<div class="permission-actions">
									{#each lastEnglishResult.intent.candidates as cand (cand.id)}
										<button
											type="button"
											class="perm-btn"
											disabled={typewriterBusy}
											onclick={() => {
												if (cand.id === 'allow-hole' && onallowHole) {
													onallowHole(decl, lastEnglishResult.intent.surface);
												} else {
													onselectCandidate?.(decl, lastEnglishResult.intent.surface, cand.id);
												}
												inlineDraftByDecl.set(decl.id, '');
											}}
										>
											{cand.label}
										</button>
									{/each}
									{#if lastEnglishResult.intent.candidates.length === 0 && oninsertGap}
										<button
											type="button"
											class="perm-btn"
											disabled={typewriterBusy}
											onclick={() => {
												oninsertGap(decl);
												inlineDraftByDecl.set(decl.id, '');
											}}
										>
											Leave unfinished for now
										</button>
									{/if}
									<button
										type="button"
										class="perm-dismiss"
										onclick={() => ondismissPermission?.()}
									>
										Dismiss
									</button>
								</div>
							</div>
						{/if}
					</article>
				{/if}

				{#if composerOpen && (editingDecl?.id === decl.id || (!editingDecl && composerInsertAfterLine === decl.span.endLine))}
					{@render composerPanel()}
				{/if}

				{#if editableEnglish && oncomposeDecl}
					<div class="insert-slot">
						<button
							type="button"
							class="insert-here-btn"
							onclick={() =>
								openInsertComposer(
									decl.span.endLine,
									decl.declName && !decl.declName.startsWith('_')
										? `after ${decl.declName}`
										: `after ${decl.role.toLowerCase()}`
								)}
						>
							{calmCanvas ? '+' : '+ Insert here'}
						</button>
					</div>
				{/if}
			{/each}
		{:else if fallbackLines.length > 0}
			<ol class="fallback-lines">
				{#each fallbackLines as { line, english }, index (index)}
					<li data-lean-start-line={line} data-lean-end-line={line}>
						{#if !isEnglishOnly}
							<span class="line-number">{line + 1}</span>
						{/if}
						<span class="english">
							<RichText parts={displayTextParts(english)} {resolveAtom} {theoremLevels} />
						</span>
					</li>
				{/each}
			</ol>
		{:else if !translationError}
			<p class="empty">
				{editableEnglish && isEnglishOnly
					? 'Click “+ Add to document” to write a passage, definition, lemma, or theorem.'
					: 'Write a Lean theorem or proof to see its interactive English exposition.'}
			</p>
		{/if}

		{#if composerAtBottom}
			{@render composerPanel()}
		{:else if calmCanvas && editableEnglish && oncomposeDecl}
			<div class="canvas-footer-actions">
				<button
					type="button"
					class="canvas-add-btn"
					onclick={() => openInsertComposer(null, null)}
				>
					+ Add theorem, definition, or passage
				</button>
			</div>
		{/if}
	</div>
</div>

<style>
	.proof-view {
		display: flex;
		flex-direction: column;
		height: 100%;
		min-height: 0;
	}

	.proof-toolbar {
		display: flex;
		flex: none;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		padding: var(--space-2) var(--space-3);
		border-bottom: 1px solid var(--color-border-subtle);
		background: var(--color-surface-sunken);
		font-family: var(--font-body);
		font-size: var(--text-xs);
	}

	.panel-heading {
		margin: 0;
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
		line-height: 1.4;
		white-space: nowrap;
	}

	.toolbar-right {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2);
	}

	.toolbar-buttons {
		display: flex;
		gap: var(--space-1);
	}

	.mini-btn {
		padding: 2px 6px;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface);
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.72rem;
		cursor: pointer;
	}

	.mini-btn:hover {
		color: var(--color-text);
		border-color: var(--color-border);
	}

	.mini-btn.accent {
		border-color: var(--color-brand);
		background: var(--color-brand-soft);
		color: var(--color-brand);
		font-weight: var(--weight-bold);
	}

	.sync-toggle {
		display: inline-flex;
		align-items: center;
		gap: 5px;
		color: var(--color-text-muted);
		cursor: pointer;
		user-select: none;
	}

	.proof-scroll {
		flex: 1 1 auto;
		min-height: 0;
		overflow-y: auto;
		padding: var(--space-3);
	}

	/* Mid-document insert slot */
	.insert-slot {
		display: flex;
		align-items: center;
		justify-content: center;
		height: 14px;
		margin: 2px 0;
		opacity: 0;
		transition: opacity 140ms ease;
	}

	.insert-slot:hover,
	.insert-slot:focus-within {
		opacity: 1;
	}

	.insert-here-btn {
		padding: 0 8px;
		border: 1px dashed var(--color-border);
		border-radius: 999px;
		background: var(--color-surface);
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.68rem;
		line-height: 1.4;
		cursor: pointer;
	}

	.insert-here-btn:hover {
		border-color: var(--color-brand);
		color: var(--color-brand);
		background: var(--color-brand-soft);
	}

	/* Textbook narrative passages & notes */
	.prose-block {
		position: relative;
		display: flex;
		align-items: flex-start;
		justify-content: space-between;
		gap: var(--space-2);
		margin: 0 0 var(--space-2);
		line-height: 1.6;
		color: var(--color-text);
		font-size: var(--text-sm);
	}

	.prose-body {
		flex: 1 1 auto;
		min-width: 0;
	}

	.prose-block.is-note {
		padding: var(--space-2) var(--space-3);
		border-left: 2px solid var(--color-border);
		color: var(--color-text-muted);
		font-size: 0.85rem;
		background: var(--color-surface-sunken);
		border-radius: 0 calc(var(--radius) - 2px) calc(var(--radius) - 2px) 0;
	}

	.note-label {
		font-style: italic;
		font-weight: var(--weight-bold);
		margin-right: 4px;
	}

	.decl-inline-actions {
		flex: none;
		display: inline-flex;
		align-items: center;
		gap: 2px;
		opacity: 0.72;
		transition: opacity 120ms ease;
	}

	.prose-block:hover .decl-inline-actions,
	.prose-block:focus-within .decl-inline-actions {
		opacity: 1;
	}

	.decl-action-btn {
		padding: 1px 5px;
		border: 1px solid transparent;
		border-radius: 3px;
		background: transparent;
		color: var(--color-text-muted);
		font-size: 0.76rem;
		line-height: 1.3;
		cursor: pointer;
	}

	.decl-action-btn:hover {
		border-color: var(--color-border-subtle);
		background: var(--color-surface);
		color: var(--color-text);
	}

	.decl-action-btn.danger:hover {
		color: var(--color-error);
		border-color: var(--color-error);
	}

	.rename-form {
		display: inline-flex;
		align-items: center;
		gap: 4px;
	}

	.rename-input {
		padding: 1px 6px;
		font-size: 0.78rem;
		font-family: var(--font-mono);
		border: 1px solid var(--color-brand);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface);
		color: var(--color-text);
		width: 11rem;
	}

	.decl-block {
		margin-bottom: var(--space-2);
	}

	.decl-block.textbook-box {
		padding: var(--space-2) var(--space-3);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
		background: var(--color-surface);
	}

	.decl-block.role-concept {
		border-left: 3px solid var(--color-brand);
		background: color-mix(in srgb, var(--color-brand-soft) 35%, var(--color-surface));
	}

	.decl-block.role-definition,
	.decl-block.role-structure,
	.decl-block.role-inductive,
	.decl-block.role-notation {
		border-left: 3px solid var(--color-border);
	}

	.decl-block.active-proof {
		padding: var(--space-2);
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius);
	}

	.decl-header {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-1) var(--space-2);
		margin-bottom: var(--space-2);
	}

	.decl-header-right {
		display: flex;
		align-items: center;
		gap: var(--space-1);
	}

	.decl-title {
		display: flex;
		align-items: baseline;
		gap: var(--space-2);
		min-width: 0;
		flex-wrap: wrap;
	}

	.decl-role {
		font-family: var(--font-body);
		font-size: var(--text-sm);
		font-weight: var(--weight-bold);
		color: var(--color-text);
	}

	.decl-name {
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		color: var(--color-text-muted);
		white-space: nowrap;
	}

	.verify-badge {
		flex: none;
		padding: 1px 7px;
		border-radius: 999px;
		font-family: var(--font-body);
		font-size: 0.7rem;
		font-weight: var(--weight-bold);
	}

	.verify-verified {
		background: var(--color-success-soft);
		color: var(--color-success);
	}

	.verify-partial {
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	.verify-error {
		background: var(--color-error-soft);
		color: var(--color-error);
	}

	.verify-unverified,
	.verify-axiom {
		background: var(--color-surface-sunken);
		color: var(--color-text-muted);
	}

	.verify-concept {
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}

	.decl-statement {
		margin-bottom: var(--space-2);
		padding: var(--space-2) var(--space-3);
		border-left: 3px solid var(--color-brand);
		background: var(--color-surface-sunken);
		border-radius: 0 calc(var(--radius) - 2px) calc(var(--radius) - 2px) 0;
	}

	.decl-statement.textbook-statement {
		border-left: none;
		background: transparent;
		padding: 0;
		margin-bottom: var(--space-1);
	}

	.decl-members {
		margin: var(--space-1) 0 0;
		padding-left: 1.25rem;
		font-size: var(--text-sm);
		color: var(--color-text);
	}

	.decl-members li {
		margin-bottom: 3px;
	}

	.proof-heading {
		font-style: italic;
		font-weight: var(--weight-bold);
		color: var(--color-text-muted);
		margin: var(--space-2) 0 var(--space-1);
		font-size: var(--text-sm);
	}

	.context-divider {
		display: flex;
		width: calc(100% - 1.4rem - 6px);
		padding: 0;
		border: none;
		background: transparent;
		align-items: center;
		gap: 6px;
		height: 8px;
		margin: 0 6px 2px 1.4rem;
		opacity: 0;
		cursor: help;
		transition: opacity 140ms ease;
	}

	.context-divider:hover,
	.context-divider:focus-visible {
		opacity: 1;
		outline: none;
	}

	.divider-line {
		flex: 1 1 auto;
		height: 1px;
		background: var(--color-brand);
		opacity: 0.55;
	}

	.divider-pill {
		flex: none;
		padding: 0 5px;
		border-radius: 999px;
		background: var(--color-brand-soft);
		color: var(--color-brand);
		font-family: var(--font-mono);
		font-size: 0.65rem;
		line-height: 1.3;
		font-weight: var(--weight-bold);
	}

	.step-root {
		margin: 0;
		padding: 0;
		list-style: none;
	}

	.fallback-lines {
		margin: 0;
		padding: 0;
		list-style: none;
	}

	.fallback-lines li {
		display: flex;
		gap: var(--space-3);
		margin-bottom: var(--space-2);
	}

	.line-number {
		flex: none;
		min-width: 1.5rem;
		color: var(--color-text-subtle);
		font-family: var(--font-body);
		font-variant-numeric: tabular-nums;
		text-align: right;
	}

	.english {
		min-width: 0;
		overflow-wrap: anywhere;
	}

	.notice,
	.empty {
		margin: var(--space-2) 0;
		color: var(--color-text-subtle);
		font-family: var(--font-body);
		font-size: var(--text-sm);
	}

	.inline-leaf-author {
		margin-top: 4px;
		padding: 2px 6px 2px 26px;
	}

	.permission-bar {
		margin: 6px 6px 2px 26px;
		padding: 8px 10px;
		border-radius: var(--radius-sm);
		border: 1px solid var(--color-border);
		background: var(--color-surface-sunken);
		display: flex;
		flex-direction: column;
		gap: 6px;
		font-size: 0.84rem;
	}

	.permission-msg {
		margin: 0;
		color: var(--color-text);
	}

	.raw-lean-error {
		margin-top: 2px;
		font-size: 0.76rem;
		color: var(--color-text-muted);
	}

	.raw-lean-error > summary {
		cursor: pointer;
		user-select: none;
		color: var(--color-text-muted);
		font-family: var(--font-body);
	}

	.raw-lean-error > summary:hover {
		color: var(--color-text);
	}

	.raw-lean-error-pre {
		margin: 6px 0 0;
		padding: 8px 10px;
		border: 1px solid var(--color-border-subtle);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-surface);
		color: var(--color-text);
		font-family: var(--font-mono);
		font-size: 0.74rem;
		line-height: 1.45;
		white-space: pre-wrap;
		overflow-x: auto;
		max-height: 12rem;
	}

	.permission-actions {
		display: flex;
		flex-wrap: wrap;
		gap: 6px;
	}

	.perm-btn {
		padding: 3px 9px;
		font-size: 0.8rem;
		border: 1px solid var(--color-accent);
		border-radius: var(--radius-sm);
		background: var(--color-surface);
		color: var(--color-accent);
		cursor: pointer;
	}

	.perm-btn:hover {
		background: color-mix(in srgb, var(--color-accent) 10%, var(--color-surface));
	}

	.perm-dismiss {
		padding: 3px 8px;
		font-size: 0.78rem;
		border: 1px solid transparent;
		background: transparent;
		color: var(--color-text-muted);
		cursor: pointer;
	}

	.composer-anchor {
		scroll-margin-top: 12px;
		scroll-margin-bottom: 12px;
	}

	.decl-block.has-statement-error {
		border-left-color: var(--color-error);
	}

	.decl-error-callout {
		display: flex;
		align-items: flex-start;
		justify-content: space-between;
		gap: var(--space-2);
		margin: var(--space-1) 0 var(--space-2);
		padding: var(--space-2) var(--space-3);
		border: 1px solid color-mix(in srgb, var(--color-error) 35%, var(--color-border));
		border-left: 3px solid var(--color-error);
		border-radius: calc(var(--radius) - 2px);
		background: var(--color-error-soft);
		color: var(--color-error);
		font-size: var(--text-xs);
		line-height: 1.45;
	}

	.decl-error-copy {
		flex: 1 1 auto;
		min-width: 0;
	}

	.decl-error-copy p {
		margin: 0;
	}

	.decl-error-copy p + p {
		margin-top: 4px;
	}

	/* Calm Obsidian-style single-document canvas (Write mode in /app/lean) */
	.proof-view.calm-canvas .proof-scroll {
		padding: 2rem clamp(1.25rem, 4vw, 3rem) 5rem;
	}

	.proof-view.calm-canvas .proof-scroll > :global(*) {
		max-width: 48rem;
		margin-left: auto;
		margin-right: auto;
	}

	.proof-view.calm-canvas .prose-block {
		font-family: var(--font-reading);
		font-size: 1.02rem;
		line-height: 1.72;
		margin-bottom: var(--space-4);
	}

	.proof-view.calm-canvas .decl-block {
		margin-bottom: var(--space-4);
		padding: var(--space-3) var(--space-4);
		border: none;
		border-left: 3px solid var(--color-border-subtle);
		border-radius: 0 var(--radius) var(--radius) 0;
		background: transparent;
		font-family: var(--font-reading);
		font-size: 1.02rem;
		line-height: 1.72;
	}

	.proof-view.calm-canvas .decl-block.active-proof {
		border-left-color: var(--color-brand);
		background: color-mix(in srgb, var(--color-surface-sunken) 35%, transparent);
	}

	.proof-view.calm-canvas .decl-block.role-concept {
		border-left-color: var(--color-brand);
		background: color-mix(in srgb, var(--color-brand-soft) 28%, transparent);
	}

	.proof-view.calm-canvas .decl-block.textbook-box {
		border: none;
		border-left: 3px solid var(--color-border-subtle);
		background: color-mix(in srgb, var(--color-surface-sunken) 28%, transparent);
	}

	.proof-view.calm-canvas .decl-header-right :global(.mini-btn),
	.proof-view.calm-canvas .decl-header-right :global(.decl-action-btn) {
		opacity: 0;
		transition: opacity 120ms ease;
	}

	.proof-view.calm-canvas .decl-block:hover .decl-header-right :global(.mini-btn),
	.proof-view.calm-canvas .decl-block:hover .decl-header-right :global(.decl-action-btn),
	.proof-view.calm-canvas .decl-block:focus-within .decl-header-right :global(.mini-btn),
	.proof-view.calm-canvas .decl-block:focus-within .decl-header-right :global(.decl-action-btn) {
		opacity: 1;
	}

	.proof-view.calm-canvas .decl-statement {
		background: transparent;
		border-left: none;
		padding: 0;
		margin-bottom: var(--space-2);
	}

	.proof-view.calm-canvas .insert-slot {
		height: 12px;
		margin: 0 auto;
	}

	.proof-view.calm-canvas .insert-here-btn {
		width: 22px;
		height: 22px;
		padding: 0;
		display: inline-flex;
		align-items: center;
		justify-content: center;
		border: 1px solid var(--color-border-subtle);
		font-size: 0.85rem;
		line-height: 1;
	}

	.canvas-footer-actions {
		margin-top: var(--space-5);
		display: flex;
		justify-content: flex-start;
	}

	.canvas-add-btn {
		padding: 6px 12px;
		border: 1px dashed var(--color-border-subtle);
		border-radius: var(--radius);
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: var(--text-xs);
		cursor: pointer;
		transition: border-color 120ms ease, color 120ms ease, background 120ms ease;
	}

	.canvas-add-btn:hover {
		border-color: var(--color-brand);
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}
</style>
