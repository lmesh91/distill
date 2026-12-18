<script lang="ts">
	import { onMount, type Snippet } from 'svelte';
	import { EditorSelection, EditorState, StateEffect, StateField, Text } from '@codemirror/state';
	import { Decoration, EditorView, drawSelection, keymap, lineNumbers } from '@codemirror/view';
	import { defaultKeymap, history, historyKeymap, indentWithTab } from '@codemirror/commands';
	import { indentUnit } from '@codemirror/language';
	import {
		connectLean,
		type ApplyEnglishStepParams,
		type ApplyEnglishStepResult,
		type AtomInfo,
		type AuthoredOverlay,
		type ComposeDeclParams,
		type ComposeDeclResult,
		type SuggestEnglishResult,
		type AtomKind,
		type Diagnostic,
		type DocumentInspection,
		type GoalAtResult,
		type InteractiveStep,
		type LineTranslation,
		type RpcSpan
	} from '$lib/lean/client';
	import { leanDiagnostics, setDiagnostics } from '$lib/lean/diagnostics';
	import { lean } from '$lib/lean/language';
	import {
		leanSemanticHighlight,
		setHighlightedSpans,
		setSemanticTokens
	} from '$lib/lean/semanticHighlight';
	import { leanUnicode } from '$lib/lean/unicode';
	import type { ContextHoverRequest } from '$lib/components/ProofContextPopover.svelte';
	import { changeKeepsLines, nearestFreeLine } from '$lib/levels/lockedLines';

	let {
		value = $bindable(''),
		onstatus,
		ondiagnostics,
		ontranslation,
		oninspection,
		oncursor,
		onscrollline,
		onhoverContext,
		onleaveContext,
		onuseredit,
		showContextHover = false,
		highlightedSpans = [],
		lockedLines = [],
		authoredOverlays = [],
		titleBar
	}: {
		value?: string;
		/** 1-based lines of `value` the user can't edit, tracked as lines are added around them */
		lockedLines?: number[];
		/** Spans highlighted from the English proof view (hover/selection). */
		highlightedSpans?: RpcSpan[];
		/** Optional English-authored step overlays forwarded to `Distill.inspect` and `Distill.expandStep`. */
		authoredOverlays?: AuthoredOverlay[];
		// shown on the right of the editor's title bar, e.g. the save status
		titleBar?: Snippet;
		onstatus?: (status: string) => void;
		ondiagnostics?: (diagnostics: Diagnostic[]) => void;
		ontranslation?: (lines: LineTranslation[] | null) => void;
		oninspection?: (inspection: DocumentInspection | null, version: number) => void;
		oncursor?: (pos: { line: number; character: number }) => void;
		onscrollline?: (line: number) => void;
		onhoverContext?: (req: ContextHoverRequest) => void;
		onleaveContext?: () => void;
		onuseredit?: (
			ranges: Array<{ startLine: number; endLine: number; newLineCount: number }>
		) => void;
		showContextHover?: boolean;
	} = $props();

	const id = $props.id();
	let container: HTMLDivElement;
	let editor: EditorView | undefined;
	let runtime: ReturnType<typeof connectLean> | undefined;
	let localStatus = $state('Connecting…');
	let localDiagnostics = $state<Diagnostic[]>([]);
	let diagJumpIndex = 0;
	let suppressScrollEmitUntil = 0;
	let applyingExternalValue = false;
	let hoverBoundary = $state<{ top: number; line: number } | null>(null);
	let lastHoveredLine = -1;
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
	let proofStateLines = new Set<number>();

	function collectStepLines(steps: InteractiveStep[], out: Set<number>) {
		for (const step of steps) {
			for (const sp of step.leanSpans) {
				for (let ln = sp.startLine; ln <= sp.endLine; ln++) {
					out.add(ln);
				}
			}
			if (step.children.length > 0) collectStepLines(step.children, out);
		}
	}

	function updateProofStateLines(insp: DocumentInspection | null) {
		const next = new Set<number>();
		if (insp) {
			for (const decl of insp.declarations) {
				if (NON_PROOF_ROLES.has(decl.role)) continue;
				collectStepLines(decl.steps, next);
			}
		}
		proofStateLines = next;
	}

	function clearHoverBoundary(notify = true) {
		if (hoverBoundary !== null || lastHoveredLine !== -1) {
			hoverBoundary = null;
			lastHoveredLine = -1;
			if (notify) onleaveContext?.();
		}
	}

	const errorCount = $derived(localDiagnostics.filter((d) => d.severity === 1).length);
	const warningCount = $derived(localDiagnostics.filter((d) => d.severity === 2).length);

	function lineStarts(doc: Text, lines: number[]) {
		return lines.filter((line) => line <= doc.lines).map((line) => doc.line(line).from);
	}

	const setLocked = StateEffect.define<number[]>();
	// Start offsets of locked lines; a line inserted directly before one pushes it down.
	const locked = StateField.define<number[]>({
		create: (state) => lineStarts(state.doc, lockedLines),
		update(starts, tr) {
			for (const effect of tr.effects) if (effect.is(setLocked)) return effect.value;
			return tr.docChanged ? starts.map((start) => tr.changes.mapPos(start, 1)) : starts;
		},
		provide: (field) =>
			EditorView.decorations.compute([field], (state) =>
				Decoration.set(
					state.field(field).map((start) => lockedLine.range(start)),
					true
				)
			)
	});
	const lockedLine = Decoration.line({ class: 'cm-locked-line' });
	const keepLocked = EditorState.changeFilter.of((tr) => {
		const ranges = tr.startState.field(locked).map((start) => tr.startState.doc.lineAt(start));
		const doc = tr.startState.doc.toString();
		let allowed = true;
		tr.changes.iterChanges((from, to, _fromB, _toB, inserted) => {
			allowed &&= changeKeepsLines({ from, to, inserted: inserted.toString() }, ranges, doc);
		});
		return allowed;
	});
	// Text in locked lines can still be selected for copying, but an empty caret can't rest there.
	const skipLocked = EditorState.transactionFilter.of((tr) => {
		if (!tr.selection) return tr;
		const doc = tr.newDoc;
		const lines = new Set(
			tr.startState.field(locked).map((start) => doc.lineAt(tr.changes.mapPos(start, 1)).number)
		);
		if (lines.size === 0) return tr;
		const previous = tr.startState.selection.map(tr.changes);
		let moved = false;
		const ranges = tr.selection.ranges.map((range, index) => {
			if (!range.empty) return range;
			const from = previous.ranges[index]?.head ?? range.head;
			const target = nearestFreeLine(
				doc.lineAt(range.head).number,
				range.head >= from ? 1 : -1,
				doc.lines,
				lines
			);
			if (!target || target.line === doc.lineAt(range.head).number) return range;
			moved = true;
			const line = doc.line(target.line);
			return EditorSelection.cursor(target.atEnd ? line.to : line.from);
		});
		if (!moved) return tr;
		return [
			tr,
			{ selection: EditorSelection.create(ranges, tr.selection.mainIndex), sequential: true }
		];
	});

	function emitCursor(state: EditorState) {
		if (!oncursor) return;
		const head = state.selection.main.head;
		const lineObj = state.doc.lineAt(head);
		oncursor({ line: lineObj.number - 1, character: head - lineObj.from });
	}

	function jumpToNextDiagnostic() {
		const sorted = [...localDiagnostics].sort(
			(a, b) => a.severity - b.severity || a.range.start.line - b.range.start.line
		);
		if (sorted.length === 0) return;
		const diag = sorted[diagJumpIndex % sorted.length];
		diagJumpIndex = (diagJumpIndex + 1) % sorted.length;
		goTo(diag.range.start.line, diag.range.start.character);
	}

	onMount(() => {
		const client = connectLean(
			new WebSocket(`${location.protocol === 'https:' ? 'wss' : 'ws'}://${location.host}/lean`),
			value,
			{
				onstatus: (status) => {
					localStatus = status;
					onstatus?.(status);
				},
				ondiagnostics: (diagnostics) => {
					localDiagnostics = diagnostics;
					ondiagnostics?.(diagnostics);
					if (editor) {
						editor.dispatch({ effects: setDiagnostics.of(diagnostics) });
					}
				},
				ontranslation: ontranslation && ((lines) => ontranslation?.(lines)),
				oninspection:
					oninspection || showContextHover
						? (inspection, version) => {
								updateProofStateLines(inspection);
								oninspection?.(inspection, version);
								if (editor) {
									editor.dispatch({
										effects: setSemanticTokens.of(inspection?.semanticTokens ?? [])
									});
								}
							}
						: undefined
			}
		);
		runtime = client;
		if (authoredOverlays.length > 0) {
			client.setAuthoredOverlays(authoredOverlays);
		}

		const doc = Text.of(value.split('\n'));
		const start = nearestFreeLine(1, 1, doc.lines, new Set(lockedLines));
		editor = new EditorView({
			parent: container,
			doc,
			selection: { anchor: start ? doc.line(start.line).from : 0 },
			extensions: [
				lineNumbers(),
				// syntax colors (#69), from the --color-code-* tokens so they follow the theme
				lean(),
				leanUnicode(),
				leanDiagnostics(),
				leanSemanticHighlight(),
				locked,
				keepLocked,
				skipLocked,
				history(),
				drawSelection(),
				EditorState.tabSize.of(2),
				indentUnit.of('  '),
				keymap.of([...defaultKeymap, ...historyKeymap, indentWithTab]),
				EditorView.contentAttributes.of({
					'aria-labelledby': `${id}-title`,
					'aria-describedby': `${id}-help`,
					'aria-multiline': 'true',
					spellcheck: 'false',
					autocapitalize: 'off',
					autocorrect: 'off'
				}),
				EditorView.updateListener.of((update) => {
					if (update.docChanged) {
						clearHoverBoundary();
						proofStateLines = new Set();
						value = update.state.doc.toString();
						client.update(value);
						if (!applyingExternalValue && onuseredit) {
							const ranges: Array<{ startLine: number; endLine: number; newLineCount: number }> = [];
							update.changes.iterChanges((fromA, toA, fromB, toB) => {
								const startLine = update.startState.doc.lineAt(fromA).number - 1;
								const endLine = update.startState.doc.lineAt(toA).number - 1;
								const newStartLine = update.state.doc.lineAt(fromB).number - 1;
								const newEndLine = update.state.doc.lineAt(toB).number - 1;
								ranges.push({
									startLine,
									endLine,
									newLineCount: Math.max(1, newEndLine - newStartLine + 1)
								});
							});
							if (ranges.length > 0) onuseredit(ranges);
						}
					}
					if (update.selectionSet || update.docChanged) {
						emitCursor(update.state);
					}
				}),
				EditorView.domEventHandlers({
					keydown() {
						clearHoverBoundary();
						return false;
					},
					mouseleave() {
						clearHoverBoundary();
						return false;
					},
					mousemove(event, view) {
						if (!showContextHover || !onhoverContext || event.buttons !== 0) {
							clearHoverBoundary();
							return false;
						}
						const target = event.target as HTMLElement | null;
						if (target?.closest('.cm-gutters') || target?.closest('.cm-tooltip')) {
							clearHoverBoundary();
							return false;
						}
						const pos = view.posAtCoords({ x: event.clientX, y: event.clientY });
						if (pos === null) {
							clearHoverBoundary();
							return false;
						}
						// Use view.documentTop so block.top/bottom match actual viewport seams between lines
						// (accounting for .cm-content padding and scroll offset).
						const block = view.lineBlockAt(pos);
						const docTop = view.documentTop;
						const blockTop = docTop + block.top;
						const blockBottom = docTop + block.bottom;
						const scrollerRect = view.scrollDOM.getBoundingClientRect();
						const containerRect = container.getBoundingClientRect();
						const distTop = Math.abs(event.clientY - blockTop);
						const distBottom = Math.abs(blockBottom - event.clientY);
						const BAND = 6;
						if (distBottom > BAND && distTop > BAND) {
							clearHoverBoundary();
							return false;
						}
						const curLine = view.state.doc.lineAt(block.from);
						let targetLine = curLine;
						let boundaryViewportY = blockBottom;
						if (distTop < distBottom) {
							if (curLine.number <= 1) {
								clearHoverBoundary();
								return false;
							}
							targetLine = view.state.doc.line(curLine.number - 1);
							boundaryViewportY = blockTop;
						}
						if (boundaryViewportY < scrollerRect.top || boundaryViewportY > scrollerRect.bottom) {
							clearHoverBoundary();
							return false;
						}
						const targetZeroLine = targetLine.number - 1;
						const trimmed = targetLine.text.trim();
						if (
							trimmed.length === 0 ||
							trimmed.startsWith('import ') ||
							trimmed.startsWith('open ') ||
							trimmed.startsWith('--') ||
							trimmed.startsWith('/-') ||
							trimmed.endsWith('-/') ||
							(/^(theorem|lemma|example)\b/.test(trimmed) && !/:=\s*by\b/.test(trimmed)) ||
							!proofStateLines.has(targetZeroLine)
						) {
							clearHoverBoundary();
							return false;
						}
						const topInContainer = boundaryViewportY - containerRect.top;
						hoverBoundary = { top: topInContainer, line: targetLine.number - 1 };
						if (lastHoveredLine !== targetLine.number - 1) {
							lastHoveredLine = targetLine.number - 1;
							onhoverContext({
								line: targetLine.number - 1,
								character: targetLine.length,
								phase: 'after',
								anchorRect: {
									top: boundaryViewportY - 2,
									bottom: boundaryViewportY + 2,
									left: scrollerRect.left + 44,
									right: scrollerRect.right - 12
								}
							});
						}
						return false;
					}
				}),
				EditorView.theme({
					// colors and fonts come from the design system (src/lib/styles/tokens.css)
					'&': {
						height: '100%',
						color: 'var(--color-text)',
						backgroundColor: 'var(--color-surface)'
					},
					'&.cm-focused': { outline: 'none' },
					'.cm-scroller': {
						overflow: 'auto',
						fontFamily: 'var(--font-mono)',
						fontSize: 'var(--text-code)',
						lineHeight: 'var(--leading-code)'
					},
					'.cm-content': { padding: '12px 0' },
					'.cm-line': { padding: '0 14px' },
					'.cm-gutters': {
						backgroundColor: 'var(--color-surface-sunken)',
						color: 'var(--color-text-subtle)',
						borderRight: '1px solid var(--color-border-subtle)'
					},
					'.cm-lineNumbers .cm-gutterElement': { minWidth: '36px', padding: '0 10px' },
					'.cm-cursor': { borderLeftColor: 'var(--color-ink)' },
					'.cm-locked-line': {
						backgroundColor: 'var(--color-surface-sunken)',
						color: 'var(--color-text-subtle)',
						cursor: 'not-allowed'
					},
					'.cm-tooltip': {
						border: '1px solid var(--color-border-subtle)',
						backgroundColor: 'var(--color-surface)',
						color: 'var(--color-text)'
					}
				})
			]
		});

		const scroller = editor.scrollDOM;
		const onScroll = () => {
			clearHoverBoundary();
			if (!editor || !onscrollline || Date.now() < suppressScrollEmitUntil) return;
			const block = editor.lineBlockAtHeight(scroller.scrollTop + 12);
			const lineNum = editor.state.doc.lineAt(block.from).number - 1;
			onscrollline(lineNum);
		};
		scroller.addEventListener('scroll', onScroll, { passive: true });
		emitCursor(editor.state);

		return () => {
			scroller.removeEventListener('scroll', onScroll);
			editor?.destroy();
			editor = undefined;
			runtime = undefined;
			client.dispose();
		};
	});

	/**
	 * moves the cursor to a 0-based Lean position, scrolls it into view and focuses the editor
	 */
	export function goTo(line: number, character = 0) {
		if (!editor) return;
		const doc = editor.state.doc;
		const target = doc.line(Math.min(Math.max(line + 1, 1), doc.lines));
		const pos = target.from + Math.min(Math.max(character, 0), target.length);
		suppressScrollEmitUntil = Date.now() + 260;
		editor.dispatch({ selection: { anchor: pos }, scrollIntoView: true });
		editor.focus();
	}

	/** Scrolls the editor viewport to a 0-based Lean line without stealing focus or echoing scroll. */
	export function scrollToLine(line: number) {
		if (!editor) return;
		const doc = editor.state.doc;
		const clamped = Math.min(Math.max(line + 1, 1), doc.lines);
		const pos = doc.line(clamped).from;
		suppressScrollEmitUntil = Date.now() + 260;
		editor.dispatch({
			effects: EditorView.scrollIntoView(pos, { y: 'start', yMargin: 24 })
		});
	}

	export function goalAt(line: number, character: number): Promise<GoalAtResult | null> {
		return runtime ? runtime.goalAt(line, character) : Promise.resolve(null);
	}

	export function resolveAtom(
		kind: AtomKind,
		leanName: string,
		title: string
	): Promise<AtomInfo | null> {
		return runtime ? runtime.resolveAtom(kind, leanName, title) : Promise.resolve(null);
	}

	export function expandStep(decl: string, stepId: string): Promise<InteractiveStep[]> {
		return runtime ? runtime.expandStep(decl, stepId) : Promise.resolve([]);
	}

	export function applyEnglishStep(
		params: ApplyEnglishStepParams
	): Promise<ApplyEnglishStepResult | null> {
		return runtime ? runtime.applyEnglishStep(params) : Promise.resolve(null);
	}

	export function suggestEnglishSteps(
		line: number,
		character = 0,
		prefixFilter = ''
	): Promise<SuggestEnglishResult | null> {
		return runtime
			? runtime.suggestEnglishSteps(line, character, prefixFilter)
			: Promise.resolve(null);
	}

	export function isConnected(): boolean {
		return runtime ? runtime.isConnected() : false;
	}

	export function composeEnglishDecl(params: ComposeDeclParams): Promise<ComposeDeclResult | null> {
		return runtime ? runtime.composeEnglishDecl(params) : Promise.resolve(null);
	}

	// parent-driven updates use the same Lean session
	$effect(() => {
		const nextValue = value;
		const nextLocked = lockedLines;
		if (editor && nextValue !== editor.state.doc.toString()) {
			proofStateLines = new Set();
			clearHoverBoundary(false);
			applyingExternalValue = true;
			try {
				editor.dispatch({
					changes: { from: 0, to: editor.state.doc.length, insert: nextValue },
					effects: setLocked.of(lineStarts(Text.of(nextValue.split('\n')), nextLocked)),
					filter: false
				});
			} finally {
				applyingExternalValue = false;
			}
		}
	});

	$effect(() => {
		if (!showContextHover) clearHoverBoundary(false);
	});

	// sync authored English overlays into the live Lean RPC client
	$effect(() => {
		const overlays = authoredOverlays;
		runtime?.setAuthoredOverlays(overlays);
	});

	// sync bidirectional highlighted spans from ProofView into CodeMirror
	$effect(() => {
		const spans = highlightedSpans;
		if (editor) {
			editor.dispatch({ effects: setHighlightedSpans.of(spans) });
		}
	});
</script>

<section class="lean-editor" aria-labelledby={`${id}-title`}>
	<div class="title-bar">
		<div class="title-left">
			<h2 id={`${id}-title`}>Lean editor</h2>
			{#if errorCount > 0 || warningCount > 0}
				<button
					type="button"
					class="diag-pill"
					class:has-error={errorCount > 0}
					title="Click to jump to next diagnostic (hover squiggles for details)"
					onclick={jumpToNextDiagnostic}
				>
					{#if errorCount > 0}
						{errorCount} {errorCount === 1 ? 'error' : 'errors'}
					{/if}
					{#if errorCount > 0 && warningCount > 0}·{/if}
					{#if warningCount > 0}
						{warningCount} {warningCount === 1 ? 'warning' : 'warnings'}
					{/if}
				</button>
			{:else if localStatus === 'Done'}
				<span class="status-pill ok" title="Lean checked with no errors">✓ Ready</span>
			{:else}
				<span class="status-pill">{localStatus}</span>
			{/if}
		</div>
		<div class="title-right">
			{@render titleBar?.()}
		</div>
	</div>
	<div class="editor-container" bind:this={container}>
		{#if showContextHover && hoverBoundary}
			<div class="line-context-hairline" style:top={`${hoverBoundary.top}px`} aria-hidden="true">
				<span class="hairline-bar"></span>
				<span class="hairline-pill">⊢</span>
			</div>
		{/if}
	</div>
	<p class="keyboard-help" id={`${id}-help`}>
		Tab indents; Shift+Tab outdents. Type backslash abbreviations like \alpha or \in for Unicode
		symbols. Hover wavy underlines for Lean diagnostics. Press Escape then Tab to leave the editor.
	</p>
</section>

<style>
	.lean-editor {
		display: flex;
		flex: 1 1 auto;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		overflow: hidden;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
	}

	.lean-editor:focus-within {
		outline: 2px solid var(--color-focus);
		outline-offset: 2px;
	}

	.title-bar {
		display: flex;
		flex: none;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-3);
		min-width: 0;
		padding: var(--space-2) var(--space-3);
		border-bottom: var(--border-width) solid var(--color-border);
		background: var(--color-surface-sunken);
	}

	.title-left,
	.title-right {
		display: flex;
		align-items: center;
		gap: var(--space-2);
		min-width: 0;
	}

	h2 {
		flex: none;
		margin: 0;
		white-space: nowrap;
		font: var(--weight-bold) var(--text-sm) / 1.4 var(--font-body);
	}

	.diag-pill,
	.status-pill {
		flex: none;
		padding: 1px 7px;
		border-radius: 999px;
		font-family: var(--font-body);
		font-size: 0.72rem;
		font-weight: var(--weight-bold);
		white-space: nowrap;
	}

	.diag-pill {
		border: 1px solid var(--color-warning);
		background: var(--color-warning-soft);
		color: var(--color-warning);
		cursor: pointer;
	}

	.diag-pill.has-error {
		border-color: var(--color-error);
		background: var(--color-error-soft);
		color: var(--color-error);
	}

	.status-pill {
		color: var(--color-text-muted);
	}

	.status-pill.ok {
		color: var(--color-success);
	}

	/* cursor and selection colors from the design system; these win over the CodeMirror theme */
	.lean-editor :global(.cm-cursor) {
		border-left: 2px solid var(--color-ink);
	}

	.lean-editor :global(.cm-activeLineGutter) {
		color: var(--color-ink);
	}

	.lean-editor :global(.cm-focused .cm-selectionBackground),
	.lean-editor :global(.cm-selectionBackground) {
		background-color: var(--color-brand-soft);
	}

	/* VS Code-style wavy squiggles for inline Lean diagnostics */
	.lean-editor :global(.cm-lean-squiggle) {
		text-decoration-line: underline;
		text-decoration-style: wavy;
		text-underline-offset: 2px;
		text-decoration-thickness: 1.5px;
	}

	.lean-editor :global(.cm-lean-squiggle-error) {
		text-decoration-color: var(--color-error);
	}

	.lean-editor :global(.cm-lean-squiggle-warning) {
		text-decoration-color: var(--color-warning);
	}

	.lean-editor :global(.cm-lean-squiggle-info) {
		text-decoration-color: var(--color-brand);
	}

	/* Bidirectional span highlights & non-tactic semantic tokens */
	.lean-editor :global(.cm-linked-span) {
		background-color: var(--color-brand-soft);
		border-radius: 2px;
	}

	.lean-editor :global(.cm-linked-line) {
		background-color: var(--color-brand-soft);
	}

	.lean-editor :global(.cm-sem-sorry) {
		color: var(--color-warning);
		font-weight: var(--weight-bold);
	}

	/* Diagnostic hover tooltip (mounted on document.body via fixed tooltips) */
	:global(.cm-tooltip.cm-tooltip-hover) {
		z-index: 120;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		box-shadow: var(--shadow-popover, 0 8px 24px rgba(0, 0, 0, 0.18));
		max-width: min(460px, calc(100vw - 24px));
		overflow: hidden;
	}

	:global(.cm-lean-diag-tooltip) {
		display: flex;
		flex-direction: column;
		gap: var(--space-2);
		padding: var(--space-2) var(--space-3);
		font-family: var(--font-body);
		font-size: var(--text-xs);
	}

	:global(.cm-lean-diag-row) {
		border-left: 3px solid var(--color-neutral);
		padding-left: var(--space-2);
	}

	:global(.cm-lean-diag-row.cm-lean-diag-error) {
		border-left-color: var(--color-error);
	}

	:global(.cm-lean-diag-row.cm-lean-diag-warning) {
		border-left-color: var(--color-warning);
	}

	:global(.cm-lean-diag-row.cm-lean-diag-info) {
		border-left-color: var(--color-brand);
	}

	:global(.cm-lean-diag-header) {
		display: flex;
		align-items: center;
		gap: var(--space-2);
		margin-bottom: 4px;
		font-weight: var(--weight-bold);
	}

	:global(.cm-lean-diag-badge) {
		padding: 1px 6px;
		border-radius: 999px;
		font-size: 0.68rem;
		text-transform: uppercase;
		letter-spacing: 0.04em;
		background: var(--color-surface-sunken);
	}

	:global(.cm-lean-diag-error .cm-lean-diag-badge) {
		background: var(--color-error-soft);
		color: var(--color-error);
	}

	:global(.cm-lean-diag-warning .cm-lean-diag-badge) {
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	:global(.cm-lean-diag-loc) {
		color: var(--color-text-muted);
		font-weight: normal;
	}

	:global(.cm-lean-diag-msg) {
		margin: 0;
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		line-height: 1.45;
		white-space: pre-wrap;
		overflow-wrap: anywhere;
		max-height: 14rem;
		overflow-y: auto;
	}

	/* Backslash Unicode completion tooltip (mounted on document.body via fixed tooltips) */
	:global(.cm-tooltip:has(> .cm-lean-unicode-tooltip)) {
		z-index: 125;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		box-shadow: var(--shadow-popover, 0 8px 24px rgba(0, 0, 0, 0.18));
		overflow: hidden;
	}

	:global(.cm-lean-unicode-tooltip) {
		display: flex;
		flex-wrap: wrap;
		gap: 4px;
		padding: 4px;
		font-family: var(--font-mono);
		font-size: var(--text-xs);
	}

	:global(.cm-lean-unicode-item) {
		display: inline-flex;
		align-items: baseline;
		gap: 0.45ch;
		padding: 3px 8px;
		border: 1px solid transparent;
		border-radius: calc(var(--radius) - 2px);
		background: transparent;
		color: var(--color-text);
		font-family: var(--font-mono);
		font-size: var(--text-xs);
		line-height: 1.4;
		cursor: pointer;
		white-space: pre;
	}

	:global(.cm-lean-unicode-item:hover),
	:global(.cm-lean-unicode-item:focus-visible) {
		background: var(--color-surface-sunken);
		border-color: var(--color-border-subtle);
		outline: none;
	}

	:global(.cm-lean-unicode-item.exact) {
		background: var(--color-brand-soft);
		border-color: var(--color-brand);
	}

	:global(.cm-lean-unicode-sym) {
		font-family: var(--font-mono);
		font-size: var(--text-code);
		line-height: 1.1;
		color: var(--color-text);
	}

	:global(.cm-lean-unicode-key) {
		font-family: var(--font-mono);
		color: var(--color-text-muted);
	}

	.editor-container {
		position: relative;
		flex: 1 1 var(--lean-editor-height, 400px);
		min-height: 0;
	}

	.line-context-hairline {
		position: absolute;
		left: 44px;
		right: 10px;
		transform: translateY(-50%);
		display: flex;
		align-items: center;
		gap: 4px;
		pointer-events: none;
		z-index: 10;
	}

	.hairline-bar {
		flex: 1 1 auto;
		height: 1.5px;
		background: var(--color-brand);
		opacity: 0.65;
	}

	.hairline-pill {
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

	.keyboard-help {
		position: absolute;
		width: 1px;
		height: 1px;
		padding: 0;
		overflow: hidden;
		clip-path: inset(50%);
		white-space: nowrap;
	}
</style>
