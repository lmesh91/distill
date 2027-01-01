<script lang="ts">
	import { isUnfinished } from '$lib/lean/messages';
	import '$lib/styles/editorDiagnostics.css';
	import { onMount, type Snippet } from 'svelte';
	import {
		EditorSelection,
		EditorState,
		Prec,
		StateEffect,
		StateField,
		Text
	} from '@codemirror/state';
	import { Decoration, EditorView, drawSelection, keymap, lineNumbers } from '@codemirror/view';
	import { changeTo, viewChangeOf } from '$lib/editor/viewText';
	import type { ViewChange } from '$lib/document/hybridDocument';
	import type { Disagreements } from '$lib/document/verification';
	import { defaultKeymap, history, historyKeymap, indentWithTab } from '@codemirror/commands';
	import { leanIndent } from '$lib/editor/leanIndent';
	import { indentUnit } from '@codemirror/language';
	import {
		connectLean,
		type AtomInfo,
		type AtomKind,
		type Suggestion,
		type Diagnostic,
		type DocumentInspection,
		type GoalAtResult,
		type InteractiveStep,
		type ConvertStepResult,
		type LeanViewStatus,
		type LineTranslation,
		type RpcSpan,
		type SemanticToken
	} from '$lib/lean/client';
	import { STOPPED } from '$lib/document/leanStatus';
	import { leanDiagnostics, setDiagnostics } from '$lib/lean/diagnostics';
	import { lean } from '$lib/lean/language';
	import {
		leanSemanticHighlight,
		setHighlightedSpans,
		setSemanticTokens
	} from '$lib/lean/semanticHighlight';
	import { leanUnicode } from '$lib/lean/unicode';
	import { livePreviewCompartment, livePreviewExtension } from '$lib/editor/livePreview';
	import { changeKeepsLines, nearestFreeLine } from '$lib/levels/lockedLines';
	import { getPlatform } from '$lib/platform/platform';

	let {
		value = $bindable(''),
		onstatus,
		ondiagnostics,
		ontranslation,
		oninspection,
		oncursor,
		onscrollline,
		onuseredit,
		onhoverline,
		onundo,
		onredo,
		onleanviewstatus,
		onleanviewdiagnostics,
		onleanviewinspection,
		leanViewDisagreements = null,
		leanViewStatus,
		leanViewDiagnostics,
		mappedDiagnostics,
		shownTokens,
		initialLspSource,
		highlightedSpans = [],
		lockedLines = [],
		livePreview = false,
		titleBar
	}: {
		value?: string;
		/** Enable Obsidian-style Live Preview (theorem callouts + cursor-reveal KaTeX). */
		livePreview?: boolean;
		/** 1-based lines of `value` the user can't edit, tracked as lines are added around them */
		lockedLines?: number[];
		/** Spans highlighted from the English proof view (hover/selection). */
		highlightedSpans?: RpcSpan[];
		// shown on the right of the editor's title bar, e.g. the save status
		titleBar?: Snippet;
		onstatus?: (status: string) => void;
		ondiagnostics?: (diagnostics: Diagnostic[]) => void;
		ontranslation?: (lines: LineTranslation[] | null) => void;
		oninspection?: (inspection: DocumentInspection | null, version: number) => void;
		oncursor?: (pos: { line: number; character: number }) => void;
		onscrollline?: (line: number) => void;
		onuseredit?: (nextText: string, change: ViewChange) => void;
		onhoverline?: (line: number | null) => void;
		onundo?: () => void;
		onredo?: () => void;
		onleanviewstatus?: (status: LeanViewStatus, source?: string) => void;
		onleanviewdiagnostics?: (diagnostics: Diagnostic[], source?: string) => void;
		onleanviewinspection?: (inspection: DocumentInspection, source?: string) => void;
		/** Theorems that the Lean here states in another way than the document. */
		leanViewDisagreements?: Disagreements | null;
		leanViewStatus?: LeanViewStatus;
		leanViewDiagnostics?: Diagnostic[];
		mappedDiagnostics?: Diagnostic[];
		/** What to color, by the lines of `value`, where these are not the lines that Lean has. */
		shownTokens?: SemanticToken[];
		/** Optional initial document sent to Lean LSP (defaults to `value`). */
		initialLspSource?: string;
	} = $props();

	const id = $props.id();
	const platform = getPlatform();
	let container: HTMLDivElement;
	let editor: EditorView | undefined;
	let runtime: ReturnType<typeof connectLean> | undefined;
	let localStatus = $state('Connecting…');
	let localDiagnostics = $state<Diagnostic[]>([]);
	let diagJumpIndex = 0;
	let suppressScrollEmitUntil = 0;
	let suppressLspEmit = false;

	const activeDiagnostics = $derived(
		leanViewStatus !== undefined
			? leanViewDiagnostics && leanViewDiagnostics.length > 0
				? leanViewDiagnostics
				: (mappedDiagnostics ?? [])
			: localDiagnostics
	);
	const isSaidOtherwise = $derived(
		Boolean(leanViewDisagreements?.different.length || leanViewDisagreements?.unknown.length)
	);
	const errorCount = $derived(activeDiagnostics.filter((d) => d.severity === 1).length);
	const warnings = $derived(activeDiagnostics.filter((d) => d.severity === 2));
	const warningCount = $derived(warnings.filter((d) => !isUnfinished(d.message)).length);
	const isStillWritten = $derived(warnings.length > warningCount);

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
		const sorted = [...activeDiagnostics].sort(
			(a, b) => a.severity - b.severity || a.range.start.line - b.range.start.line
		);
		if (sorted.length === 0) return;
		const diag = sorted[diagJumpIndex % sorted.length];
		diagJumpIndex = (diagJumpIndex + 1) % sorted.length;
		goTo(diag.range.start.line, diag.range.start.character);
	}

	function connect(source: string, firstVersion?: number) {
		runtime = connectLean(
			platform.connectToLean(),
			source,
			{
				noConnection: platform.noConnection,
				onstatus: (status) => {
					localStatus = status;
					onstatus?.(status);
				},
				ondiagnostics: (diagnostics) => {
					localDiagnostics = diagnostics;
					ondiagnostics?.(diagnostics);
					if (editor && mappedDiagnostics === undefined) {
						editor.dispatch({ effects: setDiagnostics.of(diagnostics) });
					}
				},
				ontranslation: ontranslation && ((lines) => ontranslation?.(lines)),
				oninspection:
					oninspection &&
					((inspection, version) => {
						oninspection?.(inspection, version);
						if (editor && shownTokens === undefined) {
							editor.dispatch({
								effects: setSemanticTokens.of(inspection?.semanticTokens ?? [])
							});
						}
					}),
				onleanviewstatus: (status, source) => onleanviewstatus?.(status, source),
				onleanviewdiagnostics: (diags, source) => onleanviewdiagnostics?.(diags, source),
				onleanviewinspection: (inspection, source) => onleanviewinspection?.(inspection, source)
			},
			firstVersion
		);
	}

	onMount(() => {
		connect(initialLspSource ?? value);

		const doc = Text.of(value.split('\n'));
		const start = nearestFreeLine(1, 1, doc.lines, new Set(lockedLines));
		editor = new EditorView({
			parent: container,
			doc,
			selection: { anchor: start ? doc.line(start.line).from : 0 },
			extensions: [
				lineNumbers(),
				EditorView.lineWrapping,
				// syntax colors (#69), from the --color-code-* tokens so they follow the theme
				lean(),
				leanUnicode(),
				livePreviewCompartment.of(livePreviewExtension(livePreview)),
				leanDiagnostics(),
				leanSemanticHighlight(),
				locked,
				keepLocked,
				skipLocked,
				Prec.highest(
					EditorView.domEventHandlers({
						keydown(event) {
							if (!(event.ctrlKey || event.metaKey) || event.altKey) return false;
							const k = event.key.toLowerCase();
							if (k === 'z' && event.shiftKey) {
								if (onredo) {
									event.preventDefault();
									onredo();
									return true;
								}
							} else if (k === 'y' && !event.shiftKey) {
								if (onredo) {
									event.preventDefault();
									onredo();
									return true;
								}
							} else if (k === 'z' && !event.shiftKey) {
								if (onundo) {
									event.preventDefault();
									onundo();
									return true;
								}
							}
							return false;
						},
						mousemove(event, edView) {
							if (!onhoverline) return;
							const pos = edView.posAtCoords({ x: event.clientX, y: event.clientY });
							if (pos === null) {
								onhoverline(null);
								return;
							}
							onhoverline(edView.state.doc.lineAt(pos).number - 1);
						},
						mouseleave() {
							onhoverline?.(null);
						}
					})
				),
				...(onundo ? [] : [history()]),
				drawSelection(),
				EditorState.tabSize.of(2),
				indentUnit.of('  '),
				leanIndent,
				keymap.of([...defaultKeymap, ...(onundo ? [] : historyKeymap), indentWithTab]),
				EditorView.contentAttributes.of({
					'aria-labelledby': `${id}-title`,
					'aria-describedby': `${id}-help`,
					'aria-multiline': 'true',
					spellcheck: 'false',
					autocapitalize: 'off',
					autocorrect: 'off'
				}),
				EditorView.updateListener.of((update) => {
					if (update.docChanged && !suppressLspEmit) {
						const change = viewChangeOf(update);
						const nextText = change.fullText;
						if (onuseredit) {
							onuseredit(nextText, change);
						} else {
							value = nextText;
							runtime?.update(nextText);
						}
					}
					// Text that comes from the document does not move the author, who can be in the other view.
					const isOwn = !suppressLspEmit || update.view.hasFocus;
					if (isOwn && (update.selectionSet || update.docChanged)) {
						emitCursor(update.state);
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
					'.cm-content': { padding: '12px 0', fontFamily: 'var(--font-mono)' },
					'.cm-line': { padding: '0 14px' },
					'.cm-gutters': {
						fontFamily: 'var(--font-mono)',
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
			runtime?.dispose();
			runtime = undefined;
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
		const block = editor.lineBlockAt(pos);
		suppressScrollEmitUntil = Date.now() + 260;
		editor.scrollDOM.scrollTop = Math.max(0, block.top - 24);
	}

	/** The proof context at a place of the Lean that is shown here, between the tactics that a sentence became. */
	export function goalInLeanView(
		leanText: string,
		line: number,
		character: number
	): Promise<GoalAtResult | null> {
		return runtime ? runtime.goalInLeanView(leanText, line, character) : Promise.resolve(null);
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

	export function suggestionsFor(range: Diagnostic['range']): Promise<Suggestion[]> {
		return runtime ? runtime.suggestionsFor(range) : Promise.resolve([]);
	}

	export function expandStep(decl: string, stepId: string): Promise<InteractiveStep[] | null> {
		return runtime ? runtime.expandStep(decl, stepId) : Promise.resolve(null);
	}

	export function convertStep(
		decl: string,
		stepId: string,
		targetMode: 'english' | 'lean'
	): Promise<ConvertStepResult | null> {
		return runtime ? runtime.convertStep(decl, stepId, targetMode) : Promise.resolve(null);
	}

	/** The newest version that a connection has had, also one that is gone. */
	let lastVersion = 0;

	/** Make Lean stop, whatever it is doing. */
	export function stop() {
		if (!runtime) return;
		lastVersion = runtime.version();
		runtime.dispose();
		runtime = undefined;
		localStatus = STOPPED;
		onleanviewstatus?.('idle');
		onstatus?.(STOPPED);
	}

	/** Go on with another Lean, and this text. Gives the version that it has there. */
	export function restart(source: string): number {
		lastVersion = (runtime?.version() ?? lastVersion) + 1;
		runtime?.dispose();
		connect(source, lastVersion);
		return lastVersion;
	}

	/** Send an external document (e.g. from the synced English editor) directly to the Lean LSP session. */
	export function sendToLean(docText: string): number | undefined {
		return runtime?.update(docText);
	}

	/** Independently elaborate the generated Lean view on `file:///LeanView.lean`. */
	export function verifyLeanView(leanText: string) {
		runtime?.verifyLeanView(leanText);
	}

	/** Say where the cursor is. After text that came from the document, it is still at the same words, on another line. */
	export function reportCursor() {
		if (editor) emitCursor(editor.state);
	}

	/** Update the displayed Lean CodeMirror text without sending an echo edit to Lean LSP. */
	export function setDisplayedCode(nextText: string) {
		if (!editor) return;
		const cur = editor.state.doc.toString();
		if (cur === nextText) return;
		suppressLspEmit = true;
		try {
			value = nextText;
			editor.dispatch({ changes: changeTo(cur, nextText), filter: false });
		} finally {
			suppressLspEmit = false;
		}
	}

	/** Replace a 0-based `RpcSpan` in-place in the CodeMirror document (preserves undo history). */
	export function replaceSpan(span: RpcSpan, replacement: string): boolean {
		if (!editor) return false;
		const doc = editor.state.doc;
		const startLine = doc.line(Math.min(Math.max(span.startLine + 1, 1), doc.lines));
		const endLine = doc.line(Math.min(Math.max(span.endLine + 1, 1), doc.lines));
		const from = startLine.from + Math.min(Math.max(span.startChar, 0), startLine.length);
		const to = endLine.from + Math.min(Math.max(span.endChar, 0), endLine.length);
		editor.dispatch({ changes: { from, to, insert: replacement } });
		return true;
	}

	// A text from the page around this editor. If nobody else speaks with Lean, Lean has to hear of it here.
	$effect(() => {
		const nextValue = value;
		const nextLocked = lockedLines;
		if (editor && nextValue !== editor.state.doc.toString()) {
			suppressLspEmit = true;
			try {
				editor.dispatch({
					changes: changeTo(editor.state.doc.toString(), nextValue),
					effects: setLocked.of(lineStarts(Text.of(nextValue.split('\n')), nextLocked)),
					filter: false
				});
			} finally {
				suppressLspEmit = false;
			}
			if (!onuseredit) runtime?.update(nextValue);
		}
	});

	// sync diagnostics into CodeMirror (prefer Lean view's own diagnostics when present)
	$effect(() => {
		if (!editor) return;
		if (leanViewStatus !== undefined) {
			editor.dispatch({ effects: setDiagnostics.of(activeDiagnostics) });
		} else if (mappedDiagnostics !== undefined) {
			editor.dispatch({ effects: setDiagnostics.of(mappedDiagnostics) });
		}
	});

	$effect(() => {
		const tokens = shownTokens;
		if (editor && tokens) editor.dispatch({ effects: setSemanticTokens.of(tokens) });
	});

	// sync bidirectional highlighted spans from ProofView into CodeMirror
	$effect(() => {
		const spans = highlightedSpans;
		if (editor) {
			editor.dispatch({ effects: setHighlightedSpans.of(spans) });
		}
	});

	// toggle Obsidian-style Live Preview via Compartment without recreating the editor
	$effect(() => {
		const enabled = livePreview;
		if (editor) {
			editor.dispatch({
				effects: livePreviewCompartment.reconfigure(livePreviewExtension(enabled))
			});
		}
	});
</script>

<section class="lean-editor" aria-labelledby={`${id}-title`}>
	<div class="title-bar">
		<div class="title-left">
			<h2 id={`${id}-title`}>Lean editor</h2>
			<!-- This is about what is said, and has nothing to do with how many warnings there are. -->
			{#if leanViewDisagreements?.different.length}
				<span
					class="diag-pill has-error"
					title={`Lean accepts what is here, but it does not say the same as the document: ${leanViewDisagreements.different.join(', ')}`}
					>Not the same theorem</span
				>
			{:else if leanViewDisagreements?.unknown.length}
				<span
					class="diag-pill has-warning"
					title={`Lean accepts what is here, but Distill cannot tell whether it says the same as the document: ${leanViewDisagreements.unknown.join(', ')}`}
					>Not compared</span
				>
			{/if}
			{#if errorCount > 0 || warnings.length > 0}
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
					{#if isStillWritten}
						{errorCount + warningCount > 0 ? '· not finished' : 'Not finished'}
					{/if}
				</button>
			{:else if leanViewStatus !== undefined}
				{#if leanViewStatus === 'verified' && !isSaidOtherwise}
					<span
						class="status-pill ok"
						title={`Lean accepts what is here by itself${leanViewDisagreements ? ', and it states the same theorems as the document' : ''}. The badge at the top says whether the proof that you wrote is right.`}
						>✓ Lean checks</span
					>
				{:else if leanViewStatus === 'error'}
					<span class="diag-pill has-error" title="Lean does not accept what is here"
						>Lean error</span
					>
				{:else if leanViewStatus === 'checking'}
					<span class="status-pill">Checking…</span>
				{:else if !isSaidOtherwise}
					<span class="status-pill" title="Generated Lean document has not been verified yet"
						>Unchecked</span
					>
				{/if}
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
	<div class="editor-container" bind:this={container}></div>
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
		border: 1px solid var(--color-border-subtle, var(--color-border));
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
	}

	.lean-editor:focus-within {
		border-color: color-mix(in srgb, var(--color-brand) 45%, var(--color-border));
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

	.editor-container {
		flex: 1 1 var(--lean-editor-height, 400px);
		min-height: 0;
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
