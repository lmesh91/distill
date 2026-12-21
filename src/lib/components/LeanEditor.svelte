<script lang="ts">
	import { renderRichTooltipContent } from '$lib/editor/livePreview';
	import { onMount, type Snippet } from 'svelte';
	import {
		EditorSelection,
		EditorState,
		Prec,
		StateEffect,
		StateField,
		Text
	} from '@codemirror/state';
	import {
		Decoration,
		EditorView,
		drawSelection,
		hoverTooltip,
		keymap,
		lineNumbers,
		type Tooltip,
		type ViewUpdate
	} from '@codemirror/view';
	import type { ViewChange } from '$lib/document/hybridDocument';
	import { defaultKeymap, history, historyKeymap, indentWithTab } from '@codemirror/commands';
	import { indentUnit } from '@codemirror/language';
	import {
		connectLean,
		type AtomInfo,
		type AtomKind,
		type Diagnostic,
		type DocumentInspection,
		type GoalAtResult,
		type InteractiveStep,
		type ConvertStepResult,
		type LeanViewStatus,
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
	import { livePreviewCompartment, livePreviewExtension } from '$lib/editor/livePreview';
	import { changeKeepsLines, nearestFreeLine } from '$lib/levels/lockedLines';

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
		leanViewStatus,
		leanViewDiagnostics,
		hoverAtomsByLine = new Map<number, AtomInfo[]>(),
		mappedDiagnostics,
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
		onleanviewstatus?: (status: LeanViewStatus) => void;
		onleanviewdiagnostics?: (diagnostics: Diagnostic[]) => void;
		leanViewStatus?: LeanViewStatus;
		leanViewDiagnostics?: Diagnostic[];
		hoverAtomsByLine?: Map<number, AtomInfo[]>;
		mappedDiagnostics?: Diagnostic[];
		/** Optional initial document sent to Lean LSP (defaults to `value`). */
		initialLspSource?: string;
	} = $props();

	function extractViewChange(update: ViewUpdate): ViewChange {
		const oldDoc = update.startState.doc;
		const newDoc = update.state.doc;
		let minFromLine = oldDoc.lines;
		let maxToLine = -1;
		let minNewFromLine = newDoc.lines;
		let maxNewToLine = -1;
		update.changes.iterChanges((fromA, toA, fromB, toB) => {
			const aStart = oldDoc.lineAt(fromA).number - 1;
			const aEnd = oldDoc.lineAt(toA).number;
			const bStart = newDoc.lineAt(fromB).number - 1;
			const bEnd = newDoc.lineAt(toB).number;
			if (aStart < minFromLine) minFromLine = aStart;
			if (aEnd > maxToLine) maxToLine = aEnd;
			if (bStart < minNewFromLine) minNewFromLine = bStart;
			if (bEnd > maxNewToLine) maxNewToLine = bEnd;
		});
		const fullText = newDoc.toString();
		if (maxToLine < 0)
			return {
				fromLine: 0,
				toLineExclusive: 0,
				replacementLines: [],
				fullText,
				oldLineCount: oldDoc.lines
			};
		const replacementLines: string[] = [];
		for (let ln = minNewFromLine + 1; ln <= maxNewToLine; ln++) {
			replacementLines.push(newDoc.line(ln).text);
		}
		return {
			fromLine: minFromLine,
			toLineExclusive: maxToLine,
			replacementLines,
			fullText,
			oldLineCount: oldDoc.lines
		};
	}

	const id = $props.id();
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
	const errorCount = $derived(activeDiagnostics.filter((d) => d.severity === 1).length);
	const warningCount = $derived(activeDiagnostics.filter((d) => d.severity === 2).length);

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

	onMount(() => {
		const client = connectLean(
			new WebSocket(`${location.protocol === 'https:' ? 'wss' : 'ws'}://${location.host}/lean`),
			initialLspSource ?? value,
			{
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
						if (editor) {
							editor.dispatch({
								effects: setSemanticTokens.of(inspection?.semanticTokens ?? [])
							});
						}
					}),
				onleanviewstatus: (status) => onleanviewstatus?.(status),
				onleanviewdiagnostics: (diags) => onleanviewdiagnostics?.(diags)
			}
		);
		runtime = client;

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
				hoverTooltip(
					(edView, pos): Tooltip | null => {
						const line = edView.state.doc.lineAt(pos);
						const atoms = hoverAtomsByLine.get(line.number - 1) ?? [];
						if (atoms.length === 0) return null;
						const lineText = line.text;
						const offset = pos - line.from;
						let ws = offset;
						let we = offset;
						while (ws > 0 && /[A-Za-z0-9_'∈⊆∩∪∅\\]/.test(lineText[ws - 1])) ws--;
						while (we < lineText.length && /[A-Za-z0-9_'∈⊆∩∪∅\\]/.test(lineText[we])) we++;
						const word = lineText.slice(ws, we).trim().toLowerCase();
						const matched =
							atoms.find(
								(a) =>
									word &&
									(a.title.toLowerCase().includes(word) ||
										(a.leanName ?? '').toLowerCase().includes(word))
							) ?? atoms.find((a) => word && (a.leanSignature ?? '').toLowerCase().includes(word));
						if (!matched) return null;
						return {
							pos: line.from + ws,
							end: line.from + Math.max(we, ws + 1),
							above: true,
							create() {
								const dom = document.createElement('div');
								dom.className = 'cm-distill-hover-card';
								const hdr = document.createElement('div');
								hdr.className = 'cm-distill-hover-header';
								const badge = document.createElement('span');
								badge.className = 'cm-distill-hover-kind';
								badge.textContent = matched.kind;
								const title = document.createElement('strong');
								title.textContent = matched.title;
								hdr.append(badge, title);
								dom.appendChild(hdr);
								if (matched.leanSignature) {
									const sig = document.createElement('pre');
									sig.className = 'cm-distill-hover-sig';
									sig.textContent = matched.leanSignature;
									dom.appendChild(sig);
								}
								if (matched.summary) {
									const sum = document.createElement('div');
									sum.className = 'cm-distill-hover-summary';
									sum.appendChild(renderRichTooltipContent(matched.summary));
									dom.appendChild(sum);
								}
								return { dom };
							}
						};
					},
					{ hoverTime: 180 }
				),
				...(onundo ? [] : [history()]),
				drawSelection(),
				EditorState.tabSize.of(2),
				indentUnit.of('  '),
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
						const change = extractViewChange(update);
						const nextText = change.fullText;
						if (onuseredit) {
							onuseredit(nextText, change);
						} else {
							value = nextText;
							client.update(nextText);
						}
					}
					if (update.selectionSet || update.docChanged) {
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
		const block = editor.lineBlockAt(pos);
		suppressScrollEmitUntil = Date.now() + 260;
		editor.scrollDOM.scrollTop = Math.max(0, block.top - 24);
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

	export function convertStep(
		decl: string,
		stepId: string,
		targetMode: 'english' | 'lean'
	): Promise<ConvertStepResult | null> {
		return runtime ? runtime.convertStep(decl, stepId, targetMode) : Promise.resolve(null);
	}

	/** Send an external document (e.g. from the synced English editor) directly to the Lean LSP session. */
	export function sendToLean(docText: string): number | undefined {
		return runtime?.update(docText);
	}

	/** Independently elaborate the generated Lean view on `file:///LeanView.lean`. */
	export function verifyLeanView(leanText: string) {
		runtime?.verifyLeanView(leanText);
	}

	/** Update the displayed Lean CodeMirror text without sending an echo edit to Lean LSP. */
	export function setDisplayedCode(nextText: string) {
		if (!editor) return;
		const cur = editor.state.doc.toString();
		if (cur === nextText) return;
		suppressLspEmit = true;
		try {
			value = nextText;
			const prevHead = editor.state.selection.main.head;
			const clamped = Math.min(prevHead, nextText.length);
			editor.dispatch({
				changes: { from: 0, to: cur.length, insert: nextText },
				selection: { anchor: clamped },
				filter: false
			});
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

	// parent-driven updates use the same Lean session
	$effect(() => {
		const nextValue = value;
		const nextLocked = lockedLines;
		if (editor && nextValue !== editor.state.doc.toString()) {
			suppressLspEmit = true;
			try {
				const prevSel = editor.state.selection.main;
				const clampedAnchor = Math.min(prevSel.anchor, nextValue.length);
				const clampedHead = Math.min(prevSel.head, nextValue.length);
				editor.dispatch({
					changes: { from: 0, to: editor.state.doc.length, insert: nextValue },
					selection: { anchor: clampedAnchor, head: clampedHead },
					effects: setLocked.of(lineStarts(Text.of(nextValue.split('\n')), nextLocked)),
					filter: false
				});
			} finally {
				suppressLspEmit = false;
			}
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
			{:else if leanViewStatus !== undefined}
				{#if leanViewStatus === 'verified'}
					<span class="status-pill ok" title="Generated Lean document checked with no errors"
						>✓ Verified</span
					>
				{:else if leanViewStatus === 'error'}
					<span class="diag-pill has-error" title="Generated Lean document failed verification"
						>Lean error</span
					>
				{:else if leanViewStatus === 'checking'}
					<span class="status-pill">Checking…</span>
				{:else}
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
