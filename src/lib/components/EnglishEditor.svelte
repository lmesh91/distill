<script lang="ts">
	import { onDestroy, onMount } from 'svelte';
	import { EditorView, keymap, placeholder as cmPlaceholder } from '@codemirror/view';
	import { EditorState, Prec } from '@codemirror/state';
	import { defaultKeymap } from '@codemirror/commands';
	import { leanUnicode } from '$lib/lean/unicode';
	import { leanDiagnostics, setDiagnostics } from '$lib/lean/diagnostics';
	import type { Diagnostic } from '$lib/lean/client';
	import {
		livePreviewExtension,
		setHighlightLinesEffect,
		setPreviewMetaEffect,
		type LivePreviewMeta
	} from '$lib/editor/livePreview';
	import 'katex/dist/katex.min.css';

	let {
		code = '',
		status = 'Ready',
		hasErrors = false,
		readonly = false,
		previewMeta = { lineSteps: new Map(), statementAtoms: new Map() },
		highlightedLines = [],
		diagnostics = [],
		showHeader = true,
		placeholderText = 'Write a theorem and proof in English (e.g. "distill theorem ...")…',
		onuseredit,
		oncursor,
		onhoverline,
		onundo,
		onredo
	}: {
		code?: string;
		status?: string;
		hasErrors?: boolean;
		readonly?: boolean;
		previewMeta?: LivePreviewMeta;
		highlightedLines?: number[];
		diagnostics?: Diagnostic[];
		showHeader?: boolean;
		placeholderText?: string;
		onuseredit?: (nextCode: string) => void;
		oncursor?: (pos: { line: number; character: number }) => void;
		onhoverline?: (line: number | null) => void;
		onundo?: () => void;
		onredo?: () => void;
	} = $props();

	let host = $state<HTMLDivElement>();
	let view: EditorView | undefined;
	let applyingExternal = false;

	const NESTED_OPEN_RE =
		/^\s*(?:proof|distill\s+theorem\b.*|Case\b.*|We\s+show\s+both\s+inclusions\.|We\s+consider\s+two\s+cases\.|We\s+prove\s+both\b.*|First,\s+we\s+show\s+that\b.*|Next,\s+we\s+show\s+that\b.*|To\s+prove\b.*)$/i;

	/** Automatic indentation on Enter: continues at proof depth and auto-indents nested structures. */
	function handleSmartEnter(edView: EditorView): boolean {
		const sel = edView.state.selection.main;
		if (!sel.empty) return false;
		const line = edView.state.doc.lineAt(sel.from);
		const text = line.text;
		const currentIndent = text.match(/^(\s*)/)?.[1] ?? '';
		let nextIndent = currentIndent;
		if (NESTED_OPEN_RE.test(text)) {
			nextIndent = currentIndent + '  ';
		} else if (text.trim() === '' && currentIndent.length >= 2) {
			nextIndent = currentIndent.slice(0, -2);
		}
		edView.dispatch({
			changes: { from: sel.from, to: sel.to, insert: `\n${nextIndent}` },
			selection: { anchor: sel.from + 1 + nextIndent.length }
		});
		return true;
	}

	/** Programmatically replace editor contents without firing `onuseredit`, preserving cursor cleanly. */
	export function setDisplayedCode(next: string) {
		if (!view) return;
		const cur = view.state.doc.toString();
		if (cur === next) return;
		applyingExternal = true;
		const anchor = Math.min(view.state.selection.main.anchor, next.length);
		view.dispatch({
			changes: { from: 0, to: cur.length, insert: next },
			selection: { anchor }
		});
		applyingExternal = false;
	}

	export function getDisplayedCode(): string {
		return view ? view.state.doc.toString() : code;
	}

	export function goTo(line: number, character = 0) {
		if (!view) return;
		const ln = Math.max(1, Math.min(line + 1, view.state.doc.lines));
		const lineObj = view.state.doc.line(ln);
		const pos = Math.min(lineObj.from + character, lineObj.to);
		view.dispatch({ selection: { anchor: pos }, scrollIntoView: true });
		view.focus();
	}

	onMount(() => {
		if (!host) return;
		const sharedHistoryKeymap = Prec.highest(
			keymap.of([
				{
					key: 'Mod-z',
					run: () => {
						if (onundo && !readonly) {
							onundo();
							return true;
						}
						return false;
					}
				},
				{
					key: 'Mod-Shift-z',
					run: () => {
						if (onredo && !readonly) {
							onredo();
							return true;
						}
						return false;
					}
				},
				{
					key: 'Mod-y',
					run: () => {
						if (onredo && !readonly) {
							onredo();
							return true;
						}
						return false;
					}
				},
				{
					key: 'Enter',
					run: (v) => (readonly ? false : handleSmartEnter(v))
				}
			])
		);

		const hoverTracker = EditorView.domEventHandlers({
			mousemove(event, edView) {
				if (!onhoverline) return;
				const pos = edView.posAtCoords({ x: event.clientX, y: event.clientY });
				if (pos === null) {
					onhoverline(null);
					return;
				}
				const ln = edView.state.doc.lineAt(pos).number - 1;
				onhoverline(ln);
			},
			mouseleave() {
				onhoverline?.(null);
			}
		});

		const state = EditorState.create({
			doc: code,
			extensions: [
				sharedHistoryKeymap,
				keymap.of(defaultKeymap),
				EditorView.lineWrapping,
				EditorState.readOnly.of(readonly),
				EditorView.editable.of(!readonly),
				leanUnicode(),
				livePreviewExtension(true),
				leanDiagnostics(),
				cmPlaceholder(placeholderText),
				hoverTracker,
				EditorView.updateListener.of((update) => {
					if (update.docChanged && !applyingExternal && !readonly) {
						onuseredit?.(update.state.doc.toString());
					}
					if (update.selectionSet || update.docChanged) {
						const pos = update.state.selection.main.head;
						const lineObj = update.state.doc.lineAt(pos);
						oncursor?.({
							line: lineObj.number - 1,
							character: pos - lineObj.from
						});
					}
				}),
				EditorView.theme({
					'&': {
						height: '100%',
						fontSize: '1.04rem',
						fontFamily: 'var(--font-reading)',
						backgroundColor: 'var(--color-surface)'
					},
					'.cm-scroller': {
						overflow: 'auto',
						fontFamily: 'var(--font-reading)'
					},
					'.cm-content': {
						padding: '24px 32px',
						maxWidth: '72ch',
						margin: '0 auto',
						fontFamily: 'var(--font-reading)'
					},
					'.cm-gutters': {
						display: 'none'
					},
					'&.cm-focused': {
						outline: 'none'
					}
				})
			]
		});
		view = new EditorView({ state, parent: host });
		view.dispatch({
			effects: [
				setPreviewMetaEffect.of(previewMeta),
				setHighlightLinesEffect.of(highlightedLines)
			]
		});
	});

	$effect(() => {
		const diags = diagnostics;
		if (view) {
			view.dispatch({ effects: setDiagnostics.of(diags) });
		}
	});

	$effect(() => {
		if (!view) return;
		if (code !== view.state.doc.toString()) {
			setDisplayedCode(code);
		}
	});

	$effect(() => {
		if (!view) return;
		view.dispatch({ effects: setPreviewMetaEffect.of(previewMeta) });
	});

	$effect(() => {
		if (!view) return;
		view.dispatch({ effects: setHighlightLinesEffect.of(highlightedLines) });
	});

	onDestroy(() => {
		view?.destroy();
	});
</script>

<section class="english-editor" class:readonly aria-label="Distill English document editor">
	{#if showHeader}
		<div class="chrome-header">
			<div class="header-left">
				<span class="title">Document</span>
				<span class="status-pill" class:err={hasErrors} class:ok={!hasErrors && status === 'Verified'}>
					{#if hasErrors}
						Needs fix
					{:else if status === 'Verified'}
						✓ Verified
					{:else}
						{status}
					{/if}
				</span>
			</div>
			{#if readonly}
				<span class="readonly-badge">Live English</span>
			{/if}
		</div>
	{/if}
	<div class="editor-host" bind:this={host}></div>
</section>

<style>
	.english-editor {
		display: flex;
		flex-direction: column;
		min-width: 0;
		min-height: 0;
		height: 100%;
		border: var(--border-width) solid var(--color-border);
		border-radius: var(--radius-md);
		background: var(--color-surface);
		overflow: hidden;
		font-family: var(--font-reading);
	}

	.english-editor:focus-within:not(.readonly) {
		border-color: var(--color-brand);
		box-shadow: 0 0 0 1px var(--color-brand);
	}

	.chrome-header {
		display: flex;
		align-items: center;
		justify-content: space-between;
		gap: var(--space-2);
		padding: var(--space-2) var(--space-3);
		background: var(--color-surface-sunken);
		border-bottom: var(--border-width) solid var(--color-border);
		font-family: var(--font-body);
		font-size: 0.85rem;
	}

	.header-left {
		display: flex;
		align-items: center;
		gap: var(--space-2);
	}

	.title {
		font-weight: 700;
		color: var(--color-text);
	}

	.status-pill {
		font-size: 0.75rem;
		font-weight: 600;
		padding: 1px 8px;
		border-radius: 999px;
		background: var(--color-surface);
		color: var(--color-text-muted);
	}

	.status-pill.ok {
		color: var(--color-success, #15803d);
		background: color-mix(in srgb, var(--color-success, #15803d) 12%, transparent);
	}

	.status-pill.err {
		color: var(--color-error, #b91c1c);
		background: color-mix(in srgb, var(--color-error, #b91c1c) 12%, transparent);
	}

	.readonly-badge {
		font-size: 0.72rem;
		font-weight: 600;
		color: var(--color-text-muted);
		padding: 1px 8px;
		border-radius: 999px;
		background: var(--color-surface);
	}

	.editor-host {
		flex: 1 1 0;
		min-height: 0;
		overflow: hidden;
	}
</style>
