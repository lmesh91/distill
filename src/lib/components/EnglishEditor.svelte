<script lang="ts">
	import { onMount } from 'svelte';
	import { EditorState, Text } from '@codemirror/state';
	import { EditorView, drawSelection, keymap, lineNumbers } from '@codemirror/view';
	import { defaultKeymap, history, historyKeymap, indentWithTab } from '@codemirror/commands';
	import { indentUnit } from '@codemirror/language';
	import { leanUnicode } from '$lib/lean/unicode';
	import { livePreviewExtension } from '$lib/editor/livePreview';
	import type { VerificationStatus } from '$lib/lean/client';

	let {
		value = '',
		heading = 'Document',
		headingId = 'english-document-heading',
		verificationStatus = 'unverified' as VerificationStatus,
		implicitDetailCount = 0,
		showImplicitDetails = $bindable(false),
		errorCount = 0,
		syncScroll = $bindable(true),
		showSyncScroll = false,
		onchange,
		oncursor,
		onscrollline,
		ontoggledetails
	}: {
		value?: string;
		heading?: string;
		headingId?: string;
		verificationStatus?: VerificationStatus;
		implicitDetailCount?: number;
		showImplicitDetails?: boolean;
		errorCount?: number;
		syncScroll?: boolean;
		showSyncScroll?: boolean;
		onchange?: (nextText: string) => void;
		oncursor?: (pos: { line: number; character: number }) => void;
		onscrollline?: (line: number) => void;
		ontoggledetails?: (show: boolean) => void;
	} = $props();

	let container: HTMLDivElement;
	let editor: EditorView | undefined;
	let suppressEmit = false;
	let suppressScrollEmitUntil = 0;

	function emitCursor(state: EditorState) {
		if (!oncursor) return;
		const head = state.selection.main.head;
		const lineObj = state.doc.lineAt(head);
		oncursor({ line: lineObj.number - 1, character: head - lineObj.from });
	}

	onMount(() => {
		const doc = Text.of(value.split('\n'));
		editor = new EditorView({
			parent: container,
			doc,
			extensions: [
				lineNumbers(),
				EditorView.lineWrapping,
				leanUnicode(),
				livePreviewExtension(true),
				history(),
				drawSelection(),
				EditorState.tabSize.of(2),
				indentUnit.of('  '),
				keymap.of([...defaultKeymap, ...historyKeymap, indentWithTab]),
				EditorView.contentAttributes.of({
					'aria-labelledby': headingId,
					'aria-multiline': 'true',
					spellcheck: 'true'
				}),
				EditorView.updateListener.of((update) => {
					if (update.docChanged && !suppressEmit) {
						onchange?.(update.state.doc.toString());
					}
					if (update.selectionSet || update.docChanged) {
						emitCursor(update.state);
					}
				}),
				EditorView.theme({
					'&': {
						height: '100%',
						color: 'var(--color-text)',
						backgroundColor: 'var(--color-surface)'
					},
					'&.cm-focused': { outline: 'none' },
					'.cm-scroller': {
						overflow: 'auto',
						fontFamily: 'var(--font-serif, Georgia, serif)',
						fontSize: 'var(--text-base, 1rem)',
						lineHeight: '1.65'
					},
					'.cm-content': { padding: '16px 6px' },
					'.cm-line': { padding: '1px 16px' },
					'.cm-gutters': {
						backgroundColor: 'transparent',
						color: 'var(--color-text-subtle)',
						borderRight: '1px solid var(--color-border-subtle)',
						opacity: '0.55'
					},
					'.cm-lineNumbers .cm-gutterElement': {
						minWidth: '30px',
						padding: '0 8px',
						fontFamily: 'var(--font-mono)',
						fontSize: '0.72rem'
					},
					'.cm-cursor': { borderLeftColor: 'var(--color-ink)' }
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
		};
	});

	/** Programmatically update the displayed English document without firing `onchange`. */
	export function setDisplayedCode(nextText: string) {
		if (!editor) return;
		const cur = editor.state.doc.toString();
		if (cur === nextText) return;
		suppressEmit = true;
		try {
			const prevHead = editor.state.selection.main.head;
			const clamped = Math.min(prevHead, nextText.length);
			editor.dispatch({
				changes: { from: 0, to: cur.length, insert: nextText },
				selection: { anchor: clamped }
			});
		} finally {
			suppressEmit = false;
		}
	}

	/** Return the current full text in the English editor. */
	export function getCode(): string {
		return editor ? editor.state.doc.toString() : value;
	}

	/** Move cursor to a 0-based line in the English editor. */
	export function goTo(line: number, character = 0) {
		if (!editor) return;
		const doc = editor.state.doc;
		const target = doc.line(Math.min(Math.max(line + 1, 1), doc.lines));
		const pos = target.from + Math.min(Math.max(character, 0), target.length);
		suppressScrollEmitUntil = Date.now() + 260;
		editor.dispatch({ selection: { anchor: pos }, scrollIntoView: true });
		editor.focus();
	}

	/** Scroll the English editor viewport to a 0-based line without stealing focus. */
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

	function handleToggleDetails() {
		showImplicitDetails = !showImplicitDetails;
		ontoggledetails?.(showImplicitDetails);
	}
</script>

<section class="english-editor" aria-labelledby={headingId}>
	<div class="title-bar">
		<div class="title-left">
			<h2 id={headingId}>{heading}</h2>
			{#if errorCount > 0}
				<span class="status-pill err" title="Lean reported proof or syntax errors">
					{errorCount} {errorCount === 1 ? 'error' : 'errors'}
				</span>
			{:else if verificationStatus === 'verified'}
				<span class="status-pill ok" title="Kernel-verified by Lean with zero sorry">✓ Verified</span>
			{:else if verificationStatus === 'partial'}
				<span class="status-pill warn" title="Proof has sorry or open goals">Partial</span>
			{:else}
				<span class="status-pill">Checking…</span>
			{/if}
		</div>

		<div class="title-right">
			{#if implicitDetailCount > 0}
				<button
					type="button"
					class="detail-toggle"
					class:active={showImplicitDetails}
					aria-pressed={showImplicitDetails}
					title="Expand or collapse implicit unfolding and automation details as indented lines"
					onclick={handleToggleDetails}
				>
					{showImplicitDetails ? '▾' : '▸'} Details ({implicitDetailCount})
				</button>
			{/if}
			{#if showSyncScroll}
				<label class="sync-label">
					<input type="checkbox" bind:checked={syncScroll} />
					<span>Sync</span>
				</label>
			{/if}
		</div>
	</div>

	<div class="editor-container" bind:this={container}></div>
</section>

<style>
	.english-editor {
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

	.english-editor:focus-within {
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

	.status-pill {
		flex: none;
		padding: 1px 8px;
		border-radius: 999px;
		font-family: var(--font-body);
		font-size: 0.72rem;
		font-weight: var(--weight-bold);
		color: var(--color-text-muted);
		white-space: nowrap;
	}

	.status-pill.ok {
		background: color-mix(in srgb, var(--color-success, #16a34a) 12%, transparent);
		color: var(--color-success, #16a34a);
	}

	.status-pill.warn {
		background: var(--color-warning-soft);
		color: var(--color-warning);
	}

	.status-pill.err {
		background: var(--color-error-soft);
		color: var(--color-error);
	}

	.detail-toggle {
		padding: 2px 9px;
		border: 1px solid var(--color-border);
		border-radius: 999px;
		background: var(--color-surface);
		color: var(--color-text-muted);
		font-family: var(--font-body);
		font-size: 0.74rem;
		font-weight: 600;
		cursor: pointer;
		white-space: nowrap;
	}

	.detail-toggle.active {
		border-color: var(--color-brand);
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}

	.sync-label {
		display: inline-flex;
		align-items: center;
		gap: 4px;
		font-size: 0.74rem;
		color: var(--color-text-muted);
		cursor: pointer;
		white-space: nowrap;
	}

	.editor-container {
		flex: 1 1 var(--lean-editor-height, 400px);
		min-height: 0;
	}

	.english-editor :global(.cm-cursor) {
		border-left: 2px solid var(--color-ink);
	}

	.english-editor :global(.cm-focused .cm-selectionBackground),
	.english-editor :global(.cm-selectionBackground) {
		background-color: var(--color-brand-soft);
	}
</style>
