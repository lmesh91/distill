<script lang="ts">
	import { onDestroy, onMount } from 'svelte';
	import {
		drawSelection,
		EditorView,
		keymap,
		placeholder as cmPlaceholder,
		showTooltip,
		type Tooltip,
		type ViewUpdate
	} from '@codemirror/view';
	import type { ViewChange } from '$lib/document/hybridDocument';
	import { EditorState, Prec } from '@codemirror/state';
	import { defaultKeymap, indentLess, indentMore } from '@codemirror/commands';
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
	import '$lib/styles/livePreview.css';
	import '$lib/styles/editorDiagnostics.css';
	import { atomHover } from '$lib/editor/atomHover';

	let {
		code = '',
		status = 'Ready',
		hasErrors = false,
		readonly = false,
		previewMeta = { lineSteps: new Map() },
		highlightedLines = [],
		diagnostics = [],
		showHeader = true,
		placeholderText = 'Write a theorem and proof in English (e.g. "distill theorem ...")…',
		onuseredit,
		oncursor,
		onhoverline,
		onscrollline,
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
		onuseredit?: (nextCode: string, change: ViewChange) => void;
		oncursor?: (pos: { line: number; character: number }) => void;
		onhoverline?: (line: number | null) => void;
		onscrollline?: (line: number) => void;
		onundo?: () => void;
		onredo?: () => void;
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

	let host = $state<HTMLDivElement>();
	let view: EditorView | undefined;
	let applyingExternal = false;
	let suppressScrollEmitUntil = 0;
	let lastUserEditAt = 0;

	const TEMPLATE_TRIGGERS: Record<
		string,
		{ label: string; template: string; selectStart: number; selectEnd: number }
	> = {
		theorem: {
			label: 'Insert theorem template',
			template: 'distill theorem <title>\n  <statement>\nproof\n  <proof>',
			selectStart: 16,
			selectEnd: 23
		},
		lemma: {
			label: 'Insert lemma template',
			template: 'distill lemma <title>\n  <statement>\nproof\n  <proof>',
			selectStart: 14,
			selectEnd: 21
		},
		def: {
			label: 'Insert definition template',
			template: 'distill def <name> (<args>) : <type> :=\n  <body>',
			selectStart: 12,
			selectEnd: 18
		},
		inductive: {
			label: 'Insert inductive template',
			template: 'distill inductive <name> where\n  | <ctor> : <type>',
			selectStart: 18,
			selectEnd: 24
		}
	};

	const PLACEHOLDER_RE = /<(?:title|variables|statement|proof|name|args|type|body|ctor)>/g;

	function jumpToNextPlaceholder(edView: EditorView): boolean {
		const docStr = edView.state.doc.toString();
		const fromPos = edView.state.selection.main.to;
		PLACEHOLDER_RE.lastIndex = fromPos;
		const m = PLACEHOLDER_RE.exec(docStr);
		if (!m) return false;
		edView.dispatch({
			selection: { anchor: m.index, head: m.index + m[0].length },
			scrollIntoView: true
		});
		return true;
	}

	function activeTemplateTrigger(state: EditorState) {
		const sel = state.selection.main;
		if (!sel.empty) return null;
		const line = state.doc.lineAt(sel.head);
		if (sel.head !== line.to) return null;
		const trimmed = line.text.trim();
		if (!trimmed || line.text.trimEnd() !== line.text) return null;
		const spec = TEMPLATE_TRIGGERS[trimmed.toLowerCase()];
		if (!spec) return null;
		return { from: line.from, to: line.to, key: trimmed.toLowerCase(), spec };
	}

	function applyTemplateTrigger(edView: EditorView): boolean {
		const trig = activeTemplateTrigger(edView.state);
		if (!trig) return false;
		edView.dispatch({
			changes: { from: trig.from, to: trig.to, insert: trig.spec.template },
			selection: {
				anchor: trig.from + trig.spec.selectStart,
				head: trig.from + trig.spec.selectEnd
			}
		});
		return true;
	}

	const NESTED_OPEN_RE =
		/^\s*(?:proof|distill\s+(?:theorem|lemma|definition|example)\b.*|Case\b.*|We\s+show\s+both\s+inclusions\.|We\s+consider\s+two\s+cases\.|We\s+prove\s+both\b.*|First,\s+we\s+show\s+that\b.*|Next,\s+we\s+show\s+that\b.*|To\s+prove\b.*)$/i;

	/** Backspace before the text of an indented line takes the line out one level. */
	function outdentOnBackspace(edView: EditorView): boolean {
		const { empty, head } = edView.state.selection.main;
		const line = edView.state.doc.lineAt(head);
		const before = line.text.slice(0, head - line.from);
		if (!empty || before.length < 2 || before.trim()) return false;
		return indentLess(edView);
	}

	/** Automatic indentation on Enter: continues at proof depth and auto-indents nested structures. */
	function handleSmartEnter(edView: EditorView): boolean {
		const sel = edView.state.selection.main;
		if (!sel.empty) return false;
		const line = edView.state.doc.lineAt(sel.from);
		const text = line.text;
		const currentIndent = text.match(/^(\s*)/)?.[1] ?? '';
		let nextIndent = currentIndent;
		const beforeCursor = text.slice(0, sel.from - line.from).trimEnd();
		if (NESTED_OPEN_RE.test(text) || (beforeCursor.trim() && beforeCursor.endsWith(':'))) {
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

	/** Programmatically replace editor contents without firing `onuseredit`, anchoring scroll position cleanly. */
	export function setDisplayedCode(next: string) {
		if (!view) return;
		const cur = view.state.doc.toString();
		if (cur === next) return;
		const savedScrollTop = view.scrollDOM.scrollTop;
		const savedScrollLeft = view.scrollDOM.scrollLeft;
		suppressScrollEmitUntil = Date.now() + 220;
		applyingExternal = true;
		const sel = view.state.selection.main;
		const anchor = Math.min(sel.anchor, next.length);
		const head = Math.min(sel.head, next.length);
		view.dispatch({
			changes: { from: 0, to: cur.length, insert: next },
			selection: { anchor, head },
			scrollIntoView: false
		});
		view.scrollDOM.scrollTop = savedScrollTop;
		view.scrollDOM.scrollLeft = savedScrollLeft;
		requestAnimationFrame(() => {
			if (view) {
				view.scrollDOM.scrollTop = savedScrollTop;
				view.scrollDOM.scrollLeft = savedScrollLeft;
			}
		});
		applyingExternal = false;
	}

	export function scrollToLine(line: number) {
		if (!view) return;
		const ln = Math.max(1, Math.min(line + 1, view.state.doc.lines));
		const pos = view.state.doc.line(ln).from;
		const block = view.lineBlockAt(pos);
		suppressScrollEmitUntil = Date.now() + 200;
		view.scrollDOM.scrollTop = Math.max(0, block.top - 24);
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
					key: 'Tab',
					run: (v) =>
						!readonly && (applyTemplateTrigger(v) || jumpToNextPlaceholder(v) || indentMore(v)),
					shift: (v) => !readonly && indentLess(v)
				},
				{ key: 'Backspace', run: (v) => !readonly && outdentOnBackspace(v) },
				{
					key: 'Enter',
					run: (v) => (readonly ? false : applyTemplateTrigger(v) || handleSmartEnter(v))
				}
			])
		);

		const hoverTracker = Prec.highest(
			EditorView.domEventHandlers({
				keydown(event) {
					if (readonly || !(event.ctrlKey || event.metaKey) || event.altKey) return false;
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
					const targetEl = event.target as HTMLElement | null;
					const lineEl = targetEl?.closest?.('.cm-line') as HTMLElement | null;
					let pos: number | null = null;
					if (lineEl) {
						try {
							pos = edView.posAtDOM(lineEl);
						} catch {
							pos = null;
						}
					}
					if (pos === null) {
						pos = edView.posAtCoords({ x: event.clientX, y: event.clientY });
					}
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
			})
		);

		const templateTooltip = showTooltip.compute(['doc', 'selection'], (st): Tooltip | null => {
			if (readonly) return null;
			const trig = activeTemplateTrigger(st);
			if (!trig) return null;
			return {
				pos: trig.from,
				above: true,
				create(edView) {
					const dom = document.createElement('div');
					dom.className = 'cm-distill-template-tip';
					const btn = document.createElement('button');
					btn.type = 'button';
					btn.className = 'cm-distill-template-btn';
					btn.textContent = `${trig.spec.label} (Tab / Enter)`;
					btn.onmousedown = (e) => {
						e.preventDefault();
						applyTemplateTrigger(edView);
						edView.focus();
					};
					dom.appendChild(btn);
					return { dom };
				}
			};
		});

		const state = EditorState.create({
			doc: code,
			extensions: [
				drawSelection(),
				sharedHistoryKeymap,
				keymap.of(defaultKeymap),
				EditorView.lineWrapping,
				EditorState.readOnly.of(readonly),
				EditorView.editable.of(!readonly),
				leanUnicode(),
				templateTooltip,
				livePreviewExtension(true),
				atomHover,
				leanDiagnostics(),
				cmPlaceholder(placeholderText),
				hoverTracker,
				EditorView.updateListener.of((update) => {
					if (update.docChanged && !applyingExternal && !readonly) {
						lastUserEditAt = Date.now();
						const change = extractViewChange(update);
						onuseredit?.(change.fullText, change);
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
						fontFamily: 'var(--font-reading)',
						caretColor: 'var(--color-ink, var(--color-text))'
					},
					'.cm-cursor, .cm-dropCursor': {
						borderLeftColor: 'var(--color-ink, var(--color-text))',
						borderLeftWidth: '2px'
					},
					'&.cm-focused > .cm-scroller > .cm-selectionLayer .cm-selectionBackground, .cm-selectionBackground':
						{
							backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 22%, transparent)'
						},
					'.cm-distill-template-tip': {
						padding: '2px',
						backgroundColor: 'var(--color-surface)',
						border: '1px solid var(--color-border)',
						borderRadius: '6px',
						boxShadow: '0 4px 12px rgba(0, 0, 0, 0.14)'
					},
					'.cm-distill-template-btn': {
						border: 'none',
						background: 'transparent',
						color: 'var(--color-brand, #2563eb)',
						fontFamily: 'var(--font-body)',
						fontSize: '0.8rem',
						fontWeight: '600',
						padding: '4px 8px',
						cursor: 'pointer'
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
		const onScroll = () => {
			if (!view || !onscrollline || Date.now() < suppressScrollEmitUntil) return;
			const block = view.lineBlockAtHeight(view.scrollDOM.scrollTop + 16);
			const ln = view.state.doc.lineAt(block.from).number - 1;
			onscrollline(ln);
		};
		view.scrollDOM.addEventListener('scroll', onScroll, { passive: true });
		view.dispatch({
			effects: [setPreviewMetaEffect.of(previewMeta), setHighlightLinesEffect.of(highlightedLines)]
		});
		return () => {
			view?.scrollDOM.removeEventListener('scroll', onScroll);
		};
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
			// Never clobber the user's live buffer or selection mid-keystroke
			if (view.hasFocus && Date.now() - lastUserEditAt < 1200) return;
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
				<span
					class="status-pill"
					class:err={hasErrors}
					class:ok={!hasErrors && status === 'Verified'}
				>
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
		border: 1px solid var(--color-border-subtle, var(--color-border));
		border-radius: var(--radius-md);
		background: var(--color-surface);
		overflow: hidden;
		font-family: var(--font-reading);
	}

	.english-editor:focus-within:not(.readonly) {
		border-color: color-mix(in srgb, var(--color-brand) 45%, var(--color-border));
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
