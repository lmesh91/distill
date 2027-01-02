<script lang="ts">
	import { onDestroy, onMount } from 'svelte';
	import {
		drawSelection,
		EditorView,
		keymap,
		placeholder as cmPlaceholder
	} from '@codemirror/view';
	import { changeTo, viewChangeOf } from '$lib/editor/viewText';
	import type { ViewChange } from '$lib/document/hybridDocument';
	import { EditorState, Prec, type Line, type Text } from '@codemirror/state';
	import { nextLine } from '$lib/richText/markdown';
	import { defaultKeymap, indentLess, indentMore } from '@codemirror/commands';
	import { pastedText } from '$lib/editor/latex';
	import { leanUnicode, symbolOnTab } from '$lib/lean/unicode';
	import { inStyleOf } from '$lib/lean/messages';
	import { fixProvider, leanDiagnostics, setDiagnostics } from '$lib/lean/diagnostics';
	import { segmentsOfLine } from '$lib/math/notationRegistry';
	import type { Diagnostic, Suggestion } from '$lib/lean/client';
	import {
		livePreviewExtension,
		setHighlightLinesEffect,
		keepsStatements,
		previewMetaField,
		setPreviewMetaEffect,
		type LivePreviewMeta
	} from '$lib/editor/livePreview';
	import 'katex/dist/katex.min.css';
	import '$lib/styles/livePreview.css';
	import '$lib/styles/editorDiagnostics.css';
	import '$lib/styles/comments.css';
	import type { Verdict } from '$lib/document/status';
	import { indentAfter, keywordFor, settledIndent } from '$lib/editor/englishIndent';
	import { levels, setTrees, shownAgain } from '$lib/editor/levels';
	import { toLoad, type Fold, type ProofTree } from '$lib/document/levels';
	import type { DetailLoader } from '$lib/document/detailLoader';
	import { insertMenu } from '$lib/editor/insertMenu';
	import { cursorRow } from '$lib/editor/cursorRow';
	import { atomHover } from '$lib/editor/atomHover';

	let {
		code = '',
		verdict,
		readonly = false,
		previewMeta = { lineSteps: new Map() },
		highlightedLines = [],
		diagnostics = [],
		trees = [],
		details,
		placeholderText = 'Write a theorem and proof in English (e.g. "distill theorem ...")…',
		suggestionsFor,
		onuseredit,
		onlocked,
		onfold,
		oncursor,
		onhoverline,
		onscrollline,
		onundo,
		onredo
	}: {
		code?: string;
		/** Shown in a bar above the document. Without one, there is no bar. */
		verdict?: Verdict;
		readonly?: boolean;
		previewMeta?: LivePreviewMeta;
		highlightedLines?: number[];
		diagnostics?: Diagnostic[];
		placeholderText?: string;
		/** What the author can write instead, with places in this view. */
		suggestionsFor?: (diagnostic: Diagnostic) => Promise<Suggestion[]>;
		onuseredit?: (nextCode: string, change: ViewChange) => void;
		/** The author tried to change a statement that can only be changed in Lean. */
		onlocked?: () => void;
		oncursor?: (pos: { line: number; character: number }) => void;
		onhoverline?: (line: number | null) => void;
		onscrollline?: (line: number) => void;
		onundo?: () => void;
		onredo?: () => void;
	} & (
		| {
				/** The levels of detail of each proof. */
				trees: ProofTree[];
				/** The reader opens or closes something. */
				onfold: (fold: Fold) => void;
				/** Gets what is open and was not in Lean's answer. Nothing, as long as that answer is not about this text. */
				details: DetailLoader | undefined;
		  }
		| { trees?: undefined; onfold?: undefined; details?: undefined }
	) = $props();

	$effect(() => details?.load(toLoad(trees)));

	let host = $state<HTMLDivElement>();
	let view: EditorView | undefined;
	let applyingExternal = false;
	let suppressScrollEmitUntil = 0;
	let lastUserEditAt = 0;

	/** Write what Lean suggests, as if the author had typed it. */
	function applySuggestion(edView: EditorView, { range, newText }: Suggestion) {
		const at = ({ line, character }: Suggestion['range']['start']) =>
			edView.state.doc.line(line + 1).from + character;
		const from = at(range.start);
		edView.dispatch({
			changes: { from, to: at(range.end), insert: newText },
			selection: { anchor: from + newText.length },
			scrollIntoView: true
		});
		edView.focus();
	}

	/** A button for each suggestion. It does nothing once the text has changed. */
	async function fixesFor(edView: EditorView, diagnostic: Diagnostic) {
		const { doc } = edView.state;
		const sent = (diagnostic as Diagnostic & { asSent?: Diagnostic }).asSent ?? diagnostic;
		const found = (await suggestionsFor?.(sent)) ?? [];
		if (readonly || edView.state.doc !== doc) return [];
		const suggestions = found.map((s) => {
			const { from, to } = {
				from: doc.line(s.range.start.line + 1).from,
				to: doc.line(s.range.end.line + 1).to
			};
			const written = doc.sliceString(from, to);
			return { ...s, title: inStyleOf(written, s.title), newText: inStyleOf(written, s.newText) };
		});
		return suggestions.map((s) => ({
			title: s.title,
			shown: segmentsOfLine(s.title, s.range.start.line + 1),
			apply: () => {
				if (edView.state.doc === doc) applySuggestion(edView, s);
			}
		}));
	}

	/** The lines above `line`, up to the beginning of the last declaration but one: no more can matter for where it begins. */
	function linesAbove(line: Line, doc: Text): string[] {
		const found: string[] = [];
		for (let n = line.number - 1, seen = 0; n > 0 && seen < 2; n--) {
			const { text } = doc.line(n);
			found.unshift(text);
			if (/^distill\b/.test(text)) seen++;
		}
		return found;
	}

	/** Moves a line to where it belongs once its first word says that, as with `Case 2:` after the steps of the first case. */
	function settleWhileTyping(edView: EditorView, from: number, to: number, typed: string): boolean {
		if (readonly || typed.length !== 1 || from !== to || edView.composing) return false;
		const { doc } = edView.state;
		const line = doc.lineAt(from);
		if (from !== line.to || line.text.length > 40) return false;
		const above = linesAbove(line, doc);
		const written = line.text + typed;
		const indent = settledIndent(above, written.trimEnd()) ?? settledIndent(above, written);
		if (indent === null) return false;
		const next = ' '.repeat(indent) + written.trimStart();
		edView.dispatch({
			changes: { from: line.from, to: line.to, insert: next },
			selection: { anchor: line.from + next.length },
			userEvent: 'input.type',
			scrollIntoView: true
		});
		return true;
	}

	/** Backspace before the text of an indented line takes the line out one level. */
	function outdentOnBackspace(edView: EditorView): boolean {
		const { empty, head } = edView.state.selection.main;
		const line = edView.state.doc.lineAt(head);
		const before = line.text.slice(0, head - line.from);
		if (!empty || before.length < 2 || before.trim()) return false;
		return indentLess(edView);
	}

	/** Enter in a comment: a list or a table goes on with its next item, and ends if there is nothing in the last one. */
	function enterInText(edView: EditorView, line: Line, blockId: string): boolean {
		const { doc, selection } = edView.state;
		const { head } = selection.main;
		const { lineRoles } = edView.state.field(previewMetaField);
		let top = line.number;
		const isHere = (n: number) => {
			const role = lineRoles?.get(n - 1);
			return role?.kind === 'prose' && role.blockId === blockId;
		};
		while (top > 1 && isHere(top - 1)) top--;
		const above = doc.sliceString(doc.line(top).from, line.to).split('\n');
		const { insert, replacesLine } = nextLine(above, head - line.from);
		const from = replacesLine ? line.from : head;
		edView.dispatch({
			changes: { from, to: head, insert },
			selection: { anchor: from + insert.length },
			scrollIntoView: true
		});
		return true;
	}

	/** Automatic indentation on Enter: continues at proof depth and auto-indents nested structures. */
	function handleSmartEnter(edView: EditorView): boolean {
		const sel = edView.state.selection.main;
		if (!sel.empty) return false;
		const line = edView.state.doc.lineAt(sel.from);
		const text = line.text;
		const role = edView.state.field(previewMetaField).lineRoles?.get(line.number - 1);
		if (role?.kind === 'prose') return enterInText(edView, line, role.blockId);
		const above = linesAbove(line, edView.state.doc);
		const before = text.slice(0, sel.from - line.from);
		// `proof` is only known to be the whole line now.
		const written = (sel.from === line.to && keywordFor(above, before)) || before;
		const settled = settledIndent(above, written);
		const kept = settled === null ? written : ' '.repeat(settled) + written.trimStart();
		const insert = `\n${' '.repeat(indentAfter(kept, text.slice(sel.from - line.from)))}`;
		edView.dispatch({
			changes: [
				...(kept === before ? [] : [{ from: line.from, to: sel.from, insert: kept }]),
				{ from: sel.from, to: sel.to, insert }
			],
			selection: { anchor: line.from + kept.length + insert.length },
			scrollIntoView: true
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
		view.dispatch({
			changes: changeTo(cur, next),
			annotations: shownAgain.of(true),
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
		const settling = EditorView.inputHandler.of(settleWhileTyping);
		const sharedHistoryKeymap = Prec.highest(
			keymap.of([
				{
					key: 'Tab',
					run: (v) => !readonly && indentMore(v),
					shift: (v) => !readonly && indentLess(v)
				},
				{ key: 'Backspace', run: (v) => !readonly && outdentOnBackspace(v) },
				{
					key: 'Enter',
					run: (v) => !readonly && handleSmartEnter(v)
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

		const keepStatements = EditorState.changeFilter.of((tr) => {
			if (applyingExternal) return true;
			const meta = tr.startState.field(previewMetaField);
			let isAllowed = true;
			tr.changes.iterChanges((from, to, _fromB, _toB, inserted) => {
				const change = { from, to, inserted: inserted.toString() };
				isAllowed &&= keepsStatements(meta, tr.startState.doc, change);
			});
			if (!isAllowed) onlocked?.();
			return isAllowed;
		});

		const state = EditorState.create({
			doc: code,
			extensions: [
				keepStatements,
				drawSelection(),
				symbolOnTab,
				insertMenu,
				levels((fold) => {
					isFolding = fold.kind !== 'enter';
					onfold?.(fold);
				}).extension,
				settling,
				sharedHistoryKeymap,
				cursorRow(),
				keymap.of(defaultKeymap),
				EditorView.lineWrapping,
				EditorState.readOnly.of(readonly),
				// `readOnly` only keeps the keyboard out. Nothing else changes the text either, but the page itself.
				EditorState.changeFilter.of((tr) => !readonly || tr.annotation(shownAgain) === true),
				EditorView.editable.of(!readonly),
				leanUnicode(),
				EditorView.clipboardInputFilter.of((text, state) => {
					const { from } = state.selection.main;
					const doc = state.doc.toString();
					const isTaken = (title: string) =>
						doc.split('\n').some((line) => line.replace(/^\s*distill \w+ /, '').trim() === title);
					const line = state.doc.lineAt(from);
					const role = state.field(previewMetaField).lineRoles?.get(line.number - 1)?.kind;
					const isOutside = !role || role === 'prose' || role === 'preamble';
					const before = state.doc.sliceString(line.from, from);
					return pastedText(text, before, isTaken, isOutside && !/^\s/.test(before));
				}),
				livePreviewExtension(true),
				atomHover,
				leanDiagnostics(),
				fixProvider.of((diagnostic) => (view ? fixesFor(view, diagnostic) : Promise.resolve([]))),
				cmPlaceholder(placeholderText),
				hoverTracker,
				EditorView.updateListener.of((update) => {
					if (update.docChanged && !applyingExternal && !readonly) {
						lastUserEditAt = Date.now();
						const change = viewChangeOf(update);
						onuseredit?.(change.fullText, change);
					}
					// Text that comes from the document does not move the author, who can be in the other view.
					const isOwn = !applyingExternal || update.view.hasFocus;
					if (isOwn && (update.selectionSet || update.docChanged)) {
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
					'.cm-distill-template-btn[role="option"]': {
						display: 'block',
						width: '100%',
						minWidth: '8rem',
						textAlign: 'left',
						borderRadius: '4px',
						color: 'var(--color-text)'
					},
					'.cm-distill-template-btn:hover, .cm-distill-template-btn[aria-selected="true"]': {
						backgroundColor: 'var(--color-brand-soft)'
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
			const { doc } = view.state;
			const styled = diags.map((d) => {
				const last = Math.min(d.range.end?.line ?? d.range.start.line, d.range.start.line + 20);
				const from = doc.line(Math.min(d.range.start.line + 1, doc.lines)).from;
				const written = doc.sliceString(from, doc.line(Math.min(last + 1, doc.lines)).to);
				return { ...d, message: inStyleOf(written, d.message), asSent: d };
			});
			view.dispatch({ effects: setDiagnostics.of(styled) });
		}
	});

	$effect(() => {
		if (!view) return;
		if (code !== view.state.doc.toString()) {
			// Never clobber the user's live buffer or selection mid-keystroke. The text comes when they pause.
			const wait = view.hasFocus ? lastUserEditAt + 1200 - Date.now() : 0;
			if (wait > 0) {
				const timer = setTimeout(() => setDisplayedCode(code), wait);
				return () => clearTimeout(timer);
			}
			setDisplayedCode(code);
		}
	});

	$effect(() => {
		if (!view) return;
		view.dispatch({ effects: setPreviewMetaEffect.of(previewMeta) });
	});

	/** The reader has opened or closed something, and looks at that and not at the cursor. */
	let isFolding = false;
	$effect(() => {
		const next = trees;
		if (!view) return;
		// What Lean adds above the line that somebody types in would move it away from under their eyes.
		const at = () => view!.coordsAtPos(view!.state.selection.main.head)?.top;
		const before = view.hasFocus && !isFolding ? at() : undefined;
		isFolding = false;
		view.dispatch({ effects: setTrees.of(next) });
		const after = before === undefined ? undefined : at();
		if (after !== undefined) view.scrollDOM.scrollTop += after - before!;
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
	{#if verdict}
		<div class="chrome-header">
			<div class="header-left">
				<span class="title">Document</span>
				<span class="status-pill" class:err={verdict.hasErrors} class:ok={verdict.hybridVerified}>
					{verdict.hybridVerified ? '✓ Verified' : verdict.toolbarStatus}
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
