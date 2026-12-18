<script lang="ts">
	import { onMount, tick, untrack } from 'svelte';
	import {
		cleanMathLiveLatex,
		extractTrailingMathTrigger,
		makeSegmentId,
		normalizeSegments,
		parseToSegments,
		serializeSegments,
		type RichMathSegment
	} from '$lib/math/richMathSegments';

	/**
	 * Genuine Desmos-style inline interactive math + English editor powered by MathLive.
	 *
	 * Renders mathematical expressions directly in typeset, editable `<math-field>` elements
	 * inline within the surrounding English sentence — no separate preview underneath.
	 *
	 * Interactions:
	 * - Type ordinary English anywhere.
	 * - Type `$`, press `Ctrl+M` / `Cmd+M`, type a LaTeX command like `\in ` + Space, or click
	 *   the subtle `+ math` button to insert an inline typeset `<math-field>` right at the cursor.
	 * - Arrow keys move seamlessly into and out of inline math expressions and through nested
	 *   subscripts, superscripts, parentheses, and fractions.
	 * - Click directly inside any existing typeset expression to edit it in place.
	 * - Supports multiple independent math expressions, copy/paste, and undo/redo.
	 */
	let {
		value = $bindable(''),
		placeholder = 'Write a proof step in English (press $ or type \\in for inline math)',
		disabled = false,
		autofocus = false,
		multiline = false,
		ariaLabel = 'English proof step',
		onsubmit,
		oncancel
	}: {
		value?: string;
		placeholder?: string;
		disabled?: boolean;
		autofocus?: boolean;
		multiline?: boolean;
		ariaLabel?: string;
		onsubmit?: (value: string) => void;
		oncancel?: () => void;
	} = $props();

	let segments = $state<RichMathSegment[]>(parseToSegments(value));
	let mathliveReady = $state(false);
	let focused = $state(false);
	let paletteOpen = $state(false);
	let lastFocusedSegId = $state<string | null>(null);
	let allSelected = $state(false);
	let pendingMathFocus: { segId: string; buffered: string; closedByDollar: boolean } | null = null;

	function clearAllSegments() {
		pushUndoSnapshot(true);
		allSelected = false;
		const freshId = makeSegmentId('text');
		segments = [{ id: freshId, kind: 'text', value: '' }];
		emitValue();
		void tick().then(() => {
			const el = textEls.get(freshId);
			if (el) {
				el.textContent = '';
				el.focus();
			}
		});
	}

	// DOM element maps (non-reactive to avoid Svelte effect cycles)
	const textEls = new Map<string, HTMLSpanElement>();
	const mathEls = new Map<string, HTMLElement & MathFieldLike>();

	type MathFieldLike = {
		value: string;
		getValue: (format?: string) => string;
		setValue: (v: string, opts?: { silenceNotifications?: boolean }) => void;
		executeCommand: (cmd: string | [string, ...unknown[]]) => boolean;
		focus: () => void;
		inlineShortcuts: Record<string, string>;
		smartFence: boolean;
		smartSuperscript: boolean;
		smartMode?: boolean;
		mathVirtualKeyboardPolicy: string;
		menuItems: unknown[];
		position: number;
		lastOffset: number;
	};

	const QUICK_SYMBOLS: { label: string; latex: string; title: string }[] = [
		{ label: '∈', latex: '\\in ', title: 'element of (\\in)' },
		{ label: '∉', latex: '\\notin ', title: 'not an element of (\\notin)' },
		{ label: '⊆', latex: '\\subseteq ', title: 'subset of (\\subseteq)' },
		{ label: '∩', latex: '\\cap ', title: 'intersection (\\cap)' },
		{ label: '∪', latex: '\\cup ', title: 'union (\\cup)' },
		{ label: '=', latex: '= ', title: 'equals' },
		{ label: '≠', latex: '\\neq ', title: 'not equal (\\neq)' },
		{ label: '∧', latex: '\\land ', title: 'and (\\land)' },
		{ label: '∨', latex: '\\lor ', title: 'or (\\lor)' },
		{ label: '¬', latex: '\\neg ', title: 'not (\\neg)' },
		{ label: '→', latex: '\\to ', title: 'implies (\\to)' },
		{ label: '↔', latex: '\\iff ', title: 'if and only if (\\iff)' },
		{ label: '∀', latex: '\\forall ', title: 'for all (\\forall)' },
		{ label: '∃', latex: '\\exists ', title: 'there exists (\\exists)' },
		{ label: '{x | …}', latex: '\\{x \\mid #0\\}', title: 'set builder notation' }
	];

	// Local undo / redo history of segment snapshots
	type Snapshot = { segments: RichMathSegment[]; value: string };
	let undoStack: Snapshot[] = [];
	let redoStack: Snapshot[] = [];
	let lastSnapshotTime = 0;

	function cloneSegments(segs: RichMathSegment[]): RichMathSegment[] {
		return segs.map((s) => ({ ...s }));
	}

	function pushUndoSnapshot(force = false) {
		const now = Date.now();
		if (!force && now - lastSnapshotTime < 450 && undoStack.length > 0) return;
		const curVal = serializeSegments(segments);
		if (undoStack.length > 0 && undoStack[undoStack.length - 1].value === curVal) return;
		undoStack.push({ segments: cloneSegments(segments), value: curVal });
		if (undoStack.length > 80) undoStack.shift();
		redoStack = [];
		lastSnapshotTime = now;
	}

	function performUndo() {
		if (undoStack.length === 0) return;
		const currentSnap: Snapshot = {
			segments: cloneSegments(segments),
			value: serializeSegments(segments)
		};
		const prev = undoStack.pop()!;
		redoStack.push(currentSnap);
		segments = cloneSegments(prev.segments);
		value = prev.value;
		syncTextDomFromSegments();
	}

	function performRedo() {
		if (redoStack.length === 0) return;
		const currentSnap: Snapshot = {
			segments: cloneSegments(segments),
			value: serializeSegments(segments)
		};
		const next = redoStack.pop()!;
		undoStack.push(currentSnap);
		segments = cloneSegments(next.segments);
		value = next.value;
		syncTextDomFromSegments();
	}

	function syncTextDomFromSegments() {
		for (const seg of segments) {
			if (seg.kind === 'text') {
				const el = textEls.get(seg.id);
				if (el && el.textContent !== seg.value) {
					el.textContent = seg.value;
				}
			} else {
				const mf = mathEls.get(seg.id);
				if (mf && cleanMathLiveLatex(mf.value) !== cleanMathLiveLatex(seg.value)) {
					mf.setValue(seg.value, { silenceNotifications: true });
				}
			}
		}
	}

	// Sync external `value` prop changes without clobbering active typing/focus
	$effect(() => {
		const ext = value;
		const currentSerialized = untrack(() => serializeSegments(segments));
		if (ext !== currentSerialized) {
			segments = parseToSegments(ext);
			void tick().then(() => syncTextDomFromSegments());
		}
	});

	const isEmpty = $derived(
		segments.every((s) => (s.kind === 'text' ? s.value.length === 0 : s.value.trim().length === 0))
	);

	onMount(async () => {
		// Dynamically import MathLive on the client only (custom elements are browser-only)
		const ml = await import('mathlive');
		if (ml.MathfieldElement) {
			ml.MathfieldElement.soundsDirectory = null;
			ml.MathfieldElement.fontsDirectory = null;
		}
		mathliveReady = true;
		await tick();
		syncTextDomFromSegments();
		if (autofocus) {
			focusLastSegment();
		}
	});

	function emitValue() {
		value = serializeSegments(segments);
	}

	function configureMathField(el: HTMLElement & MathFieldLike, seg: RichMathSegment) {
		el.mathVirtualKeyboardPolicy = 'manual';
		el.smartFence = false;
		el.smartSuperscript = false;
		el.smartMode = false;
		el.menuItems = [];
		el.inlineShortcuts = {
			...(el.inlineShortcuts ?? {}),
			in: '\\in ',
			notin: '\\notin ',
			sub: '\\subseteq ',
			subseteq: '\\subseteq ',
			cap: '\\cap ',
			inter: '\\cap ',
			cup: '\\cup ',
			union: '\\cup ',
			and: '\\land ',
			or: '\\lor ',
			not: '\\neg ',
			'->': '\\to ',
			'<->': '\\iff ',
			'!=': '\\neq ',
			forall: '\\forall ',
			exists: '\\exists ',
			empty: '\\emptyset ',
			emptyset: '\\emptyset ',
			setminus: '\\setminus ',
			mid: '\\mid '
		};
		if (el.value !== seg.value) {
			el.setValue(seg.value, { silenceNotifications: true });
		}
	}

	function textSegAction(node: HTMLSpanElement, segId: string) {
		textEls.set(segId, node);
		const seg = segments.find((s) => s.id === segId);
		if (seg && node.textContent !== seg.value) {
			node.textContent = seg.value;
		}
		return {
			destroy() {
				textEls.delete(segId);
			}
		};
	}

	function mathSegAction(node: HTMLElement, segId: string) {
		const mf = node as HTMLElement & MathFieldLike;
		mathEls.set(segId, mf);
		const seg = segments.find((s) => s.id === segId);
		if (seg) {
			configureMathField(mf, seg);
		}
		const onInput = () => {
			pushUndoSnapshot(false);
			const idx = segments.findIndex((s) => s.id === segId);
			if (idx >= 0) {
				segments[idx] = { ...segments[idx], value: mf.value };
				emitValue();
			}
		};
		const onMoveOut = (ev: Event) => {
			const custom = ev as CustomEvent<{ direction: string }>;
			const dir = custom.detail?.direction;
			const idx = segments.findIndex((s) => s.id === segId);
			if (idx < 0) return;
			if (dir === 'forward' || dir === 'downward') {
				focusTextAt(idx + 1, 0);
			} else if (dir === 'backward' || dir === 'upward') {
				focusTextAt(idx - 1, 'end');
			}
		};
		const onFocusIn = () => {
			focused = true;
			lastFocusedSegId = segId;
		};
		const onKeydown = (ev: KeyboardEvent) => {
			ev.stopPropagation();
			if ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'z') {
				ev.preventDefault();
				if (ev.shiftKey) performRedo();
				else performUndo();
				return;
			}
			if ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'y') {
				ev.preventDefault();
				performRedo();
				return;
			}
			if (ev.key === '$' || (ev.key === 'Tab' && !ev.shiftKey)) {
				ev.preventDefault();
				const idx = segments.findIndex((s) => s.id === segId);
				if (idx >= 0) focusTextAt(idx + 1, 0);
				return;
			}
			if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'a') {
				ev.preventDefault();
				allSelected = true;
				return;
			}
			if (allSelected) {
				if (ev.key === 'Backspace' || ev.key === 'Delete') {
					ev.preventDefault();
					clearAllSegments();
					return;
				}
				if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'c') {
					ev.preventDefault();
					void navigator.clipboard?.writeText(serializeSegments(segments));
					return;
				}
				if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'x') {
					ev.preventDefault();
					void navigator.clipboard?.writeText(serializeSegments(segments));
					clearAllSegments();
					return;
				}
				if (!ev.ctrlKey && !ev.metaKey) {
					allSelected = false;
				}
			}
			if (ev.key === 'Backspace' && mf.value.trim() === '') {
				ev.preventDefault();
				removeMathSegment(segId);
				return;
			}
			if (ev.key === 'Enter') {
				if (multiline && !ev.metaKey && !ev.ctrlKey) {
					ev.preventDefault();
					const idx = segments.findIndex((s) => s.id === segId);
					if (idx >= 0) focusTextAt(idx + 1, 0);
				} else if (!ev.shiftKey) {
					ev.preventDefault();
					submitCurrent();
				}
				return;
			}
			if (ev.key === 'Escape') {
				ev.preventDefault();
				paletteOpen = false;
				oncancel?.();
			}
		};

		const onPaste = (ev: ClipboardEvent) => {
			const pasted = ev.clipboardData?.getData('text/plain');
			if (!pasted || !pasted.includes('$')) return;
			ev.preventDefault();
			pushUndoSnapshot(true);
			const idx = segments.findIndex((s) => s.id === segId);
			if (idx < 0) return;
			const parsed = parseToSegments(pasted);
			const next = [...segments];
			next.splice(idx, 1, ...parsed);
			segments = normalizeSegments(next);
			emitValue();
			void tick().then(() => syncTextDomFromSegments());
		};

		node.addEventListener('input', onInput);
		node.addEventListener('move-out', onMoveOut);
		node.addEventListener('focusin', onFocusIn);
		node.addEventListener('keydown', onKeydown);
		node.addEventListener('paste', onPaste);

		return {
			destroy() {
				node.removeEventListener('input', onInput);
				node.removeEventListener('move-out', onMoveOut);
				node.removeEventListener('focusin', onFocusIn);
				node.removeEventListener('keydown', onKeydown);
				node.removeEventListener('paste', onPaste);
				mathEls.delete(segId);
			}
		};
	}

	function setCaretInTextSpan(el: HTMLSpanElement, offset: number | 'end') {
		el.focus();
		const textNode = el.firstChild;
		const sel = window.getSelection();
		if (!sel) return;
		const range = document.createRange();
		if (textNode && textNode.nodeType === Node.TEXT_NODE) {
			const len = textNode.textContent?.length ?? 0;
			const pos = offset === 'end' ? len : Math.max(0, Math.min(offset, len));
			range.setStart(textNode, pos);
			range.collapse(true);
		} else {
			range.selectNodeContents(el);
			range.collapse(offset !== 'end');
		}
		sel.removeAllRanges();
		sel.addRange(range);
	}

	function getCaretOffsetInSpan(el: HTMLSpanElement): number {
		const sel = window.getSelection();
		if (!sel || sel.rangeCount === 0) return el.textContent?.length ?? 0;
		const range = sel.getRangeAt(0);
		if (!el.contains(range.startContainer)) return el.textContent?.length ?? 0;
		const pre = range.cloneRange();
		pre.selectNodeContents(el);
		pre.setEnd(range.startContainer, range.startOffset);
		return pre.toString().length;
	}

	async function focusTextAt(index: number, offset: number | 'end') {
		await tick();
		const seg = segments[index];
		if (!seg || seg.kind !== 'text') return;
		const el = textEls.get(seg.id);
		if (el) {
			lastFocusedSegId = seg.id;
			setCaretInTextSpan(el, offset);
		}
	}

	async function focusMathAt(index: number, at: 'start' | 'end') {
		await tick();
		const seg = segments[index];
		if (!seg || seg.kind !== 'math') return;
		const mf = mathEls.get(seg.id);
		if (mf) {
			lastFocusedSegId = seg.id;
			mf.focus();
			try {
				mf.executeCommand(at === 'start' ? 'moveToMathfieldStart' : 'moveToMathfieldEnd');
			} catch {
				// MathLive may not be upgraded yet
			}
		}
	}

	function focusLastSegment() {
		const lastIdx = segments.length - 1;
		if (lastIdx >= 0) {
			void focusTextAt(lastIdx, 'end');
		}
	}

	async function insertMathAtTextSegment(
		segIndex: number,
		splitOffset: number,
		initialLatex = '',
		overrideBefore?: string
	) {
		pushUndoSnapshot(true);
		const cur = segments[segIndex];
		if (!cur || cur.kind !== 'text') return;
		const before = overrideBefore ?? cur.value.slice(0, splitOffset);
		const after = cur.value.slice(splitOffset);
		const mathId = makeSegmentId('math');
		const afterId = makeSegmentId('text');

		pendingMathFocus = { segId: mathId, buffered: '', closedByDollar: false };
		const next = [...segments];
		next.splice(
			segIndex,
			1,
			{ id: cur.id, kind: 'text', value: before },
			{ id: mathId, kind: 'math', value: initialLatex },
			{ id: afterId, kind: 'text', value: after }
		);
		segments = normalizeSegments(next);
		emitValue();
		await tick();
		syncTextDomFromSegments();

		const pending = pendingMathFocus?.segId === mathId ? pendingMathFocus : null;
		if (pending) pendingMathFocus = null;

		const newMathIdx = segments.findIndex((s) => s.id === mathId);
		if (newMathIdx >= 0) {
			const mf = mathEls.get(mathId);
			if (pending && pending.buffered.length > 0) {
				const combined = initialLatex + pending.buffered;
				segments[newMathIdx] = { ...segments[newMathIdx], value: combined };
				if (mf) {
					mf.setValue(combined, { silenceNotifications: true });
				}
				emitValue();
			}
			if (pending?.closedByDollar) {
				await focusTextAt(newMathIdx + 1, 0);
			} else if (mf) {
				lastFocusedSegId = mathId;
				mf.focus();
				try {
					mf.executeCommand('moveToMathfieldEnd');
				} catch {
					// MathLive may not be upgraded yet
				}
			} else {
				await focusMathAt(newMathIdx, 'end');
			}
		}
	}

	async function removeMathSegment(mathSegId: string) {
		pushUndoSnapshot(true);
		const idx = segments.findIndex((s) => s.id === mathSegId);
		if (idx < 0) return;
		const prevText = segments[idx - 1];
		const nextText = segments[idx + 1];
		const mergeOffset = prevText?.kind === 'text' ? prevText.value.length : 0;
		const mergedId = prevText?.id ?? makeSegmentId('text');
		const mergedVal =
			(prevText?.kind === 'text' ? prevText.value : '') +
			(nextText?.kind === 'text' ? nextText.value : '');

		const next = [...segments];
		const start = Math.max(0, idx - 1);
		const count = (prevText ? 1 : 0) + 1 + (nextText ? 1 : 0);
		next.splice(start, count, { id: mergedId, kind: 'text', value: mergedVal });
		segments = normalizeSegments(next);
		emitValue();
		await tick();
		syncTextDomFromSegments();
		const targetIdx = segments.findIndex((s) => s.id === mergedId);
		if (targetIdx >= 0) {
			await focusTextAt(targetIdx, mergeOffset);
		}
	}

	function handleTextInput(segId: string, ev: Event) {
		pushUndoSnapshot(false);
		const el = ev.currentTarget as HTMLSpanElement;
		const txt = el.textContent ?? '';
		const idx = segments.findIndex((s) => s.id === segId);
		if (idx >= 0) {
			segments[idx] = { ...segments[idx], value: txt };
			emitValue();
		}
	}

	function handleTextPaste(segId: string, ev: ClipboardEvent) {
		const pasted = ev.clipboardData?.getData('text/plain');
		if (!pasted) return;
		ev.preventDefault();
		pushUndoSnapshot(true);
		const idx = segments.findIndex((s) => s.id === segId);
		if (idx < 0) return;
		const el = textEls.get(segId);
		const offset = el ? getCaretOffsetInSpan(el) : segments[idx].value.length;
		const before = segments[idx].value.slice(0, offset);
		const after = segments[idx].value.slice(offset);

		if (pasted.includes('$')) {
			const parsed = parseToSegments(before + pasted + after);
			const next = [...segments];
			next.splice(idx, 1, ...parsed);
			segments = normalizeSegments(next);
			emitValue();
			void tick().then(() => syncTextDomFromSegments());
		} else {
			const nextVal = before + pasted + after;
			segments[idx] = { ...segments[idx], value: nextVal };
			emitValue();
			void tick().then(() => {
				syncTextDomFromSegments();
				if (el) setCaretInTextSpan(el, before.length + pasted.length);
			});
		}
	}

	function handleTextKeydown(segId: string, ev: KeyboardEvent) {
		ev.stopPropagation();
		if (disabled) return;
		if (pendingMathFocus !== null) {
			if (!ev.ctrlKey && !ev.metaKey && !ev.altKey && ev.key.length === 1) {
				ev.preventDefault();
				if (ev.key === '$') {
					pendingMathFocus.closedByDollar = true;
				} else {
					pendingMathFocus.buffered += ev.key;
				}
				return;
			}
			if (ev.key === 'Backspace' && pendingMathFocus.buffered.length > 0) {
				ev.preventDefault();
				pendingMathFocus.buffered = pendingMathFocus.buffered.slice(0, -1);
				return;
			}
		}
		const idx = segments.findIndex((s) => s.id === segId);
		if (idx < 0) return;
		const el = ev.currentTarget as HTMLSpanElement;
		const offset = getCaretOffsetInSpan(el);
		const len = (el.textContent ?? '').length;

		if ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'z') {
			ev.preventDefault();
			if (ev.shiftKey) performRedo();
			else performUndo();
			return;
		}
		if ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'y') {
			ev.preventDefault();
			performRedo();
			return;
		}

		// `$` or `Ctrl+M` / `Cmd+M` inserts an inline MathLive field right at the caret
		if (ev.key === '$' || ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === 'm')) {
			ev.preventDefault();
			void insertMathAtTextSegment(idx, offset, '');
			return;
		}

		// Space after a LaTeX command in prose (e.g. `Let x \in `) converts to inline typeset math!
		if (ev.key === ' ') {
			const before = (el.textContent ?? '').slice(0, offset);
			const trigger = extractTrailingMathTrigger(before);
			if (trigger) {
				ev.preventDefault();
				void insertMathAtTextSegment(idx, offset, trigger.initialLatex, trigger.textBefore);
				return;
			}
		}

		// Seamless arrow navigation into adjacent `<math-field>`
		if (ev.key === 'ArrowRight' && offset >= len && idx + 1 < segments.length) {
			ev.preventDefault();
			void focusMathAt(idx + 1, 'start');
			return;
		}
		if (ev.key === 'ArrowLeft' && offset === 0 && idx - 1 >= 0) {
			ev.preventDefault();
			void focusMathAt(idx - 1, 'end');
			return;
		}
		if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'a') {
			ev.preventDefault();
			allSelected = true;
			return;
		}
		if (allSelected) {
			if (ev.key === 'Backspace' || ev.key === 'Delete') {
				ev.preventDefault();
				clearAllSegments();
				return;
			}
			if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'c') {
				ev.preventDefault();
				void navigator.clipboard?.writeText(serializeSegments(segments));
				return;
			}
			if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'x') {
				ev.preventDefault();
				void navigator.clipboard?.writeText(serializeSegments(segments));
				clearAllSegments();
				return;
			}
			if (!ev.ctrlKey && !ev.metaKey && !ev.altKey && ev.key.length === 1) {
				allSelected = false;
			} else if (ev.key.startsWith('Arrow') || ev.key === 'Escape') {
				allSelected = false;
			}
		}
		if (ev.key === 'Backspace' && offset === 0 && idx - 1 >= 0) {
			const prevSeg = segments[idx - 1];
			if (prevSeg?.kind === 'math') {
				ev.preventDefault();
				if (prevSeg.value.trim() === '') {
					void removeMathSegment(prevSeg.id);
				} else {
					void focusMathAt(idx - 1, 'end');
				}
				return;
			}
		}

		if (ev.key === 'Enter') {
			if (multiline && !ev.metaKey && !ev.ctrlKey) {
				// Allow newline in multiline prose
				return;
			}
			if (!ev.shiftKey) {
				ev.preventDefault();
				submitCurrent();
			}
		} else if (ev.key === 'Escape') {
			ev.preventDefault();
			paletteOpen = false;
			oncancel?.();
		}
	}

	function submitCurrent() {
		const trimmed = serializeSegments(segments).trim();
		if (trimmed && !disabled) {
			paletteOpen = false;
			onsubmit?.(trimmed);
		}
	}

	function insertQuickSymbol(latex: string) {
		paletteOpen = false;
		// If currently focused inside a math field, insert right there
		if (lastFocusedSegId) {
			const mf = mathEls.get(lastFocusedSegId);
			if (mf) {
				pushUndoSnapshot(true);
				mf.focus();
				mf.executeCommand(['insert', latex]);
				const idx = segments.findIndex((s) => s.id === lastFocusedSegId);
				if (idx >= 0) {
					segments[idx] = { ...segments[idx], value: mf.value };
					emitValue();
				}
				return;
			}
			const textIdx = segments.findIndex((s) => s.id === lastFocusedSegId && s.kind === 'text');
			if (textIdx >= 0) {
				const el = textEls.get(lastFocusedSegId);
				const offset = el ? getCaretOffsetInSpan(el) : segments[textIdx].value.length;
				void insertMathAtTextSegment(textIdx, offset, latex);
				return;
			}
		}
		const lastIdx = segments.length - 1;
		if (lastIdx >= 0 && segments[lastIdx].kind === 'text') {
			void insertMathAtTextSegment(lastIdx, segments[lastIdx].value.length, latex);
		}
	}

	function handleSurfaceClick(ev: MouseEvent) {
		ev.stopPropagation();
		if (disabled) return;
		const target = ev.target as HTMLElement;
		if (target.closest('math-field') || target.closest('.prose-seg') || target.closest('.math-tools')) {
			return;
		}
		focusLastSegment();
	}
</script>

<div
	class="rich-math-wrap"
	class:is-focused={focused}
	class:is-all-selected={allSelected}
	class:is-disabled={disabled}
	class:is-multiline={multiline}
>
	<!-- svelte-ignore a11y_click_events_have_key_events -->
	<!-- svelte-ignore a11y_no_static_element_interactions -->
	<div
		class="rich-math-surface"
		role="group"
		aria-label={ariaLabel}
		onclick={handleSurfaceClick}
		onfocusout={(e) => {
			const next = e.relatedTarget as Node | null;
			if (!next || !(e.currentTarget as HTMLElement).parentElement?.contains(next)) {
				focused = false;
				paletteOpen = false;
			}
		}}
	>
		{#if isEmpty && !focused}
			<span class="surface-placeholder" aria-hidden="true">{placeholder}</span>
		{/if}

		{#each segments as seg (seg.id)}
			{#if seg.kind === 'text'}
				<span
					use:textSegAction={seg.id}
					class="prose-seg"
					contenteditable={!disabled}
					role="textbox"
					aria-label={ariaLabel}
					tabindex={disabled ? -1 : 0}
					spellcheck="true"
					onfocus={() => {
						focused = true;
						lastFocusedSegId = seg.id;
					}}
					oninput={(e) => handleTextInput(seg.id, e)}
					onpaste={(e) => handleTextPaste(seg.id, e)}
					onkeydown={(e) => handleTextKeydown(seg.id, e)}
				></span>
			{:else if mathliveReady}
				<math-field
					use:mathSegAction={seg.id}
					class="math-seg"
					aria-label="Mathematical expression"
					read-only={disabled ? true : undefined}
				></math-field>
			{:else}
				<span class="math-fallback">{seg.value}</span>
			{/if}
		{/each}
	</div>

	{#if !disabled}
		<div class="math-tools">
			<button
				type="button"
				class="math-insert-btn"
				title="Insert math symbol or expression (or type $)"
				aria-label="Insert math symbol"
				aria-expanded={paletteOpen}
				onmousedown={(e) => e.preventDefault()}
				onclick={(e) => {
					e.stopPropagation();
					paletteOpen = !paletteOpen;
				}}
			>
				∈
			</button>
			{#if paletteOpen}
				<div class="symbol-popover" role="toolbar" aria-label="Mathematical symbols">
					{#each QUICK_SYMBOLS as sym (sym.label)}
						<button
							type="button"
							class="sym-btn"
							title={sym.title}
							onmousedown={(e) => e.preventDefault()}
							onclick={(e) => {
								e.stopPropagation();
								insertQuickSymbol(sym.latex);
							}}
						>
							{sym.label}
						</button>
					{/each}
				</div>
			{/if}
		</div>
	{/if}
</div>

<style>
	.rich-math-wrap {
		position: relative;
		display: flex;
		align-items: flex-start;
		gap: 4px;
		flex: 1;
		min-width: 0;
		padding: 0.3rem 0.45rem;
		border: 1px solid transparent;
		border-bottom-color: var(--color-border);
		border-radius: var(--radius-sm);
		background: transparent;
		transition:
			border-color 120ms ease,
			background-color 120ms ease,
			box-shadow 120ms ease;
	}

	.rich-math-wrap:hover:not(.is-disabled) {
		border-color: var(--color-border);
		background: var(--color-surface);
	}

	.rich-math-wrap.is-focused {
		border-color: var(--color-accent, var(--color-brand));
		background: var(--color-surface);
		box-shadow: 0 0 0 2px color-mix(in srgb, var(--color-accent, var(--color-brand)) 14%, transparent);
	}

	.rich-math-wrap.is-all-selected .rich-math-surface {
		background: color-mix(in srgb, var(--color-brand, #3b82f6) 14%, transparent);
		border-radius: 3px;
	}

	.rich-math-wrap.is-disabled {
		opacity: 0.65;
		cursor: not-allowed;
	}

	.rich-math-surface {
		position: relative;
		flex: 1;
		min-width: 0;
		min-height: 1.55em;
		font-family: var(--font-prose);
		font-size: var(--text-md, 0.98rem);
		line-height: 1.65;
		color: var(--color-text);
		cursor: text;
		word-break: break-word;
	}

	.is-multiline .rich-math-surface {
		min-height: 3.4em;
		white-space: pre-wrap;
	}

	.surface-placeholder {
		position: absolute;
		left: 0;
		top: 0;
		pointer-events: none;
		color: var(--color-text-muted);
		font-style: italic;
		white-space: nowrap;
		overflow: hidden;
		text-overflow: ellipsis;
		max-width: 100%;
	}

	.prose-seg {
		display: inline;
		outline: none;
		min-width: 1px;
		white-space: pre-wrap;
	}

	.math-seg {
		display: inline-block;
		vertical-align: baseline;
		min-width: 1.3em;
		margin: 0 2px;
		padding: 0 4px;
		border: 1px solid transparent;
		border-radius: 4px;
		background: color-mix(in srgb, var(--color-brand, #3b82f6) 6%, transparent);
		color: var(--color-text);
		font-size: 1em;
		line-height: 1.3;
		--caret-color: var(--color-brand, #3b82f6);
		--selection-background-color: color-mix(in srgb, var(--color-brand, #3b82f6) 22%, transparent);
		--contains-highlight-background-color: color-mix(
			in srgb,
			var(--color-brand, #3b82f6) 10%,
			transparent
		);
	}

	.math-seg:focus-within {
		border-color: color-mix(in srgb, var(--color-brand, #3b82f6) 55%, transparent);
		background: color-mix(in srgb, var(--color-brand, #3b82f6) 10%, transparent);
		outline: none;
	}

	.math-seg::part(virtual-keyboard-toggle),
	.math-seg::part(menu-toggle) {
		display: none;
	}

	.math-fallback {
		display: inline-block;
		padding: 0 4px;
		font-style: italic;
		color: var(--color-text-muted);
	}

	.math-tools {
		position: relative;
		flex: none;
		display: flex;
		align-items: center;
	}

	.math-insert-btn {
		padding: 1px 6px;
		border: 1px solid transparent;
		border-radius: var(--radius-sm);
		background: transparent;
		color: var(--color-text-muted);
		font-family: var(--font-prose);
		font-size: 0.9rem;
		line-height: 1.3;
		cursor: pointer;
		opacity: 0.55;
		transition:
			opacity 120ms ease,
			border-color 120ms ease,
			background-color 120ms ease;
	}

	.rich-math-wrap:hover .math-insert-btn,
	.rich-math-wrap.is-focused .math-insert-btn,
	.math-insert-btn[aria-expanded='true'] {
		opacity: 1;
	}

	.math-insert-btn:hover,
	.math-insert-btn[aria-expanded='true'] {
		border-color: var(--color-border);
		background: var(--color-surface-sunken);
		color: var(--color-text);
	}

	.symbol-popover {
		position: absolute;
		right: 0;
		top: calc(100% + 4px);
		z-index: 30;
		display: grid;
		grid-template-columns: repeat(5, auto);
		gap: 3px;
		padding: 6px;
		border: 1px solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		box-shadow: 0 6px 20px rgba(0, 0, 0, 0.12);
	}

	.sym-btn {
		min-width: 28px;
		padding: 3px 6px;
		border: 1px solid var(--color-border-subtle);
		border-radius: var(--radius-sm);
		background: var(--color-surface-sunken);
		color: var(--color-text);
		font-family: var(--font-prose);
		font-size: 0.88rem;
		cursor: pointer;
	}

	.sym-btn:hover {
		border-color: var(--color-brand);
		background: var(--color-brand-soft);
		color: var(--color-brand);
	}
</style>
