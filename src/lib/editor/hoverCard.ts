/**
 * One hover card for everything that can be explained at a position.
 *
 * Diagnostics, cited definitions, and formula symbols each register a provider. All sections that
 * apply under the pointer are stacked in a single card, instead of competing separate tooltips.
 */
import { Facet, StateEffect, StateField, type Extension } from '@codemirror/state';
import {
	EditorView,
	ViewPlugin,
	closeHoverTooltips,
	hasHoverTooltips,
	hoverTooltip,
	keymap,
	showTooltip,
	tooltips,
	type Tooltip
} from '@codemirror/view';

export interface HoverSection {
	/** Document range the section explains; the card closes when the pointer leaves it. */
	from: number;
	to: number;
	/** Lower ranks are shown first: errors, warnings, infos, then definitions. */
	rank: number;
	/** Identity, used to drop duplicates and to notice that the pointer reached something new. */
	key: string;
	/** Element to point at when the target is smaller than its document range (a KaTeX glyph). */
	anchor?: Element;
	render(): HTMLElement;
}

/** Explain `pos`. `target` is the DOM element under the pointer, needed inside KaTeX widgets. */
export type HoverProvider = (
	view: EditorView,
	pos: number,
	target: Element | null
) => HoverSection[];

export const hoverProvider = Facet.define<HoverProvider>();

function sectionsAt(view: EditorView, pos: number, target: Element | null): HoverSection[] {
	const seen = new Set<string>();
	return view.state
		.facet(hoverProvider)
		.flatMap((provide) => provide(view, pos, target))
		.filter((s) => !seen.has(s.key) && seen.add(s.key))
		.sort((a, b) => a.rank - b.rank);
}

const cardKey = (sections: HoverSection[]): string => sections.map((s) => s.key).join('\n');

/**
 * CodeMirror treats a widget as one position, so moving from `⊆` to `A` in the same formula
 * would keep showing `⊆`. This tracks the real target and closes the card when it means something
 * else, letting the normal hover delay reopen it.
 */
const pointerTracker = ViewPlugin.fromClass(
	class {
		target: Element | null = null;
		shown = '';
	},
	{
		eventHandlers: {
			mousemove(event, view) {
				this.target = event.target instanceof Element ? event.target : null;
				const widget = this.target?.closest(
					'.cm-distill-katex, .cm-distill-said, .cm-distill-generated'
				);
				if (!widget || !hasHoverTooltips(view.state)) return;
				if (cardKey(sectionsAt(view, view.posAtDOM(widget), this.target)) !== this.shown)
					view.dispatch({ effects: closeHoverTooltips });
			}
		}
	}
);

function cardOf(sections: HoverSection[]): HTMLElement {
	const dom = document.createElement('div');
	dom.className = 'cm-distill-hover-card';
	dom.setAttribute('role', 'tooltip');
	for (const s of sections) {
		const section = document.createElement('section');
		section.className = 'cm-distill-hover-section';
		section.appendChild(s.render());
		dom.appendChild(section);
	}
	return dom;
}

const cardTooltip = hoverTooltip(
	(view, pos): Tooltip | null => {
		const tracker = view.plugin(pointerTracker);
		const sections = sectionsAt(view, pos, tracker?.target ?? null);
		if (sections.length === 0) return null;
		if (tracker) tracker.shown = cardKey(sections);
		const from = Math.max(...sections.map((s) => s.from));
		const to = Math.min(...sections.map((s) => s.to));
		const anchor = sections.find((s) => s.anchor)?.anchor;
		return {
			pos: Math.min(from, pos),
			end: Math.max(to, pos),
			above: false,
			create() {
				const dom = cardOf(sections);
				return anchor ? { dom, getCoords: () => anchor.getBoundingClientRect() } : { dom };
			}
		};
	},
	// What it explains is another text after an edit, or none.
	{ hoverTime: 180, hideOnChange: true }
);

const pinCard = StateEffect.define<number | null>();

/** Where the card is open that was asked for with the keyboard. */
const pinnedCard = StateField.define<number | null>({
	create: () => null,
	update(pos, tr) {
		for (const e of tr.effects) if (e.is(pinCard)) return e.value;
		return tr.docChanged || tr.selection ? null : pos;
	},
	provide: (field) =>
		showTooltip.compute([field], (state): Tooltip | null => {
			const pos = state.field(field);
			if (pos === null) return null;
			return {
				pos,
				create(view) {
					const dom = cardOf(sectionsAt(view, pos, null));
					dom.setAttribute('role', 'dialog');
					dom.setAttribute('aria-label', 'Explanation');
					dom.tabIndex = -1;
					dom.addEventListener('keydown', (e) => {
						if (e.key !== 'Escape') return;
						e.preventDefault();
						e.stopPropagation();
						view.dispatch({ effects: pinCard.of(null) });
						view.focus();
					});
					return { dom, mount: () => dom.focus() };
				}
			};
		})
});

/** Open the card of what is at the cursor, and go into it. */
function openCard(view: EditorView): boolean {
	const pos = view.state.selection.main.head;
	if (sectionsAt(view, pos, null).length === 0) return false;
	view.dispatch({ effects: [closeHoverTooltips, pinCard.of(pos)] });
	return true;
}

/** Close the card, however it was opened. */
export function closeCard(view: EditorView): void {
	// The card has the keyboard if it was opened with it.
	if (document.activeElement?.closest('.cm-distill-hover-card')) view.focus();
	view.dispatch({ effects: [closeHoverTooltips, pinCard.of(null)] });
}

/** The shared hover card. Safe to include from several extensions; CodeMirror keeps one copy. */
export const hoverCard: Extension = [
	typeof document !== 'undefined'
		? tooltips({
				position: 'fixed',
				parent: document.body,
				// The card keeps clear of the sides of the window.
				tooltipSpace: () => ({
					top: 0,
					left: 8,
					bottom: document.documentElement.clientHeight,
					right: document.documentElement.clientWidth - 8
				})
			})
		: [],
	pointerTracker,
	cardTooltip,
	pinnedCard,
	keymap.of([{ key: 'Mod-.', run: openCard }])
];
