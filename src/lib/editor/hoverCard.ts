/**
 * One hover card for everything that can be explained at a position.
 *
 * Diagnostics, cited definitions, and formula symbols each register a provider. All sections that
 * apply under the pointer are stacked in a single card, instead of competing separate tooltips.
 */
import { Facet, type Extension } from '@codemirror/state';
import {
	EditorView,
	ViewPlugin,
	closeHoverTooltips,
	hasHoverTooltips,
	hoverTooltip,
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
				const widget = this.target?.closest('.cm-distill-katex, .cm-distill-said');
				if (!widget || !hasHoverTooltips(view.state)) return;
				if (cardKey(sectionsAt(view, view.posAtDOM(widget), this.target)) !== this.shown)
					view.dispatch({ effects: closeHoverTooltips });
			}
		}
	}
);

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
				const dom = document.createElement('div');
				dom.className = 'cm-distill-hover-card';
				dom.setAttribute('role', 'tooltip');
				for (const s of sections) {
					const section = document.createElement('section');
					section.className = 'cm-distill-hover-section';
					section.appendChild(s.render());
					dom.appendChild(section);
				}
				return anchor ? { dom, getCoords: () => anchor.getBoundingClientRect() } : { dom };
			}
		};
	},
	{ hoverTime: 180 }
);

/** The shared hover card. Safe to include from several extensions; CodeMirror keeps one copy. */
export const hoverCard: Extension = [
	typeof document !== 'undefined' ? tooltips({ position: 'fixed', parent: document.body }) : [],
	pointerTracker,
	cardTooltip
];
