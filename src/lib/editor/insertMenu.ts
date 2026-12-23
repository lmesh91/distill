/**
 * Inserts a theorem, lemma, definition or example for authors who do not write code.
 *
 * On an empty line outside of a proof, a button and Tab open a menu. Typing one of the words
 * (`theorem`) offers that template alone. A template has placeholders such as `<title>`, and Tab
 * goes from one to the next.
 */
import {
	EditorSelection,
	EditorState,
	Prec,
	StateEffect,
	StateField,
	type Extension
} from '@codemirror/state';
import { EditorView, keymap, showTooltip, type Tooltip } from '@codemirror/view';
import { previewMetaField } from './livePreview.ts';

interface Template {
	/** Typing one of these offers the template. The first one is its name. */
	words: string[];
	label: string;
	text: string;
}

const DEFINED = 'distill def <title>\n  Let <objects>.\n';
const PROVED = '\n  <statement>\nproof\n  <proof>';

export const TEMPLATES: Template[] = [
	{ words: ['theorem'], label: 'Theorem', text: `distill theorem <title>${PROVED}` },
	{ words: ['lemma'], label: 'Lemma', text: `distill lemma <title>${PROVED}` },
	{
		words: ['definition', 'def'],
		label: 'Definition of a property',
		text: `${DEFINED}  We say that <new property> if <meaning>.`
	},
	{
		words: ['noun'],
		label: 'Definition of a kind of object',
		text: `${DEFINED}  A <new kind> is a <known kind> <name> such that <meaning>.`
	},
	{
		words: ['operation'],
		label: 'Definition of an object',
		text: `${DEFINED}  We define the <new object> to be <value>.`
	},
	{
		words: ['function'],
		label: 'Definition of a function',
		text: 'distill def <title>\n  We define a function <name> from <domain> to <codomain> by <equations>.'
	},
	{
		words: ['phrase'],
		label: 'New words for a property',
		text: 'distill phrase\n  Let <objects>.\n  We say that <new property> if <meaning>.'
	},
	{ words: ['example'], label: 'Example', text: `distill example${PROVED}` }
];

const PLACEHOLDERS = [...new Set(TEMPLATES.flatMap((t) => t.text.match(/<[^<>]+>/g) ?? []))];

/** The first placeholder in `text` from `start` on. */
export function nextPlaceholder(text: string, start = 0): { from: number; to: number } | null {
	const found = PLACEHOLDERS.map((p) => ({ from: text.indexOf(p, start), length: p.length }))
		.filter((p) => p.from >= 0)
		.sort((a, b) => a.from - b.from)[0];
	return found ? { from: found.from, to: found.from + found.length } : null;
}

interface MenuState {
	focused: boolean;
	open: boolean;
	index: number;
}

const setMenu = StateEffect.define<Partial<MenuState>>();

const menuField = StateField.define<MenuState>({
	create: () => ({ focused: false, open: false, index: 0 }),
	update(value, tr) {
		let next = value;
		if (value.open && (tr.docChanged || tr.selection)) next = { ...next, open: false };
		for (const e of tr.effects) if (e.is(setMenu)) next = { ...next, ...e.value };
		return next;
	}
});

/** The line where something can be inserted, and what. */
export function insertionAt(
	state: EditorState
): { from: number; to: number; templates: Template[]; typed: boolean } | null {
	const { empty, head } = state.selection.main;
	const line = state.doc.lineAt(head);
	if (state.readOnly || !empty || head !== line.to) return null;
	const { from, to } = line;
	if (line.text) {
		const typed = TEMPLATES.find((t) => t.words.includes(line.text.trimStart().toLowerCase()));
		return typed ? { from, to, templates: [typed], typed: true } : null;
	}
	const role = state.field(previewMetaField, false)?.lineRoles?.get(line.number - 1);
	const isOutside = !role || role.kind === 'preamble' || role.kind === 'prose';
	return isOutside ? { from, to, templates: TEMPLATES, typed: false } : null;
}

function insert(view: EditorView, template: Template): boolean {
	const place = insertionAt(view.state);
	if (!place) return false;
	const { doc } = view.state;
	const below = doc.lineAt(place.to).number < doc.lines ? doc.lineAt(place.to + 1).text : '';
	const first = nextPlaceholder(template.text)!;
	view.dispatch({
		changes: {
			from: place.from,
			to: place.to,
			insert: below.trim() ? `${template.text}\n` : template.text
		},
		selection: EditorSelection.range(place.from + first.from, place.from + first.to),
		scrollIntoView: true
	});
	view.focus();
	return true;
}

function goToNextPlaceholder(view: EditorView): boolean {
	const { state } = view;
	const next = nextPlaceholder(state.doc.toString(), state.selection.main.to);
	if (!next) return false;
	view.dispatch({ selection: { anchor: next.from, head: next.to }, scrollIntoView: true });
	return true;
}

/** Insert the template that is offered or chosen, if there is one. */
function accept(view: EditorView): boolean {
	const place = insertionAt(view.state);
	const { open, index } = view.state.field(menuField);
	return place && (place.typed || open)
		? insert(view, place.templates[place.typed ? 0 : index])
		: false;
}

function openMenu(view: EditorView): boolean {
	if (!insertionAt(view.state)) return false;
	view.dispatch({ effects: setMenu.of({ open: true, index: 0 }) });
	return true;
}

const move = (by: number) => (view: EditorView) => {
	const { open, index } = view.state.field(menuField);
	if (!open) return false;
	const next = (index + by + TEMPLATES.length) % TEMPLATES.length;
	view.dispatch({ effects: setMenu.of({ index: next }) });
	return true;
};

function close(view: EditorView): boolean {
	if (!view.state.field(menuField).open) return false;
	view.dispatch({ effects: setMenu.of({ open: false }) });
	return true;
}

const optionId = (template: Template) => `insert-${template.words[0]}`;

function button(label: string, action: () => void): HTMLButtonElement {
	const el = document.createElement('button');
	el.type = 'button';
	el.tabIndex = -1;
	el.className = 'cm-distill-template-btn';
	el.textContent = label;
	// The editor keeps the focus, and with it the line to insert at.
	el.addEventListener('mousedown', (e) => {
		e.preventDefault();
		action();
	});
	return el;
}

function menuTooltip(state: EditorState): Tooltip | null {
	const { focused, open, index } = state.field(menuField);
	const place = focused ? insertionAt(state) : null;
	if (!place) return null;
	return {
		pos: place.from,
		create(view) {
			const dom = document.createElement('div');
			dom.className = 'cm-distill-template-tip';
			if (!open) {
				const [only] = place.templates;
				dom.append(
					place.typed
						? button(`Insert ${only.words[0]} template (Tab / Enter)`, () => insert(view, only))
						: button('Insert… (Tab)', () => openMenu(view))
				);
				// On the line itself, so that it covers no text.
				const getCoords = () => {
					const cursor = view.coordsAtPos(place.to) ?? view.contentDOM.getBoundingClientRect();
					const left = cursor.left + 10;
					return { left, right: left, top: cursor.top - 3, bottom: cursor.top - 3 };
				};
				return { dom, getCoords };
			}
			dom.setAttribute('role', 'listbox');
			dom.setAttribute('aria-label', 'Insert');
			place.templates.forEach((template, i) => {
				const option = button(template.label, () => insert(view, template));
				option.id = optionId(template);
				option.setAttribute('role', 'option');
				option.setAttribute('aria-selected', String(i === index));
				dom.append(option);
			});
			return { dom };
		}
	};
}

export const insertMenu: Extension = [
	menuField,
	EditorView.focusChangeEffect.of((_, focused) => setMenu.of({ focused, open: false })),
	showTooltip.compute(['doc', 'selection', previewMetaField, menuField], menuTooltip),
	EditorView.contentAttributes.compute([menuField], (state): Record<string, string> => {
		const { open, index } = state.field(menuField);
		return open ? { 'aria-activedescendant': optionId(TEMPLATES[index]) } : {};
	}),
	Prec.highest(
		keymap.of([
			{ key: 'Tab', run: (v) => accept(v) || openMenu(v) || goToNextPlaceholder(v) },
			{ key: 'Enter', run: accept },
			{ key: 'ArrowDown', run: move(1) },
			{ key: 'ArrowUp', run: move(-1) },
			{ key: 'Escape', run: close }
		])
	)
];
