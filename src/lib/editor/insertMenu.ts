/**
 * Inserts a theorem, lemma, definition or example for authors who do not write code.
 *
 * On an empty line outside of a proof, a button, Tab and `/` open a menu. Typing one of the words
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
import {
	Decoration,
	EditorView,
	keymap,
	showTooltip,
	ViewPlugin,
	type DecorationSet,
	type Tooltip,
	type ViewUpdate
} from '@codemirror/view';
import { previewMetaField } from './livePreview.ts';
import { placeholdersIn, TEMPLATES, type Template } from './templates.ts';

interface MenuState {
	focused: boolean;
	open: boolean;
	index: number;
}

const setMenu = StateEffect.define<Partial<MenuState>>();

const isSlash = (state: EditorState) =>
	state.selection.main.empty && state.doc.lineAt(state.selection.main.head).text === '/';

const menuField = StateField.define<MenuState>({
	create: () => ({ focused: false, open: false, index: 0 }),
	update(value, tr) {
		let next = value;
		if (value.open && (tr.docChanged || tr.selection)) next = { ...next, open: false };
		// `/` on an empty line opens the menu.
		if (tr.docChanged && tr.isUserEvent('input') && isSlash(tr.state))
			next = { ...next, open: true, index: 0 };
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
	const role = state.field(previewMetaField, false)?.lineRoles?.get(line.number - 1);
	const isOutside = !role || role.kind === 'preamble' || role.kind === 'prose';
	if (line.text === '/' && isOutside) return { from, to, templates: TEMPLATES, typed: false };
	if (line.text) {
		const typed = TEMPLATES.find((t) => t.words.includes(line.text.trimStart().toLowerCase()));
		return typed ? { from, to, templates: [typed], typed: true } : null;
	}
	return isOutside ? { from, to, templates: TEMPLATES, typed: false } : null;
}

function insert(view: EditorView, template: Template): boolean {
	const place = insertionAt(view.state);
	if (!place) return false;
	const { doc } = view.state;
	const below = doc.lineAt(place.to).number < doc.lines ? doc.lineAt(place.to + 1).text : '';
	const [first] = placeholdersIn(template.text);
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
	const next = placeholdersIn(state.doc.toString()).find((p) => p.from >= state.selection.main.to);
	if (!next) return false;
	view.dispatch({ selection: { anchor: next.from, head: next.to }, scrollIntoView: true });
	return true;
}

/** The placeholder that somebody means who puts the cursor at `pos`. */
function placeholderAt(state: EditorState, pos: number, isClick: boolean) {
	const line = state.doc.lineAt(pos);
	const all = placeholdersIn(line.text).map((p) => ({
		from: line.from + p.from,
		to: line.from + p.to
	}));
	// Next to its hidden brackets, a click is on the words. The keys go there to write before or after it.
	const at = all.find(({ from, to }) =>
		isClick ? from <= pos && pos <= to : from < pos && pos < to
	);
	if (at) return at;
	// A title bar stands for the whole line, and a tap or a key goes to its beginning.
	const role = state.field(previewMetaField, false)?.lineRoles?.get(line.number - 1);
	const title = role?.kind === 'callout_header' && pos === line.from ? all[0] : undefined;
	// Whoever goes there from the title itself goes on to what is above.
	const { from, to } = state.selection.main;
	return title && title.from <= from && to <= title.to && !isClick ? undefined : title;
}

/** The cursor is never inside of a placeholder: all of it is selected, so that what is typed takes its place. */
export const wholePlaceholders = EditorState.transactionFilter.of((tr) => {
	if (tr.docChanged || !tr.selection || !tr.isUserEvent('select')) return tr;
	const { main, ranges } = tr.newSelection;
	const isClick = tr.isUserEvent('select.pointer');
	if (ranges.length > 1 || !(main.empty || isClick)) return tr;
	const at = placeholderAt(tr.startState, main.from, isClick);
	// A double click or a drag selects some of its words.
	const isWithin = at && main.to <= at.to && (main.empty || main.from >= at.from);
	return isWithin ? [tr, { selection: { anchor: at.from, head: at.to }, sequential: true }] : tr;
});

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

/** A placeholder looks like something to fill in. Its brackets are only in the text. */
function placeholderDecorations(view: EditorView): DecorationSet {
	return Decoration.set(
		placeholdersIn(view.state.doc.toString()).flatMap(({ from, to }) => [
			Decoration.replace({}).range(from, from + 1),
			Decoration.mark({ class: 'cm-distill-placeholder' }).range(from + 1, to - 1),
			Decoration.replace({}).range(to - 1, to)
		])
	);
}

const placeholders = ViewPlugin.fromClass(
	class {
		decorations: DecorationSet;
		constructor(view: EditorView) {
			this.decorations = placeholderDecorations(view);
		}
		update(update: ViewUpdate) {
			if (update.docChanged) this.decorations = placeholderDecorations(update.view);
		}
	},
	{ decorations: (v) => v.decorations }
);

export const insertMenu: Extension = [
	menuField,
	placeholders,
	wholePlaceholders,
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
