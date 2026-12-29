import {
	Facet,
	StateEffect,
	StateField,
	type Extension,
	type Text
} from '@codemirror/state';
import { Decoration, EditorView, type DecorationSet } from '@codemirror/view';
import { closeCard, hoverCard, hoverProvider } from '../editor/hoverCard.ts';
import { renderSegments } from '../richText/render.ts';
import type { Segment } from '../richText/parse.ts';
import type { Diagnostic } from './client';
import { isUnfinished, messageSegments } from './messages.ts';

/** Something that the author can write instead, and what writes it. */
export interface Fix {
	title: string;
	/** The title as the document would show it. */
	shown: Segment[];
	apply(): void;
}

/** Finds the fixes for a problem. An editor that has none leaves this out. */
export const fixProvider = Facet.define<(diagnostic: Diagnostic) => Promise<Fix[]>>();

/** `todo` is a proof that somebody is still writing. */
type Severity = 'error' | 'warning' | 'todo' | 'info';
const LABELS = { error: 'Error', warning: 'Warning', todo: 'To do', info: 'Info' } as const;

export interface ResolvedDiagnostic {
	from: number;
	to: number;
	severity: Severity;
	label: string;
	message: string;
	line: number;
	character: number;
	diagnostic: Diagnostic;
}

export const setDiagnostics = StateEffect.define<Diagnostic[]>();

function severityOf(d: Diagnostic): ResolvedDiagnostic['severity'] {
	if (d.severity === 1) return 'error';
	if (d.severity === 2) return isUnfinished(d.message) ? 'todo' : 'warning';
	return 'info';
}

function posOffset(doc: Text, line: number, character: number): number {
	if (doc.lines === 0) return 0;
	const lineNum = Math.min(Math.max(line + 1, 1), doc.lines);
	const lineObj = doc.line(lineNum);
	return lineObj.from + Math.min(Math.max(character, 0), lineObj.length);
}

/** Resolves LSP diagnostics into document offset ranges suitable for inline squiggle marks. */
export function resolveDiagnostics(doc: Text, diagnostics: Diagnostic[]): ResolvedDiagnostic[] {
	const out: ResolvedDiagnostic[] = [];
	for (const d of diagnostics) {
		const start = posOffset(doc, d.range.start.line, d.range.start.character);
		let end = d.range.end ? posOffset(doc, d.range.end.line, d.range.end.character) : start;
		// Ensure zero-width diagnostics still show a visible squiggle on the token or line end.
		if (end <= start) {
			const lineObj = doc.lineAt(start);
			const rest = lineObj.text.slice(start - lineObj.from);
			const tokenMatch = rest.match(/^\S+/);
			if (tokenMatch) {
				end = start + tokenMatch[0].length;
			} else if (lineObj.to > lineObj.from) {
				end = lineObj.to;
			}
		}
		const severity = severityOf(d);
		out.push({
			from: Math.min(start, doc.length),
			to: Math.min(Math.max(end, start), doc.length),
			severity,
			label: LABELS[severity],
			message: d.message.trim(),
			line: d.range.start.line,
			character: d.range.start.character,
			diagnostic: d
		});
	}
	return out;
}

const diagnosticField = StateField.define<{
	raw: Diagnostic[];
	resolved: ResolvedDiagnostic[];
	decorations: DecorationSet;
}>({
	create() {
		return { raw: [], resolved: [], decorations: Decoration.none };
	},
	update(state, tr) {
		let raw = state.raw;
		let changed = tr.docChanged;
		for (const effect of tr.effects) {
			if (effect.is(setDiagnostics)) {
				raw = effect.value;
				changed = true;
			}
		}
		if (!changed) return state;
		const resolved = resolveDiagnostics(tr.newDoc, raw);
		const ranges = resolved
			.filter((d) => d.to > d.from)
			.map((d) =>
				Decoration.mark({
					class: `cm-lean-squiggle cm-lean-squiggle-${d.severity}`
				}).range(d.from, d.to)
			);
		return {
			raw,
			resolved,
			decorations: Decoration.set(ranges, true)
		};
	},
	provide: (field) => EditorView.decorations.from(field, (s) => s.decorations)
});

const SEVERITY_RANK = { error: 0, warning: 1, todo: 2, info: 3 } as const;

/** The message without the lines that are on buttons below it. */
export const withoutFixes = (message: string, fixes: Array<{ title: string }>): string =>
	message
		.split('\n')
		.filter((line) => !fixes.some((f) => f.title === line.trim()))
		.join('\n')
		.trimEnd();

function renderFixes(fixes: Fix[]): HTMLElement {
	const list = document.createElement('div');
	list.className = 'cm-lean-fixes';
	for (const fix of fixes) {
		const button = document.createElement('button');
		button.type = 'button';
		button.className = 'cm-lean-fix';
		button.setAttribute('aria-label', `Write: ${fix.title}`);
		button.append(renderSegments(fix.shown));
		button.addEventListener('click', () => fix.apply());
		list.append(button);
	}
	return list;
}

const keyOf = (d: ResolvedDiagnostic): string => `${d.severity}:${d.line}:${d.message}`;

/** The editor that an open card is about. */
const viewOf = new WeakMap<HTMLElement, EditorView>();

function renderDiagnostic(item: ResolvedDiagnostic, view: EditorView): HTMLElement {
	const row = document.createElement('div');
	row.dataset.problem = keyOf(item);
	viewOf.set(row, view);
	row.className = `cm-lean-diag-row cm-lean-diag-${item.severity}`;
	const header = document.createElement('div');
	header.className = 'cm-lean-diag-header';
	const badge = document.createElement('span');
	badge.className = 'cm-lean-diag-badge';
	badge.textContent = item.label;
	const loc = document.createElement('span');
	loc.className = 'cm-lean-diag-loc';
	loc.textContent = `Line ${item.line + 1}, col ${item.character + 1}`;
	header.append(badge, loc);
	const msg = document.createElement('div');
	msg.className = 'cm-lean-diag-msg';
	msg.append(renderSegments(messageSegments(item.message)));
	row.append(header, msg);
	for (const find of view.state.facet(fixProvider))
		void find(item.diagnostic).then((fixes) => {
			if (!fixes.length || !row.isConnected) return;
			msg.replaceChildren(renderSegments(messageSegments(withoutFixes(item.message, fixes))));
			const list = renderFixes(fixes);
			row.append(list);
			// The card was opened with the keyboard, and waits for the first button.
			if (document.activeElement?.contains(row) && document.activeElement !== document.body)
				list.querySelector('button')?.focus();
		});
	return row;
}

const diagnosticHover = hoverProvider.of((view, pos) =>
	view.state
		.field(diagnosticField)
		.resolved.filter((d) =>
			d.to > d.from ? pos >= d.from && pos <= d.to : Math.abs(pos - d.from) <= 1
		)
		.map((d) => ({
			from: d.from,
			to: d.to,
			rank: SEVERITY_RANK[d.severity],
			key: keyOf(d),
			render: () => renderDiagnostic(d, view)
		}))
);

/** A card goes when Lean has read the corrected text, and has nothing against it any more. The card of another problem stays. */
const closeWhenSolved = EditorView.updateListener.of(({ view, state, transactions }) => {
	if (!transactions.some((tr) => tr.effects.some((e) => e.is(setDiagnostics)))) return;
	const left = new Set(state.field(diagnosticField).resolved.map(keyOf));
	const rows = [...document.querySelectorAll<HTMLElement>('.cm-lean-diag-row')];
	if (rows.some((row) => viewOf.get(row) === view && !left.has(row.dataset.problem ?? '')))
		queueMicrotask(() => closeCard(view));
});

/** Wavy underlines for Lean diagnostics, explained in the shared hover card. */
export function leanDiagnostics(): Extension {
	return [diagnosticField, closeWhenSolved, diagnosticHover, hoverCard];
}
