import { StateEffect, StateField, type Extension, type Text } from '@codemirror/state';
import {
	Decoration,
	EditorView,
	hoverTooltip,
	tooltips,
	type DecorationSet,
	type Tooltip
} from '@codemirror/view';
import type { Diagnostic } from './client';

export interface ResolvedDiagnostic {
	from: number;
	to: number;
	severity: 'error' | 'warning' | 'info';
	label: string;
	message: string;
	line: number;
	character: number;
}

export const setDiagnostics = StateEffect.define<Diagnostic[]>();

function severityOf(d: Diagnostic): ResolvedDiagnostic['severity'] {
	if (d.severity === 1) return 'error';
	if (d.severity === 2) return 'warning';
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
			label: severity === 'error' ? 'Error' : severity === 'warning' ? 'Warning' : 'Info',
			message: d.message.trim(),
			line: d.range.start.line,
			character: d.range.start.character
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

const diagnosticHover = hoverTooltip(
	(view, pos): Tooltip | null => {
		const items = view.state.field(diagnosticField).resolved.filter((d) => {
			if (d.to > d.from) return pos >= d.from && pos <= d.to;
			return Math.abs(pos - d.from) <= 1;
		});
		if (items.length === 0) return null;
		const first = items[0];
		return {
			pos: first.from,
			end: first.to,
			above: true,
			create() {
				const dom = document.createElement('div');
				dom.className = 'cm-lean-diag-tooltip';
				for (const item of items) {
					const row = document.createElement('div');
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
					const msg = document.createElement('pre');
					msg.className = 'cm-lean-diag-msg';
					msg.textContent = item.message;
					row.append(header, msg);
					dom.append(row);
				}
				return { dom };
			}
		};
	},
	{ hoverTime: 160 }
);

/** CodeMirror 6 extension rendering VS Code-style wavy squiggles + hover tooltips for Lean diagnostics. */
export function leanDiagnostics(): Extension {
	const tooltipLayer =
		typeof document !== 'undefined' ? tooltips({ position: 'fixed', parent: document.body }) : [];
	return [tooltipLayer, diagnosticField, diagnosticHover];
}
