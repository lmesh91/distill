import { StateEffect, StateField, type Extension, type Text } from '@codemirror/state';
import { Decoration, EditorView, type DecorationSet } from '@codemirror/view';
import type { RpcSpan, SemanticToken } from './client';

export const setSemanticTokens = StateEffect.define<SemanticToken[]>();
export const setHighlightedSpans = StateEffect.define<RpcSpan[]>();

function posOffset(doc: Text, line: number, character: number): number {
	if (doc.lines === 0) return 0;
	const lineNum = Math.min(Math.max(line + 1, 1), doc.lines);
	const lineObj = doc.line(lineNum);
	return lineObj.from + Math.min(Math.max(character, 0), lineObj.length);
}

const semanticField = StateField.define<DecorationSet>({
	create: () => Decoration.none,
	update(deco, tr) {
		for (const effect of tr.effects) {
			if (effect.is(setSemanticTokens)) {
				const doc = tr.newDoc;
				const marks = [];
				for (const tok of effect.value) {
					if (tok.length <= 0 || tok.tokenType === 'tactic') continue;
					const from = posOffset(doc, tok.line, tok.startChar);
					const to = posOffset(doc, tok.line, tok.startChar + tok.length);
					if (to > from) {
						marks.push(
							Decoration.mark({
								class: `cm-sem-${tok.tokenType}`
							}).range(from, to)
						);
					}
				}
				return Decoration.set(marks, true);
			}
		}
		return tr.docChanged ? deco.map(tr.changes) : deco;
	},
	provide: (field) => EditorView.decorations.from(field)
});

const highlightSpanField = StateField.define<DecorationSet>({
	create: () => Decoration.none,
	update(deco, tr) {
		for (const effect of tr.effects) {
			if (effect.is(setHighlightedSpans)) {
				const doc = tr.newDoc;
				const marks = [];
				for (const span of effect.value) {
					const from = posOffset(doc, span.startLine, span.startChar);
					const to = posOffset(doc, span.endLine, span.endChar);
					if (to > from) {
						marks.push(Decoration.mark({ class: 'cm-linked-span' }).range(from, to));
					} else if (span.startLine < doc.lines) {
						const line = doc.line(span.startLine + 1);
						marks.push(Decoration.line({ class: 'cm-linked-line' }).range(line.from));
					}
				}
				return Decoration.set(marks, true);
			}
		}
		return tr.docChanged ? deco.map(tr.changes) : deco;
	},
	provide: (field) => EditorView.decorations.from(field)
});

/** CodeMirror 6 extension for InfoTree-driven semantic highlighting and bidirectional span highlights. */
export function leanSemanticHighlight(): Extension {
	return [semanticField, highlightSpanField];
}
