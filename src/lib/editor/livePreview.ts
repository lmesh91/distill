import { Compartment, RangeSetBuilder, type Extension } from '@codemirror/state';
import {
	Decoration,
	EditorView,
	ViewPlugin,
	WidgetType,
	type DecorationSet,
	type ViewUpdate
} from '@codemirror/view';
import katex from 'katex';

/**
 * Obsidian-style Live Preview for Distill bidirectional documents.
 *
 * When enabled (via `livePreviewCompartment` or `obsidianEnglishExtension`):
 * - `distill theorem <title>` headers render as Obsidian-style callout headers when the cursor is
 *   outside the line, revealing the raw syntax when the cursor enters the line.
 * - Statement lines inside a declaration render inside the callout body with serif prose and KaTeX.
 * - `proof` headers render as subtle italic `Proof.` dividers when the cursor is outside.
 * - Indented `-- [implicit] ...` lines render as expandable-style indented detail blocks.
 * - Everything outside declarations (imports, opens, namespaces, directives) renders as muted
 *   comments so the English tab looks like a clean Obsidian markdown document while functioning
 *   like a full CodeMirror code editor.
 * - Inline mathematical formulas (`C ⊆ A`, `x ∈ A ∩ B`, `A \ B`, `x ∈ {y | y ∈ A}`) render via
 *   KaTeX when the cursor is outside the span, without ever swallowing surrounding English prose.
 */

export const livePreviewCompartment = new Compartment();

const UNICODE_TO_LATEX: Array<[RegExp, string]> = [
	[/\{/g, '\\{'],
	[/\}/g, '\\}'],
	[/\s\\\s/g, ' \\setminus '],
	[/⊆/g, '\\subseteq '],
	[/⊇/g, '\\supseteq '],
	[/∈/g, '\\in '],
	[/∉/g, '\\notin '],
	[/∩/g, '\\cap '],
	[/∪/g, '\\cup '],
	[/∧/g, '\\land '],
	[/∨/g, '\\lor '],
	[/→/g, '\\to '],
	[/↔/g, '\\leftrightarrow '],
	[/∀/g, '\\forall '],
	[/∃/g, '\\exists '],
	[/¬/g, '\\neg '],
	[/≠/g, '\\neq '],
	[/≤/g, '\\le '],
	[/≥/g, '\\ge '],
	[/∅/g, '\\emptyset '],
	[/α/g, '\\alpha '],
	[/β/g, '\\beta '],
	[/γ/g, '\\gamma '],
	[/⟨/g, '\\langle '],
	[/⟩/g, '\\rangle ']
];

export function unicodeToLatex(src: string): string {
	let out = src;
	for (const [re, rep] of UNICODE_TO_LATEX) {
		out = out.replace(re, rep);
	}
	return out.replace(/\s+/g, ' ').trim();
}

/**
 * Match a single math atom: single Latin/Greek letter (with optional digit/prime subscript),
 * integer literal, `∅`, or balanced `{...}` / `(...)` / `⟨...⟩` group.
 * Multi-letter English words (`Because`, `and`, `we`, `have`, `subset`) are intentionally excluded
 * so prose is NEVER swallowed into a KaTeX widget.
 */
const MATH_ATOM = "(?:∅|\\{[^}]*\\}|\\([^)]*\\)|⟨[^⟩]*⟩|[A-Za-zαβγ](?:_[A-Za-z0-9]+|'+)?|\\d+)";
const MATH_PREFIX = '(?:[¬∀∃]\\s*)*';
const MATH_BINOP = '(?:[∈∉⊆⊇∩∪∧∨→↔≠≤≥=]|\\\\(?!\\s*[a-zA-Z]{2,}))';

const FORMULA_RE = new RegExp(
	`(?<![A-Za-z0-9_])${MATH_PREFIX}${MATH_ATOM}(?:\\s*${MATH_BINOP}\\s*${MATH_PREFIX}${MATH_ATOM})+(?![A-Za-z0-9_])`,
	'gu'
);

export function findMathSpans(text: string): Array<{ from: number; to: number; raw: string }> {
	FORMULA_RE.lastIndex = 0;
	const spans: Array<{ from: number; to: number; raw: string }> = [];
	let match: RegExpExecArray | null;
	while ((match = FORMULA_RE.exec(text)) !== null) {
		const raw = match[0].trim();
		const leadingWs = match[0].indexOf(raw);
		const from = match.index + leadingWs;
		spans.push({ from, to: from + raw.length, raw });
	}
	return spans;
}

class KaTeXInlineWidget extends WidgetType {
	readonly source: string;

	constructor(source: string) {
		super();
		this.source = source;
	}

	eq(other: KaTeXInlineWidget): boolean {
		return other.source === this.source;
	}

	toDOM(): HTMLElement {
		const span = document.createElement('span');
		span.className = 'cm-distill-math';
		try {
			span.innerHTML = katex.renderToString(unicodeToLatex(this.source), {
				throwOnError: false,
				displayMode: false
			});
		} catch {
			span.textContent = this.source;
		}
		return span;
	}

	ignoreEvent(): boolean {
		return false;
	}
}

class TheoremTitleWidget extends WidgetType {
	readonly title: string;

	constructor(title: string) {
		super();
		this.title = title;
	}

	eq(other: TheoremTitleWidget): boolean {
		return other.title === this.title;
	}

	toDOM(): HTMLElement {
		const wrap = document.createElement('span');
		wrap.className = 'cm-distill-theorem-title';
		const badge = document.createElement('span');
		badge.className = 'cm-distill-callout-badge';
		badge.textContent = 'Theorem';
		wrap.appendChild(badge);
		if (this.title) {
			const label = document.createElement('strong');
			label.textContent = this.title;
			wrap.appendChild(label);
		}
		return wrap;
	}

	ignoreEvent(): boolean {
		return false;
	}
}

class ProofHeaderWidget extends WidgetType {
	eq(): boolean {
		return true;
	}

	toDOM(): HTMLElement {
		const el = document.createElement('span');
		el.className = 'cm-distill-proof-heading';
		el.textContent = 'Proof.';
		return el;
	}

	ignoreEvent(): boolean {
		return false;
	}
}

class ImplicitPrefixWidget extends WidgetType {
	eq(): boolean {
		return true;
	}

	toDOM(): HTMLElement {
		const el = document.createElement('span');
		el.className = 'cm-distill-implicit-badge';
		el.textContent = 'implicit detail';
		return el;
	}

	ignoreEvent(): boolean {
		return false;
	}
}

const ENGLISH_LINE_RE =
	/^\s*(Let\s|Take\s|Suppose\s|Assume\s|Then\s|Thus\b|So\b|By\s|It\s+suffices\s|Because\s|Since\s|Similarly,\s|In\s+particular,|Case\s+\d+:|We\s+(?:have|conclude|show|prove)\s|Therefore\b|Hence\b)/;

const TOP_LEVEL_CMD_RE =
	/^(?:import|open|namespace|end|section|variable|theorem|lemma|def|abbrev|structure|inductive|class|instance|example|axiom|@\[|#|--)/;

const IMPLICIT_DETAIL_RE = /^(\s*)(--\s*\[implicit\]\s*)(.*)$/;

function cursorInRange(view: EditorView, from: number, to: number): boolean {
	for (const range of view.state.selection.ranges) {
		if (range.from <= to && range.to >= from) return true;
	}
	return false;
}

function buildLivePreviewDecorations(view: EditorView): DecorationSet {
	const builder = new RangeSetBuilder<Decoration>();
	const doc = view.state.doc;
	let inTheoremBlock = false;
	let inProofBlock = false;

	for (let lineNo = 1; lineNo <= doc.lines; lineNo++) {
		const line = doc.line(lineNo);
		const text = line.text;
		const trimmed = text.trim();
		const activeLine = cursorInRange(view, line.from, line.to);

		const distillThmMatch = trimmed.match(/^distill\s+theorem\s+(.+)$/);
		if (distillThmMatch) {
			inTheoremBlock = true;
			inProofBlock = false;
			builder.add(line.from, line.from, Decoration.line({ class: 'cm-distill-callout-header' }));
			if (!activeLine) {
				builder.add(
					line.from,
					line.to,
					Decoration.replace({ widget: new TheoremTitleWidget(distillThmMatch[1].trim()) })
				);
			}
			continue;
		}

		if (trimmed === 'proof') {
			inTheoremBlock = false;
			inProofBlock = true;
			builder.add(line.from, line.from, Decoration.line({ class: 'cm-distill-proof-divider' }));
			if (!activeLine) {
				builder.add(line.from, line.to, Decoration.replace({ widget: new ProofHeaderWidget() }));
			}
			continue;
		}

		// Reset theorem/proof block state when a new top-level Lean command starts at col 0;
		// style non-declaration lines as muted comments (Obsidian document aesthetic).
		if (TOP_LEVEL_CMD_RE.test(text)) {
			inTheoremBlock = false;
			inProofBlock = false;
			builder.add(line.from, line.from, Decoration.line({ class: 'cm-distill-preamble-comment' }));
			continue;
		}

		if (trimmed === '') {
			continue;
		}

		// Indented implicit detail lines inside a proof block
		const implicitMatch = inProofBlock ? text.match(IMPLICIT_DETAIL_RE) : null;
		if (implicitMatch) {
			builder.add(line.from, line.from, Decoration.line({ class: 'cm-distill-implicit-detail' }));
			const prefixStart = line.from + implicitMatch[1].length;
			const prefixEnd = prefixStart + implicitMatch[2].length;
			if (!cursorInRange(view, prefixStart, prefixEnd)) {
				builder.add(prefixStart, prefixEnd, Decoration.replace({ widget: new ImplicitPrefixWidget() }));
			}
			for (const span of findMathSpans(text)) {
				const from = line.from + span.from;
				const to = line.from + span.to;
				if (from >= prefixEnd && !cursorInRange(view, from, to)) {
					builder.add(from, to, Decoration.replace({ widget: new KaTeXInlineWidget(span.raw) }));
				}
			}
			continue;
		}

		if (inTheoremBlock) {
			builder.add(line.from, line.from, Decoration.line({ class: 'cm-distill-callout-body' }));
		} else if (inProofBlock) {
			const isComment = trimmed.startsWith('--');
			const isEng = ENGLISH_LINE_RE.test(text);
			builder.add(
				line.from,
				line.from,
				Decoration.line({
					class: isComment
						? 'cm-distill-preamble-comment'
						: isEng
							? 'cm-distill-step-english'
							: 'cm-distill-step-lean'
				})
			);
		} else {
			builder.add(line.from, line.from, Decoration.line({ class: 'cm-distill-preamble-comment' }));
		}

		// Inline KaTeX cursor-reveal on English theorem statements & English proof lines
		if (inTheoremBlock || ENGLISH_LINE_RE.test(text)) {
			for (const span of findMathSpans(text)) {
				const from = line.from + span.from;
				const to = line.from + span.to;
				if (!cursorInRange(view, from, to)) {
					builder.add(from, to, Decoration.replace({ widget: new KaTeXInlineWidget(span.raw) }));
				}
			}
		}
	}

	return builder.finish();
}

const livePreviewPlugin = ViewPlugin.fromClass(
	class {
		decorations: DecorationSet;

		constructor(view: EditorView) {
			this.decorations = buildLivePreviewDecorations(view);
		}

		update(update: ViewUpdate) {
			if (update.docChanged || update.selectionSet || update.viewportChanged) {
				this.decorations = buildLivePreviewDecorations(update.view);
			}
		}
	},
	{
		decorations: (v) => v.decorations
	}
);

const livePreviewTheme = EditorView.baseTheme({
	'.cm-distill-preamble-comment': {
		fontFamily: 'var(--font-mono, monospace)',
		fontSize: '0.84em',
		color: 'var(--color-text-subtle, #64748b)',
		opacity: '0.68',
		fontStyle: 'italic'
	},
	'.cm-distill-callout-header': {
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 9%, transparent)',
		borderLeft: '3px solid var(--color-brand, #2563eb)',
		paddingLeft: '12px',
		paddingTop: '6px',
		paddingBottom: '4px',
		marginTop: '6px',
		borderTopRightRadius: '6px'
	},
	'.cm-distill-callout-body': {
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 4.5%, transparent)',
		borderLeft: '3px solid var(--color-brand, #2563eb)',
		paddingLeft: '12px',
		paddingTop: '2px',
		paddingBottom: '2px',
		fontFamily: 'var(--font-serif, Georgia, serif)',
		fontSize: '1.02em',
		lineHeight: '1.65'
	},
	'.cm-distill-theorem-title': {
		display: 'inline-flex',
		flexWrap: 'wrap',
		alignItems: 'center',
		gap: '8px',
		fontFamily: 'var(--font-serif, Georgia, serif)',
		color: 'var(--color-text, inherit)',
		fontSize: '1.02em'
	},
	'.cm-distill-callout-badge': {
		display: 'inline-block',
		whiteSpace: 'nowrap',
		flexShrink: '0',
		padding: '1px 7px',
		borderRadius: '999px',
		fontFamily: 'var(--font-body, sans-serif)',
		fontSize: '0.72em',
		fontWeight: '700',
		textTransform: 'uppercase',
		letterSpacing: '0.04em',
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 16%, transparent)',
		color: 'var(--color-brand, #2563eb)'
	},
	'.cm-distill-proof-divider': {
		paddingTop: '10px',
		paddingBottom: '4px'
	},
	'.cm-distill-proof-heading': {
		fontFamily: 'var(--font-serif, Georgia, serif)',
		fontStyle: 'italic',
		fontWeight: '600',
		fontSize: '1.02em',
		color: 'var(--color-text-muted, #64748b)'
	},
	'.cm-distill-step-english': {
		fontFamily: 'var(--font-serif, Georgia, serif)',
		fontSize: '1.02em',
		lineHeight: '1.65',
		paddingLeft: '8px'
	},
	'.cm-distill-step-lean': {
		fontFamily: 'var(--font-mono, monospace)',
		fontSize: '0.92em',
		backgroundColor: 'color-mix(in srgb, var(--color-surface-sunken, #94a3b8) 45%, transparent)',
		borderRadius: '3px',
		paddingLeft: '8px'
	},
	'.cm-distill-implicit-detail': {
		fontFamily: 'var(--font-mono, monospace)',
		fontSize: '0.84em',
		lineHeight: '1.5',
		color: 'var(--color-text-muted, #64748b)',
		backgroundColor: 'color-mix(in srgb, var(--color-surface-sunken, #e2e8f0) 65%, transparent)',
		borderLeft: '2px dashed var(--color-border, #94a3b8)',
		marginLeft: '18px',
		paddingLeft: '10px',
		paddingTop: '2px',
		paddingBottom: '2px',
		borderRadius: '0 4px 4px 0'
	},
	'.cm-distill-implicit-badge': {
		display: 'inline-block',
		marginRight: '6px',
		padding: '0px 5px',
		borderRadius: '4px',
		fontFamily: 'var(--font-body, sans-serif)',
		fontSize: '0.78em',
		fontWeight: '600',
		textTransform: 'uppercase',
		letterSpacing: '0.03em',
		backgroundColor: 'color-mix(in srgb, var(--color-brand, #2563eb) 12%, transparent)',
		color: 'var(--color-brand, #2563eb)'
	},
	'.cm-distill-math': {
		display: 'inline-block',
		padding: '0 1px',
		textDecoration: 'none'
	}
});

/** Returns the Live Preview CodeMirror extension when `enabled` is true, or an empty extension. */
export function livePreviewExtension(enabled: boolean): Extension {
	return enabled ? [livePreviewPlugin, livePreviewTheme] : [];
}
