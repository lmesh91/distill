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
 * When enabled (via `livePreviewCompartment`):
 * - `distill theorem <title>` headers render as `[!theorem]` callout headers when the cursor is
 *   outside the line, revealing the raw syntax when the cursor enters the line.
 * - `proof` headers render as subtle italic `Proof.` dividers when the cursor is outside.
 * - Inline mathematical formulas (`C ⊆ A`, `x ∈ A ∩ B`, `A \ B`, `x ∈ {y | y ∈ A}`) render via
 *   KaTeX when the cursor is outside the span, without ever swallowing surrounding English prose.
 * - English proof steps and Lean tactic steps get subtle visual distinction in mixed proofs.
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
		const label = document.createElement('strong');
		label.textContent = this.title ? `Theorem (${this.title}).` : 'Theorem.';
		wrap.appendChild(label);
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

const ENGLISH_LINE_RE =
	/^\s*(Let\s|Take\s|Suppose\s|Assume\s|Then\s|Thus\b|So\b|By\s|It\s+suffices\s|Because\s|Since\s|Similarly,\s|In\s+particular,|Case\s+\d+:|We\s+(?:have|conclude|show|prove)\s|Therefore\b|Hence\b)/;

const TOP_LEVEL_CMD_RE =
	/^(?:import|open|namespace|end|section|variable|theorem|lemma|def|abbrev|structure|inductive|class|instance|example|axiom|@\[|#)/;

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

		// Reset theorem/proof block state only when a new top-level Lean command starts at col 0
		if (TOP_LEVEL_CMD_RE.test(text)) {
			inTheoremBlock = false;
			inProofBlock = false;
			continue;
		}

		if (trimmed === '') {
			continue;
		}

		if (inTheoremBlock) {
			builder.add(line.from, line.from, Decoration.line({ class: 'cm-distill-callout-body' }));
		} else if (inProofBlock) {
			const isEng = ENGLISH_LINE_RE.test(text);
			builder.add(
				line.from,
				line.from,
				Decoration.line({ class: isEng ? 'cm-distill-step-english' : 'cm-distill-step-lean' })
			);
		}

		// Inline KaTeX cursor-reveal on English theorem statements & English proof lines
		if (ENGLISH_LINE_RE.test(text)) {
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
	'.cm-distill-callout-header': {
		backgroundColor: 'color-mix(in srgb, var(--accent, #2563eb) 8%, transparent)',
		borderLeft: '3px solid var(--accent, #2563eb)',
		paddingLeft: '10px',
		paddingTop: '4px',
		paddingBottom: '4px',
		borderTopRightRadius: '6px'
	},
	'.cm-distill-callout-body': {
		backgroundColor: 'color-mix(in srgb, var(--accent, #2563eb) 4%, transparent)',
		borderLeft: '3px solid var(--accent, #2563eb)',
		paddingLeft: '10px',
		fontFamily: 'var(--font-serif, Georgia, serif)'
	},
	'.cm-distill-theorem-title': {
		fontFamily: 'var(--font-serif, Georgia, serif)',
		color: 'var(--text-primary, inherit)'
	},
	'.cm-distill-proof-divider': {
		paddingTop: '6px',
		paddingBottom: '2px'
	},
	'.cm-distill-proof-heading': {
		fontFamily: 'var(--font-serif, Georgia, serif)',
		fontStyle: 'italic',
		fontWeight: '600',
		color: 'var(--text-muted, #64748b)'
	},
	'.cm-distill-step-english': {
		fontFamily: 'var(--font-serif, Georgia, serif)',
		paddingLeft: '6px'
	},
	'.cm-distill-step-lean': {
		fontFamily: 'var(--font-mono, monospace)',
		backgroundColor: 'color-mix(in srgb, var(--surface-muted, #94a3b8) 8%, transparent)',
		borderRadius: '3px'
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
