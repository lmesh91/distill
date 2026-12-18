import type {
	DocumentInspection,
	InteractiveDecl,
	InteractiveStep,
	TextPart
} from '$lib/lean/client';

export type ProjectedDocument = {
	text: string;
	/** Map from 0-based line number in the projected document → 0-based line number in the active LSP document. */
	lineToSourceLine: Map<number, number>;
	/** Map from 0-based line number in the active LSP document → 0-based line number in the projected document. */
	sourceLineToLine: Map<number, number>;
	/** Total number of expandable implicit details across all steps in the inspection. */
	implicitDetailCount: number;
};

const LATEX_TO_UNICODE: Array<[RegExp, string]> = [
	[/\\subseteq\b/g, '⊆'],
	[/\\supseteq\b/g, '⊇'],
	[/\\notin\b/g, '∉'],
	[/\\in\b/g, '∈'],
	[/\\cap\b/g, '∩'],
	[/\\cup\b/g, '∪'],
	[/\\land\b/g, '∧'],
	[/\\lor\b/g, '∨'],
	[/\\leftrightarrow\b/g, '↔'],
	[/\\to\b/g, '→'],
	[/\\forall\b/g, '∀'],
	[/\\exists\b/g, '∃'],
	[/\\neg\b/g, '¬'],
	[/\\neq\b/g, '≠'],
	[/\\le\b/g, '≤'],
	[/\\ge\b/g, '≥'],
	[/\\emptyset\b/g, '∅'],
	[/\\setminus\b/g, '\\'],
	[/\\alpha\b/g, 'α'],
	[/\\beta\b/g, 'β'],
	[/\\gamma\b/g, 'γ'],
	[/\\langle\b/g, '⟨'],
	[/\\rangle\b/g, '⟩'],
	[/\\\{/g, '{'],
	[/\\\}/g, '}']
];

export function latexToUnicode(src: string): string {
	let out = src;
	for (const [re, rep] of LATEX_TO_UNICODE) {
		out = out.replace(re, rep);
	}
	return out.replace(/\s+/g, ' ').trim();
}

export function renderTextPartsPlain(parts: TextPart[]): string {
	return parts
		.map((part) => {
			if (part.kind === 'atom') return renderTextPartsPlain(part.children);
			if (part.kind === 'math') return latexToUnicode(part.text);
			return part.text;
		})
		.join('')
		.replace(/\s+([.,;:])/g, '$1')
		.trim();
}

/**
 * Extract the preamble lines before the first declaration in `sourceText`, stripping any
 * `@[distill_name ...]` attribute lines immediately preceding the first declaration.
 */
function extractPreambleLines(sourceText: string, declarations: InteractiveDecl[]): string[] {
	const srcLines = sourceText.split('\n');
	if (declarations.length === 0) return srcLines;
	const firstStart = Math.max(0, Math.min(declarations[0].span.startLine, srcLines.length));
	let cut = firstStart;
	while (cut > 0) {
		const prev = srcLines[cut - 1].trim();
		if (prev === '' || prev.startsWith('@[')) {
			cut--;
		} else {
			break;
		}
	}
	return srcLines.slice(0, cut);
}

function normalizePreambleForMode(preambleLines: string[], mode: 'lean' | 'english'): string[] {
	const cleaned = [...preambleLines];
	if (mode === 'english') {
		const hasEnglishOpen = cleaned.some((l) => /\bDistill\.English\b/.test(l));
		if (!hasEnglishOpen) {
			const openIdx = cleaned.findIndex((l) => /^\s*open\s+/.test(l));
			if (openIdx >= 0) {
				cleaned[openIdx] = `${cleaned[openIdx].trimEnd()} Distill.English`;
			} else {
				const importIdx = cleaned.findIndex((l) => /^\s*import\s+/.test(l));
				if (importIdx >= 0) {
					cleaned.splice(importIdx + 1, 0, 'open Distill Distill.English');
				} else {
					cleaned.unshift('import Distill', 'open Distill Distill.English');
				}
			}
		}
	} else {
		// In pure Lean projection, drop `Distill.English` from `open` if present so the Lean view stays pure Lean.
		for (let i = 0; i < cleaned.length; i++) {
			if (/^\s*open\s+/.test(cleaned[i]) && /\bDistill\.English\b/.test(cleaned[i])) {
				const stripped = cleaned[i]
					.replace(/\bDistill\.English\b/g, '')
					.replace(/\s{2,}/g, ' ')
					.trimEnd();
				cleaned[i] = stripped === 'open' ? '' : stripped;
			}
		}
	}
	while (cleaned.length > 0 && cleaned[cleaned.length - 1].trim() === '') {
		cleaned.pop();
	}
	return cleaned;
}

/**
 * Project a structured `DocumentInspection` into a pure regular Lean document (`theorem ... := by`
 * + verified Lean tactics), omitting definitional English-only steps whose `leanSource` is `null`.
 */
export function projectLeanDocument(
	sourceText: string,
	inspection: DocumentInspection
): ProjectedDocument {
	const lines: string[] = [];
	const lineToSourceLine = new Map<number, number>();
	const sourceLineToLine = new Map<number, number>();
	let implicitDetailCount = 0;

	const preamble = normalizePreambleForMode(
		extractPreambleLines(sourceText, inspection.declarations),
		'lean'
	);
	for (let i = 0; i < preamble.length; i++) {
		lineToSourceLine.set(lines.length, i);
		sourceLineToLine.set(i, lines.length);
		lines.push(preamble[i]);
	}

	const emitSteps = (steps: InteractiveStep[], depth: number) => {
		const indent = '  '.repeat(depth + 1);
		for (const step of steps) {
			implicitDetailCount += step.implicitDetails.length;
			const srcLine = step.leanSpans[0]?.startLine;
			// Definitional English-only steps (e.g. "By the definition of subset, it suffices...")
			// intentionally set `leanSource = null` and are omitted from the Lean proof.
			const leanText =
				step.leanSource !== undefined && step.leanSource !== null
					? step.leanSource.trim()
					: step.sourceMode === 'lean' && step.tactic
						? step.tactic.trim()
						: '';

			if (leanText !== '') {
				const firstProjectedLine = lines.length;
				for (const subline of leanText.split('\n')) {
					const projLine = lines.length;
					if (srcLine !== undefined) {
						lineToSourceLine.set(projLine, srcLine);
					}
					lines.push(`${indent}${subline.trim()}`);
				}
				if (srcLine !== undefined && !sourceLineToLine.has(srcLine)) {
					sourceLineToLine.set(srcLine, firstProjectedLine);
				}
			}
			if (step.children.length > 0) {
				emitSteps(step.children, depth + 1);
			}
		}
	};

	const srcLines = sourceText.split('\n');
	for (const decl of inspection.declarations) {
		if (lines.length > 0) lines.push('');
		const header = decl.leanHeader?.trim();
		if (header) {
			for (const hline of header.split('\n')) {
				lineToSourceLine.set(lines.length, decl.span.startLine);
				lines.push(hline);
			}
		} else {
			const fallback = srcLines[decl.span.startLine] ?? `theorem ${decl.declName} := by`;
			lineToSourceLine.set(lines.length, decl.span.startLine);
			lines.push(fallback);
		}
		if (!sourceLineToLine.has(decl.span.startLine)) {
			sourceLineToLine.set(decl.span.startLine, lines.length - 1);
		}

		if (decl.steps.length === 0) {
			// Term-mode or empty proof fallback: keep original body lines if any
			const bodySlice = srcLines.slice(decl.span.startLine + 1, decl.span.endLine + 1);
			for (let idx = 0; idx < bodySlice.length; idx++) {
				lineToSourceLine.set(lines.length, decl.span.startLine + 1 + idx);
				lines.push(bodySlice[idx]);
			}
		} else {
			emitSteps(decl.steps, 0);
		}
	}

	return {
		text: lines.join('\n') + '\n',
		lineToSourceLine,
		sourceLineToLine,
		implicitDetailCount
	};
}

/**
 * Project a structured `DocumentInspection` into an Obsidian-style English Distill document
 * (`distill theorem ...` + `proof` + English steps), optionally rendering expandable implicit
 * details as indented `-- [implicit] ...` lines beneath the step that performed them.
 */
export function projectEnglishDocument(
	sourceText: string,
	inspection: DocumentInspection,
	options?: { showImplicitDetails?: boolean }
): ProjectedDocument {
	const showImplicitDetails = options?.showImplicitDetails ?? false;
	const lines: string[] = [];
	const lineToSourceLine = new Map<number, number>();
	const sourceLineToLine = new Map<number, number>();
	let implicitDetailCount = 0;

	const preamble = normalizePreambleForMode(
		extractPreambleLines(sourceText, inspection.declarations),
		'english'
	);
	for (let i = 0; i < preamble.length; i++) {
		lineToSourceLine.set(lines.length, i);
		sourceLineToLine.set(i, lines.length);
		lines.push(preamble[i]);
	}

	const emitSteps = (steps: InteractiveStep[], depth: number) => {
		const indent = '  '.repeat(depth + 1);
		for (const step of steps) {
			const srcLine = step.leanSpans[0]?.startLine;
			const engText = (step.englishSource?.trim() || renderTextPartsPlain(step.text)).trim();
			if (engText !== '') {
				const firstProjectedLine = lines.length;
				for (const subline of engText.split('\n')) {
					const projLine = lines.length;
					if (srcLine !== undefined) {
						lineToSourceLine.set(projLine, srcLine);
					}
					lines.push(`${indent}${subline.trim()}`);
				}
				if (srcLine !== undefined && !sourceLineToLine.has(srcLine)) {
					sourceLineToLine.set(srcLine, firstProjectedLine);
				}
			}

			if (step.implicitDetails.length > 0) {
				implicitDetailCount += step.implicitDetails.length;
				if (showImplicitDetails) {
					for (const detail of step.implicitDetails) {
						const projLine = lines.length;
						if (srcLine !== undefined) {
							lineToSourceLine.set(projLine, srcLine);
						}
						const summary = detail.summary.trim();
						lines.push(`${indent}  -- [implicit] ${summary}`);
					}
				}
			}

			if (step.children.length > 0) {
				emitSteps(step.children, depth + 1);
			}
		}
	};

	for (const decl of inspection.declarations) {
		if (lines.length > 0) lines.push('');
		const header = decl.englishHeader?.trim() || `distill theorem ${decl.title || decl.declName}`;
		for (const hline of header.split('\n')) {
			lineToSourceLine.set(lines.length, decl.span.startLine);
			lines.push(hline);
		}
		if (!sourceLineToLine.has(decl.span.startLine)) {
			sourceLineToLine.set(decl.span.startLine, lines.length - 1);
		}
		lineToSourceLine.set(lines.length, decl.span.startLine);
		lines.push('proof');
		emitSteps(decl.steps, 0);
	}

	return {
		text: lines.join('\n') + '\n',
		lineToSourceLine,
		sourceLineToLine,
		implicitDetailCount
	};
}

/**
 * Insert or remove indented `-- [implicit] ...` lines inside an existing English document without
 * disturbing any other edits the user has made in the English editor.
 */
export function applyImplicitDetailsToEnglishDoc(
	englishDoc: string,
	inspection: DocumentInspection,
	showImplicitDetails: boolean
): string {
	// First strip any existing `-- [implicit]` lines so toggling is idempotent.
	const baseLines = englishDoc.split('\n').filter((l) => !/^\s*--\s*\[implicit\]/.test(l));
	if (!showImplicitDetails) return baseLines.join('\n');

	// Map each step's startLine (0-based in the English doc when English is active) to its implicitDetails.
	const detailsByLine = new Map<number, string[]>();
	const collect = (steps: InteractiveStep[]) => {
		for (const step of steps) {
			if (step.implicitDetails.length > 0 && step.leanSpans[0]) {
				const line = step.leanSpans[0].startLine;
				const existing = detailsByLine.get(line) ?? [];
				for (const d of step.implicitDetails) {
					existing.push(d.summary.trim());
				}
				detailsByLine.set(line, existing);
			}
			if (step.children.length > 0) collect(step.children);
		}
	};
	for (const decl of inspection.declarations) collect(decl.steps);

	const out: string[] = [];
	for (let i = 0; i < baseLines.length; i++) {
		const line = baseLines[i];
		out.push(line);
		const details = detailsByLine.get(i);
		if (details && details.length > 0) {
			const leading = line.match(/^(\s*)/)?.[1] ?? '  ';
			for (const summary of details) {
				out.push(`${leading}  -- [implicit] ${summary}`);
			}
		}
	}
	return out.join('\n');
}
