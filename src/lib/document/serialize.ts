import { leadingWhitespace, type HybridDocument } from './types.ts';
import { hasActiveDistillEnglishOpen, wrapProseLinesForLean } from './prose.ts';

/** Serialize the hybrid document into the single authoritative `.lean` file sent to Lean 4. */
export function serializeHybrid(doc: HybridDocument): string {
	if (!doc.structuredFromLean || doc.declarations.length === 0) {
		const raw = wrapProseLinesForLean(doc.preambleLines, true).join('\n');
		const hasDistillDecl = /^\s*distill\s+(theorem|lemma|example|def|structure|inductive)\b/m.test(raw);
		if (hasDistillDecl && !/^\s*import\s+Distill\b/m.test(raw)) {
			const needsOpen = !/^\s*open\s+.*Distill\.English\b/m.test(raw);
			const prefix = needsOpen ? 'import Distill\nopen Distill Distill.English\n\n' : 'import Distill\n\n';
			return prefix + raw;
		}
		if (hasDistillDecl && !/^\s*open\s+.*Distill\.English\b/m.test(raw)) {
			return raw.replace(/^(\s*import\s+Distill\b[^\n]*)/m, '$1\nopen Distill Distill.English');
		}
		return raw;
	}

	const out: string[] = [];
	const needsEnglishOpen = doc.declarations.some(
		(d) => d.headerOrigin === 'english' || d.steps.some((s) => s.origin === 'english')
	);

	const wrappedPreamble = wrapProseLinesForLean(doc.preambleLines, false);
	const hasDistillEnglishOpen = hasActiveDistillEnglishOpen(wrappedPreamble);
	for (const line of wrappedPreamble) {
		out.push(line);
	}

	// Ensure `open Distill.English` is active when hybrid contains English steps/headers
	if (needsEnglishOpen && !hasDistillEnglishOpen) {
		let injected = false;
		for (let idx = 0; idx < out.length; idx++) {
			if (out[idx].trim() === 'open Distill') {
				const ind = leadingWhitespace(out[idx]);
				out[idx] = `${ind}open Distill Distill.English`;
				injected = true;
				break;
			}
		}
		if (!injected) {
			const insertAt = out.findIndex((l) => l.trim().startsWith('import '));
			if (insertAt >= 0) {
				out.splice(insertAt + 1, 0, 'open Distill Distill.English');
			} else if (out.length > 0 || doc.declarations.length > 0) {
				out.unshift('import Distill', 'open Distill Distill.English', '');
			}
		}
	}

	for (const decl of doc.declarations) {
		for (const l of decl.rawHeaderLines) out.push(l);
		for (const st of decl.steps) {
			for (const l of st.rawLines) out.push(l);
		}
		for (const l of wrapProseLinesForLean(decl.trailingLines, false)) out.push(l);
	}

	return out.join('\n');
}

/** Compute 0-based hybrid line numbers for every declaration and step. */
export function computeHybridLineSpans(doc: HybridDocument): {
	preambleCount: number;
	declSpans: Array<{
		headerStart: number;
		headerEnd: number;
		stepSpans: Array<{ start: number; end: number }>;
	}>;
} {
	if (!doc.structuredFromLean || doc.declarations.length === 0) {
		return { preambleCount: doc.preambleLines.length, declSpans: [] };
	}

	const needsEnglishOpen = doc.declarations.some(
		(d) => d.headerOrigin === 'english' || d.steps.some((s) => s.origin === 'english')
	);
	const hasDistillEnglishOpen = hasActiveDistillEnglishOpen(doc.preambleLines);
	const hasPlainOpen = doc.preambleLines.some((l) => l.trim() === 'open Distill');
	const hasImport = doc.preambleLines.some((l) => l.trim().startsWith('import '));
	let extraPreamble = 0;
	if (needsEnglishOpen && !hasDistillEnglishOpen && !hasPlainOpen) {
		extraPreamble = hasImport ? 1 : doc.preambleLines.length > 0 || doc.declarations.length > 0 ? 3 : 0;
	}

	let cursor = doc.preambleLines.length + extraPreamble;
	const declSpans = doc.declarations.map((decl) => {
		const headerStart = cursor;
		cursor += decl.rawHeaderLines.length;
		const headerEnd = cursor;
		const stepSpans = decl.steps.map((st) => {
			const start = cursor;
			cursor += st.rawLines.length;
			return { start, end: cursor };
		});
		cursor += decl.trailingLines.length;
		return { headerStart, headerEnd, stepSpans };
	});

	return { preambleCount: doc.preambleLines.length + extraPreamble, declSpans };
}

/** Flatten branch containers (`·`, `case`) into leaf steps while preserving nesting depth. */
