import type { Diagnostic } from '$lib/lean/client';

export type ResultTone = 'pending' | 'success' | 'warning' | 'error' | 'offline';

export interface LeanResultItem {
	severity: 'error' | 'warning' | 'info';
	label: string;
	// 0-based, as Lean reports it
	line: number;
	character: number;
	message: string;
	/** True when this diagnostic lies within the currently active declaration range. */
	isActive?: boolean;
}

export interface LeanResults {
	tone: ResultTone;
	headline: string;
	errors: number;
	warnings: number;
	items: LeanResultItem[];
}

export interface ActiveLineRange {
	startLine: number;
	endLine: number;
}

// LSP severities: 1 error, 2 warning, 3 information, 4 hint
const severityOrder = { error: 0, warning: 1, info: 2 } as const;

function severityOf(diagnostic: Diagnostic): LeanResultItem['severity'] {
	if (diagnostic.severity === 1) return 'error';
	if (diagnostic.severity === 2) return 'warning';
	return 'info';
}

function plural(count: number, word: string) {
	return `${count} ${word}${count === 1 ? '' : 's'}`;
}

const SORRY_RE = /declaration uses ['`]sorry['`]/i;

/**
 * Translates raw Lean compiler diagnostics into clear, student-friendly mathematical
 * English for English-only mode without leaking Lean syntax jargon or `sorry`.
 */
export function translateDiagnosticForEnglishOnly(rawMessage: string): string {
	const msg = rawMessage.trim();
	if (!msg) return 'This item needs attention.';

	if (SORRY_RE.test(msg)) {
		return 'This proof is still incomplete — add the remaining steps.';
	}

	const unknownIdent = msg.match(/unknown identifier\s+['`]([^'`]+)['`]/i);
	if (unknownIdent) {
		return `Unrecognized mathematical symbol or name "${unknownIdent[1]}". Make sure it is defined or introduced before using it.`;
	}

	const unexpectedTok = msg.match(/unexpected token\s+['`]([^'`]+)['`]/i);
	if (unexpectedTok) {
		return `This statement or expression has a syntax issue near "${unexpectedTok[1]}". Check for unmatched parentheses, braces, or incomplete notation.`;
	}

	if (/application type mismatch|type mismatch/i.test(msg)) {
		return 'The mathematical types in this expression do not match — check that each symbol is used as the right kind of object (for example, a set vs. a logical statement).';
	}

	if (/unsolved goals/i.test(msg)) {
		return 'This proof is not finished yet — there is still a remaining statement to prove.';
	}

	if (/failed to synthesize|don't know how to synthesize/i.test(msg)) {
		return 'Could not automatically determine the mathematical structure or type needed here. Try stating the sets or variables explicitly.';
	}

	if (/failed to infer type of binder/i.test(msg)) {
		return 'Could not determine what kind of object one of the variables is. Try stating it explicitly (for example, "For every set A").';
	}

	if (/no goals to be solved/i.test(msg)) {
		return 'This proof is already complete — no additional steps are needed here.';
	}

	const unusedVar = msg.match(/unused variable\s+['`]([^'`]+)['`]/i);
	if (unusedVar) {
		return `The assumption or variable "${unusedVar[1]}" is not used in this proof.`;
	}

	if (/expected command|unexpected end of input/i.test(msg)) {
		return 'This statement looks incomplete. Click "Edit statement" to check its wording and mathematical notation.';
	}

	// Clean any stray Lean jargon or parser token errors in unrecognized diagnostics
	return msg
		.replace(/\bsorry\b/gi, 'unfinished step')
		.replace(/\bOr\.inl\b/g, 'left case introduction')
		.replace(/\bOr\.inr\b/g, 'right case introduction')
		.replace(/\bFalse\.elim\b/g, 'from a contradiction')
		.replace(
			/unexpected token\s+['`]([^'`]+)['`](?:;\s*expected\s+(?:['`][^'`]+['`]|[^\n.;]+))?/gi,
			'syntax issue near "$1"'
		)
		.replace(/expected token\s+(?:['`][^'`]+['`]|[^\n.;]+)/gi, 'incomplete mathematical notation');
}

/**
 * turns the editor's connection status and Lean's diagnostics into what the results panel shows:
 * a one-line headline and the problems sorted by active-declaration priority, line, then severity
 */
export function summarizeLeanResults(
	status: string,
	diagnostics: Diagnostic[],
	englishOnly = false,
	activeRange: ActiveLineRange | null = null
): LeanResults {
	const items = diagnostics
		.map((diagnostic): LeanResultItem => {
			const severity = severityOf(diagnostic);
			const rawMessage = diagnostic.message.trim();
			const isSorry = SORRY_RE.test(rawMessage);
			const message = englishOnly ? translateDiagnosticForEnglishOnly(rawMessage) : rawMessage;
			const label =
				englishOnly && isSorry
					? 'Incomplete proof'
					: severity === 'error'
						? 'Error'
						: severity === 'warning'
							? 'Warning'
							: 'Info';
			const line = diagnostic.range.start.line;
			const item: LeanResultItem = {
				severity,
				label,
				line,
				character: diagnostic.range.start.character,
				message
			};
			if (activeRange && line >= activeRange.startLine && line <= activeRange.endLine) {
				item.isActive = true;
			}
			return item;
		})
		.sort((a, b) => {
			const aAct = a.isActive ? 0 : 1;
			const bAct = b.isActive ? 0 : 1;
			return (
				aAct - bAct ||
				a.line - b.line ||
				severityOrder[a.severity] - severityOrder[b.severity] ||
				a.character - b.character
			);
		});

	const errors = items.filter((item) => item.severity === 'error').length;
	const warnings = items.filter((item) => item.severity === 'warning').length;
	const counts = { errors, warnings, items };

	if (
		status.startsWith('Disconnected') ||
		status.startsWith('Unable') ||
		status.includes('failed')
	) {
		return { ...counts, tone: 'offline', headline: status };
	}
	if (status.startsWith('Connecting')) {
		return {
			...counts,
			tone: 'pending',
			headline: englishOnly ? 'Connecting to verification engine…' : 'Connecting to Lean…'
		};
	}
	if (status !== 'Done') {
		return { ...counts, tone: 'pending', headline: 'Checking your proof…' };
	}
	if (errors > 0) {
		const parts = [plural(errors, 'error'), ...(warnings > 0 ? [plural(warnings, 'warning')] : [])];
		return { ...counts, tone: 'error', headline: parts.join(', ') };
	}
	if (warnings > 0) {
		const usesSorry = diagnostics.some((d) => SORRY_RE.test(d.message));
		return {
			...counts,
			tone: 'warning',
			headline: usesSorry
				? englishOnly
					? `${plural(warnings, 'incomplete proof')} remaining`
					: `${plural(warnings, 'warning')}: the proof still has a sorry`
				: plural(warnings, 'warning')
		};
	}
	return { ...counts, tone: 'success', headline: 'No errors or warnings' };
}
