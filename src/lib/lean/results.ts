import type { Diagnostic, LeanViewStatus } from '$lib/lean/client';
import { isUnfinished } from './messages.ts';
import { isAtWork } from '../document/leanStatus.ts';

export type ResultTone = 'pending' | 'success' | 'warning' | 'error' | 'offline';

export interface LeanResultItem {
	severity: 'error' | 'warning' | 'todo' | 'info';
	label: string;
	// 0-based, as Lean reports it
	line: number;
	character: number;
	message: string;
}

export interface LeanResults {
	tone: ResultTone;
	headline: string;
	errors: number;
	warnings: number;
	items: LeanResultItem[];
}

// LSP severities: 1 error, 2 warning, 3 information, 4 hint
const severityOrder = { error: 0, warning: 1, todo: 2, info: 3 } as const;
const labels = { error: 'Error', warning: 'Warning', todo: 'To do', info: 'Info' } as const;

function severityOf(diagnostic: Diagnostic): LeanResultItem['severity'] {
	if (diagnostic.severity === 1) return 'error';
	if (diagnostic.severity === 2) return isUnfinished(diagnostic.message) ? 'todo' : 'warning';
	return 'info';
}

function plural(count: number, word: string) {
	return `${count} ${word}${count === 1 ? '' : 's'}`;
}

/**
 * turns the editor's connection status and Lean's diagnostics into what the results panel shows:
 * a one-line headline and the problems sorted by line, then by severity. `outcome` is what came of the check, if the page knows more than Lean's
 * messages say: a list without errors is no proof that all is right.
 */
export function summarizeLeanResults(
	status: string,
	diagnostics: Diagnostic[],
	outcome?: LeanViewStatus
): LeanResults {
	const items = diagnostics
		.map((diagnostic) => {
			const severity = severityOf(diagnostic);
			return {
				severity,
				label: labels[severity],
				line: diagnostic.range.start.line,
				character: diagnostic.range.start.character,
				message: diagnostic.message.trim()
			};
		})
		.sort(
			(a, b) =>
				a.line - b.line ||
				severityOrder[a.severity] - severityOrder[b.severity] ||
				a.character - b.character
		);

	const errors = items.filter((item) => item.severity === 'error').length;
	const warnings = items.filter((item) => item.severity === 'warning').length;
	const counts = { errors, warnings, items };

	if (!isAtWork(status)) {
		return { ...counts, tone: 'offline', headline: status };
	}
	if (status.startsWith('Connecting')) {
		return { ...counts, tone: 'pending', headline: 'Connecting to Lean…' };
	}
	if (outcome === 'checking') status = 'Checking…';
	else if (outcome && !(outcome === 'idle' && status === 'Checking…')) status = 'Done';
	if (status !== 'Done') {
		return { ...counts, tone: 'pending', headline: 'Checking your proof…' };
	}
	if (errors > 0) {
		const parts = [plural(errors, 'error'), ...(warnings > 0 ? [plural(warnings, 'warning')] : [])];
		return { ...counts, tone: 'error', headline: parts.join(', ') };
	}
	if (outcome === 'error') {
		const headline = 'Lean does not accept this, but has not said why';
		return { ...counts, tone: 'error', headline };
	}
	if (warnings > 0) {
		const usesSorry = items.some((item) => /declaration uses ['`]sorry['`]/.test(item.message));
		return {
			...counts,
			tone: 'warning',
			headline: usesSorry
				? `${plural(warnings, 'warning')}: the proof still has a sorry`
				: plural(warnings, 'warning')
		};
	}
	if (items.some((item) => item.severity === 'todo'))
		return { ...counts, tone: 'warning', headline: 'Not finished' };
	if (outcome === 'idle') return { ...counts, tone: 'warning', headline: 'Not checked' };
	return { ...counts, tone: 'success', headline: 'No errors or warnings' };
}
