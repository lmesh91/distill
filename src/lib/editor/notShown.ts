import type { DocumentInspection, InteractiveStep } from '../lean/client.ts';

const allOf = (steps: InteractiveStep[]): InteractiveStep[] =>
	steps.flatMap((step) => [step, ...allOf(step.children)]);

/**
 * The names, in Lean, of what the proof around `line` says without a reason that holds. What comes after it can use it, but nobody should take it for
 * something that they know.
 */
export function notShownAt(inspection: DocumentInspection | null, line: number): Set<string> {
	const names = new Set<string>();
	const shown = new Set<string>();
	const around = inspection?.declarations.find(
		({ span }) => span.startLine <= line && line <= span.endLine
	);
	for (const { admitted, leanSource } of allOf(around?.steps ?? [])) {
		const code = leanSource ?? '';
		// Two facts can have one name, in two cases. Then nobody can tell from it which one this is.
		const [, name, several] = /^\s*(?:have|obtain)\s+(?:([^\s⟨:]+)|⟨(.*?)⟩\s*:)/s.exec(code) ?? [];
		const all = name ? [name] : (several?.split(/[⟨⟩,\s]+/).filter(Boolean) ?? []);
		for (const each of all) (admitted && /\bsorry\b/.test(code) ? names : shown).add(each);
	}
	for (const name of shown) names.delete(name);
	return names;
}
