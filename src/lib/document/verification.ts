import type { DocumentInspection } from '$lib/lean/client';

/** Titles of declarations, by what is wrong with the generated Lean for them. */
export interface Disagreements {
	/** It says something else, or only one of the two has the declaration at all. */
	different: string[];
	/** It is not known what one of them says, so nobody can say that they agree. */
	unknown: string[];
}

/**
 * Compares what Lean understood of the document and of the Lean that was generated for it. `null` if Lean has not
 * looked at both. What Lean prints is never compared: `(0 : ℤ) = 0` and `(0 : ℕ) = 0` are printed alike.
 */
export function statedDifferently(
	document: DocumentInspection | null,
	generated: DocumentInspection | null
): Disagreements | null {
	if (!document || !generated) return null;
	const left = new Map<string, DocumentInspection['declarations']>();
	for (const d of generated.declarations)
		left.set(d.declName, [...(left.get(d.declName) ?? []), d]);
	const titleOf = (d: DocumentInspection['declarations'][number]) => d.title ?? d.declName;
	const found: Disagreements = { different: [], unknown: [] };
	// Examples have no names, so they are taken in their order.
	for (const d of document.declarations) {
		const other = left.get(d.declName)?.shift();
		if (!other) found.different.push(titleOf(d));
		else if (!d.meaning || !other.meaning) found.unknown.push(titleOf(d));
		else if (d.meaning !== other.meaning) found.different.push(titleOf(d));
	}
	for (const more of left.values()) found.different.push(...more.map(titleOf));
	return found;
}

/**
 * Whether everything in the document is checked. What is shown is not enough to know that: the
 * account has to be there, too, and to say so. Lean decides it, by the same rule for the badge and for the survey.
 */
export const isFullyVerified = (inspection: DocumentInspection | null): boolean =>
	inspection?.isVerified === true && inspection.accounting?.isVerified === true;

/** What somebody has to know who gives the generated Lean to others, or nothing if it says the same as the document. */
export function exportNote(found: Disagreements | null): string | null {
	if (!found)
		return 'Distill has not compared the exported Lean with your document, since one of the two is not checked or not finished.';
	if (found.different.length > 0)
		return `The exported Lean does not say the same as your document in ${found.different.join(', ')}. Please report this as a problem in the File menu.`;
	if (found.unknown.length > 0)
		return `Distill does not know whether the exported Lean says the same as your document in ${found.unknown.join(', ')}.`;
	return null;
}
