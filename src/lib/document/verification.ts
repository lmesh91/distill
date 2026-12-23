import type { DocumentInspection } from '$lib/lean/client';

/**
 * The declarations of which the generated Lean says something else than the document, or nothing. `null` if
 * Lean has not looked at both.
 */
export function statedDifferently(
	document: DocumentInspection | null,
	generated: DocumentInspection | null
): string[] | null {
	if (!document || !generated) return null;
	const said = new Map<string, (string | null | undefined)[]>();
	for (const d of generated.declarations)
		said.set(d.declName, [...(said.get(d.declName) ?? []), d.type]);
	// Examples have no names, so they are taken in their order.
	return document.declarations
		.filter((d) => said.get(d.declName)?.shift() !== d.type)
		.map((d) => d.title ?? d.declName);
}

/**
 * Whether everything in the document is checked. What is shown is not enough to know that: the
 * account has to be there, too, and to say so.
 */
export function isFullyVerified(inspection: DocumentInspection | null): boolean {
	return (
		inspection?.accounting?.isVerified === true &&
		inspection.declarations.every((d) => d.verification?.status === 'verified')
	);
}
