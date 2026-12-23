import type { DocumentInspection } from '$lib/lean/client';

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
