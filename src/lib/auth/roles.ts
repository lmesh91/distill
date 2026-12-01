/**
 * Administrator status lives in Clerk `publicMetadata.role` and is copied into
 * the session token as `metadata.role`. See docs/api/README.md.
 */
export function isAdmin(sessionClaims: CustomJwtSessionClaims | null | undefined): boolean {
	return sessionClaims?.metadata?.role === 'admin';
}
