import { error } from '@sveltejs/kit';
import { isAdmin } from '../auth/roles.ts';

/** Require a verified administrator session before reading data or making changes. */
export function requireAdmin(locals: Pick<App.Locals, 'auth'>): string {
	const { userId, sessionClaims } = locals.auth();
	if (!userId) error(401, 'Unauthorized');
	if (!isAdmin(sessionClaims)) error(403, 'Forbidden');
	return userId;
}
