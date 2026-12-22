import type { Handle } from '@sveltejs/kit';
import { sequence } from '@sveltejs/kit/hooks';
import { withClerkHandler } from 'svelte-clerk/server';
import { connectDatabase } from '$lib/server/db';
import { handleAdmin } from '$lib/server/admin';
import { protectRoutes } from '$lib/server/auth';
import { e2eEnabled } from '$lib/server/e2e';

const authenticatedHandle = sequence(
	withClerkHandler(),
	protectRoutes,
	handleAdmin,
	async ({ event, resolve }) => {
		await connectDatabase();
		return resolve(event);
	}
);

export const handle: Handle = async ({ event, resolve }) => {
	// The browser suites open the editor without Clerk or MongoDB; see `$lib/server/e2e`.
	const isTestPage = event.url.pathname === '/e2e-lean' || event.url.pathname === '/favicon.ico';
	if (e2eEnabled() && isTestPage) return resolve(event);
	return authenticatedHandle({ event, resolve });
};
