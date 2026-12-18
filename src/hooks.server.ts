import type { Handle } from '@sveltejs/kit';
import { sequence } from '@sveltejs/kit/hooks';
import { withClerkHandler } from 'svelte-clerk/server';
import { connectDatabase } from '$lib/server/db';
import { handleAdmin } from '$lib/server/admin';
import { protectRoutes } from '$lib/server/auth';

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
	// Temporary unauthenticated E2E route for local Lean LSP + UI testing without Clerk/MongoDB.
	if (event.url.pathname.startsWith('/e2e-lean') || event.url.pathname === '/favicon.ico') {
		return resolve(event);
	}
	return authenticatedHandle({ event, resolve });
};
