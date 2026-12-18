import { dev } from '$app/environment';
import { env } from '$env/dynamic/private';
import { sequence } from '@sveltejs/kit/hooks';
import type { Handle } from '@sveltejs/kit';
import { withClerkHandler } from 'svelte-clerk/server';
import { connectDatabase } from '$lib/server/db';
import { handleAdmin } from '$lib/server/admin';
import { protectRoutes } from '$lib/server/auth';

const prodHandle = sequence(
	withClerkHandler(),
	protectRoutes,
	handleAdmin,
	async ({ event, resolve }) => {
		await connectDatabase();
		return resolve(event);
	}
);

export const handle: Handle = ({ event, resolve }) => {
	if (dev && (env.DISTILL_LOCAL_SANDBOX === '1' || process.env.DISTILL_LOCAL_SANDBOX === '1')) {
		event.locals.auth = (() => ({ userId: 'local-sandbox' })) as unknown as typeof event.locals.auth;
		return resolve(event);
	}
	return prodHandle({ event, resolve });
};
