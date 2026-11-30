import { buildClerkProps } from 'svelte-clerk/server';
import { isAdmin } from '$lib/server/roles';
import type { LayoutServerLoad } from './$types';

export const load: LayoutServerLoad = ({ locals }) => {
	const auth = locals.auth();
	return {
		...buildClerkProps(auth),
		isAdmin: Boolean(auth.userId) && isAdmin(auth.sessionClaims)
	};
};
