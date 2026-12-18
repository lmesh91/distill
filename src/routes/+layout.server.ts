import { buildClerkProps } from 'svelte-clerk/server';
import type { LayoutServerLoad } from './$types';

export const load: LayoutServerLoad = ({ locals, url }) => {
	// Temporary unauthenticated E2E sandbox route skips Clerk server props.
	if (url.pathname.startsWith('/e2e-lean') || typeof locals.auth !== 'function') {
		return { skipClerk: true };
	}
	return {
		skipClerk: false,
		...buildClerkProps(locals.auth())
	};
};
