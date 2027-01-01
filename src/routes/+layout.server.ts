import { buildClerkProps } from 'svelte-clerk/server';
import type { LayoutServerLoad } from './$types';

export const load: LayoutServerLoad = ({ locals }) => {
	// Only the browser-suite page is served without Clerk (see `hooks.server.ts`).
	if (typeof locals.auth !== 'function') {
		return { skipClerk: true };
	}
	return {
		skipClerk: false,
		...buildClerkProps(locals.auth())
	};
};
