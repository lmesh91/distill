import { dev } from '$app/environment';
import { env } from '$env/dynamic/private';
import { buildClerkProps } from 'svelte-clerk/server';
import type { LayoutServerLoad } from './$types';

export const load: LayoutServerLoad = ({ locals }) => {
	if (dev && (env.DISTILL_LOCAL_SANDBOX === '1' || process.env.DISTILL_LOCAL_SANDBOX === '1')) {
		return {
			localSandbox: true
		};
	}

	return {
		localSandbox: false,
		...buildClerkProps(locals.auth())
	};
};