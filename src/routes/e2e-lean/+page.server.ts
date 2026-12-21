import { error } from '@sveltejs/kit';
import { e2eEnabled } from '$lib/server/e2e';
import type { PageServerLoad } from './$types';

export const load: PageServerLoad = () => {
	if (!e2eEnabled()) error(404, 'Not found');
};
