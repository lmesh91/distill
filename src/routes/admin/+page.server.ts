import { error } from '@sveltejs/kit';
import { listAdminLevels } from '$lib/server/adminLevels';
import { getLevels } from '$lib/server/collections';
import { requireAdmin } from '$lib/server/roles';
import type { PageServerLoad } from './$types';

export const load: PageServerLoad = async ({ locals }) => {
	requireAdmin(locals);
	try {
		const levels = await listAdminLevels(getLevels());
		const enabled = levels.filter((level) => level.published).length;
		return { counts: { total: levels.length, enabled, disabled: levels.length - enabled } };
	} catch (err) {
		console.error('Loading administrator dashboard failed:', err);
		error(503, 'Could not load the administrator dashboard. Try again in a moment.');
	}
};
