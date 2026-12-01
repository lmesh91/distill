import { error } from '@sveltejs/kit';
import { listAdminLevels, type AdminLevelSummary } from '$lib/server/adminLevels';
import { getLevels } from '$lib/server/collections';
import { requireAdmin } from '$lib/server/roles';
import type { PageServerLoad } from './$types';

export const load: PageServerLoad = async ({ locals }) => {
	requireAdmin(locals);

	let levels: AdminLevelSummary[];
	try {
		levels = await listAdminLevels(getLevels());
	} catch (err) {
		console.error('Loading levels for administrator dashboard failed:', err);
		error(503, 'Could not load levels');
	}

	const enabled = levels.filter((level) => level.published).length;

	return {
		levels,
		counts: {
			total: levels.length,
			enabled,
			disabled: levels.length - enabled
		}
	};
};
