import { error, fail } from '@sveltejs/kit';
import {
	listAdminLevels,
	setLevelPublished,
	type AdminLevelSummary
} from '$lib/server/adminLevels';
import { getLevels } from '$lib/server/collections';
import { requireAdmin } from '$lib/server/roles';
import type { Actions, PageServerLoad } from './$types';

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

export const actions: Actions = {
	togglePublished: async ({ request, locals }) => {
		requireAdmin(locals);

		const formData = await request.formData();
		const id = formData.get('id');
		const publishedRaw = formData.get('published');

		if (typeof id !== 'string' || (publishedRaw !== 'true' && publishedRaw !== 'false')) {
			return fail(400, { error: 'Invalid level toggle request.' });
		}

		const published = publishedRaw === 'true';

		let result;
		try {
			result = await setLevelPublished(getLevels(), id, published);
		} catch (err) {
			console.error('Toggling level published state failed:', err);
			return fail(503, { error: 'Could not update the level. Try again in a moment.' });
		}

		if (!result.ok) {
			return result.reason === 'invalid_id'
				? fail(400, { error: 'Invalid level identifier.' })
				: fail(404, { error: 'That level no longer exists.' });
		}

		return {
			toggled: {
				id: result.id,
				slug: result.slug,
				title: result.title,
				published: result.published
			}
		};
	}
};
