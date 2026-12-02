import { json } from '@sveltejs/kit';
import { setLevelPublished } from '$lib/server/adminLevels';
import { readJsonBody } from '$lib/server/body';
import { getLevels } from '$lib/server/collections';
import { requireAdmin } from '$lib/server/roles';
import type { RequestHandler } from './$types';

const maxBodyBytes = 4 * 1024;

export const PATCH: RequestHandler = async ({ locals, params, request }) => {
	requireAdmin(locals);

	const parsed = await readJsonBody(request, maxBodyBytes);
	if (!parsed.ok) return parsed.response;

	const body = parsed.body;
	if (
		!body ||
		typeof body !== 'object' ||
		typeof (body as { published?: unknown }).published !== 'boolean'
	) {
		return json({ error: '`published` must be a boolean' }, { status: 400 });
	}

	const published = (body as { published: boolean }).published;

	let result;
	try {
		result = await setLevelPublished(getLevels(), params.id, published);
	} catch (err) {
		console.error('Updating level published state failed:', err);
		return json({ error: 'Could not update level status' }, { status: 503 });
	}

	if (!result.ok) {
		return result.reason === 'invalid_id'
			? json({ error: 'Invalid level id' }, { status: 400 })
			: json({ error: 'Level not found' }, { status: 404 });
	}

	return json({
		id: result.id,
		slug: result.slug,
		title: result.title,
		published: result.published
	});
};
