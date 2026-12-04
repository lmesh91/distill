import { env } from '$env/dynamic/public';
import { robotsText, siteOrigin } from '$lib/seo';
import type { RequestHandler } from './$types';

export const GET: RequestHandler = () =>
	new Response(robotsText(siteOrigin(env.PUBLIC_SITE_URL)), {
		headers: {
			'Content-Type': 'text/plain; charset=utf-8',
			'Cache-Control': 'public, max-age=3600'
		}
	});
