import { env } from '$env/dynamic/public';
import { siteOrigin } from '$lib/seo';
import type { RequestHandler } from './$types';

export const GET: RequestHandler = () => {
	const origin = siteOrigin(env.PUBLIC_SITE_URL);
	// Do not publish a localhost or inferred preview-domain sitemap before deployment is configured.
	if (!origin) return new Response(null, { status: 404 });
	return new Response(
		`<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9"><url><loc>${origin}/</loc></url></urlset>`,
		{
			headers: {
				'Content-Type': 'application/xml; charset=utf-8',
				'Cache-Control': 'public, max-age=3600'
			}
		}
	);
};
