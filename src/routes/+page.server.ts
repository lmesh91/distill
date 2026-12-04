import { env } from '$env/dynamic/public';
import { siteOrigin } from '$lib/seo';
import type { PageServerLoad } from './$types';

export const load: PageServerLoad = () => ({ siteOrigin: siteOrigin(env.PUBLIC_SITE_URL) });
