export const homeTitle = 'Lean Proof Translator & Interactive Learning | Distill';
export const homeDescription =
	'Translate Lean proofs into plain English as you type. Try the live Lean editor, understand each proof step, and learn theorem proving with guided levels.';

/** Only a configured public origin is used for canonicals, never a request's Host header. */
export function siteOrigin(configured: string | undefined): string | null {
	if (!configured?.trim()) return null;
	try {
		const url = new URL(configured.trim());
		if (!['https:', 'http:'].includes(url.protocol) || url.username || url.password) return null;
		return url.origin;
	} catch {
		return null;
	}
}

export function softwareSchema(origin: string | null) {
	return {
		'@context': 'https://schema.org',
		'@type': 'SoftwareApplication',
		name: 'Distill',
		description: homeDescription,
		applicationCategory: 'EducationalApplication',
		operatingSystem: 'Web browser',
		inLanguage: 'en',
		...(origin ? { url: `${origin}/` } : {}),
		featureList: ['Lean proof editor', 'English proof translation', 'Guided theorem-proving levels']
	};
}

export function robotsText(origin: string | null): string {
	return [
		'User-agent: *',
		'Allow: /',
		'Disallow: /app',
		'Disallow: /admin',
		'Disallow: /api',
		'Disallow: /sign-in',
		'Disallow: /sign-up',
		'Disallow: /design',
		...(origin ? [`Sitemap: ${origin}/sitemap.xml`] : []),
		''
	].join('\n');
}
