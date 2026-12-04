import assert from 'node:assert/strict';
import { test } from 'node:test';
import { robotsText, siteOrigin, softwareSchema } from './seo.ts';

test('canonical origins exclude tracking, fragments, paths, and embedded credentials', () => {
	assert.equal(siteOrigin(' https://distill.test/path?tracking=1#proof '), 'https://distill.test');
	for (const bad of [
		undefined,
		'',
		'not a URL',
		'javascript:alert(1)',
		'https://user:secret@distill.test'
	]) {
		assert.equal(siteOrigin(bad), null);
	}
});

test('crawl controls advertise only a configured sitemap and exclude private routes', () => {
	const configured = robotsText('https://distill.test');
	assert.match(configured, /Allow: \/\n/);
	assert.match(configured, /Disallow: \/app\n/);
	assert.match(configured, /Disallow: \/api\n/);
	assert.match(configured, /Sitemap: https:\/\/distill.test\/sitemap.xml/);
	assert.doesNotMatch(robotsText(null), /Sitemap:|localhost/);
});

test('application markup uses real features and omits an unconfigured public URL', () => {
	assert.equal(softwareSchema('https://distill.test').url, 'https://distill.test/');
	assert.equal('url' in softwareSchema(null), false);
	assert.equal(softwareSchema(null).applicationCategory, 'EducationalApplication');
	assert.equal('aggregateRating' in softwareSchema(null), false);
});
