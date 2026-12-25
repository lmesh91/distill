import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { extname, join, normalize, sep } from 'node:path';

/** Where the page is. It has an origin of its own, so its storage is its own, too. */
export const SCHEME = 'distill';
export const ORIGIN = `${SCHEME}://app`;

const TYPES: Record<string, string> = {
	'.css': 'text/css',
	'.html': 'text/html; charset=utf-8',
	'.js': 'text/javascript',
	'.json': 'application/json',
	'.png': 'image/png',
	'.svg': 'image/svg+xml',
	'.ttf': 'font/ttf',
	'.txt': 'text/plain',
	'.woff': 'font/woff',
	'.woff2': 'font/woff2'
};

/** Only what is in the app can run. Its own inline scripts are known by what they say, with the line ends that a browser reads them with. */
function policy(html: string): string {
	const scripts = [...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(
		([, script]) =>
			`'sha256-${createHash('sha256').update(script.replace(/\r\n?/g, '\n')).digest('base64')}'`
	);
	return [
		"default-src 'none'",
		`script-src 'self' ${scripts.join(' ')}`,
		// The editor and the formulas set styles of their own.
		"style-src 'self' 'unsafe-inline'",
		"img-src 'self' data:",
		"font-src 'self' data:",
		"connect-src 'self'",
		"base-uri 'none'",
		"form-action 'none'",
		"frame-ancestors 'none'"
	].join('; ');
}

/** A file of the page, for a request from it. `root` is where the build has put them. */
export async function servePage(root: string, url: string): Promise<Response> {
	const missing = () => new Response('Not found', { status: 404 });
	let path: string;
	try {
		const { protocol, host, pathname } = new URL(url);
		if (`${protocol}//${host}` !== ORIGIN) return missing();
		path = normalize(join(root, pathname === '/' ? 'index.html' : decodeURIComponent(pathname)));
	} catch {
		return missing();
	}
	const type = TYPES[extname(path)];
	if (!type || !path.startsWith(root + sep)) return missing();
	try {
		const data = await readFile(path);
		const headers = new Headers({ 'Content-Type': type, 'X-Content-Type-Options': 'nosniff' });
		if (extname(path) === '.html')
			headers.set('Content-Security-Policy', policy(data.toString('utf8')));
		return new Response(new Uint8Array(data), { headers });
	} catch {
		return missing();
	}
}
