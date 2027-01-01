/** The address of a link in a document that may be opened in the browser, once the person has seen it. Any other kind of address could start a program. */
export function addressOf(link: string): string | undefined {
	if (link.length > 2000) return undefined;
	try {
		const url = new URL(link);
		// With a name before `@`, an address looks like it leads somewhere else.
		const isPlain = url.username === '' && url.password === '';
		// `href` has the letters of other alphabets in the name of a site as `xn--…`.
		return ['https:', 'http:', 'mailto:'].includes(url.protocol) && isPlain ? url.href : undefined;
	} catch {
		return undefined;
	}
}
