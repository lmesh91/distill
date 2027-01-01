/** What the insert menu can insert, and the placeholders in it that the author fills in. */

export interface Template {
	/** Typing one of these offers the template. The first one is its name. */
	words: string[];
	label: string;
	text: string;
}

const DEFINED = 'distill def <title>\n  Let <objects>.\n';
const PROVED = '\n  <statement>\nproof\n  <proof>';

export const TEMPLATES: Template[] = [
	{ words: ['theorem'], label: 'Theorem', text: `distill theorem <title>${PROVED}` },
	{ words: ['lemma'], label: 'Lemma', text: `distill lemma <title>${PROVED}` },
	{
		words: ['definition', 'def'],
		label: 'Definition of a property',
		text: `${DEFINED}  We say that <new property> if <meaning>.`
	},
	{
		words: ['noun'],
		label: 'Definition of a kind of object',
		text: `${DEFINED}  A <new kind> is a <known kind> <name> such that <meaning>.`
	},
	{
		words: ['operation'],
		label: 'Definition of an object',
		text: `${DEFINED}  We define the <new object> to be <value>.`
	},
	{
		words: ['function'],
		label: 'Definition of a function',
		text: 'distill def <title>\n  We define a function <name> from <domain> to <codomain> by <equations>.'
	},
	{
		words: ['phrase'],
		label: 'New words for a property',
		text: 'distill phrase\n  Let <objects>.\n  We say that <new property> if <meaning>.'
	},
	{ words: ['example'], label: 'Example', text: `distill example${PROVED}` }
];

const PLACEHOLDERS = [...new Set(TEMPLATES.flatMap((t) => t.text.match(/<[^<>]+>/g) ?? []))];

/** Every placeholder in `text`, such as `<title>`, from first to last. */
export function placeholdersIn(text: string): Array<{ from: number; to: number }> {
	return [...text.matchAll(new RegExp(PLACEHOLDERS.join('|'), 'g'))].map((m) => ({
		from: m.index,
		to: m.index + m[0].length
	}));
}
