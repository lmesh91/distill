/**
 * Typesets a formula. The LaTeX that Lean sends can name an explanation for a part of a formula with `\\htmlData`, which
 * only becomes a `data-says` attribute. Nothing else that a formula could ask the page for is allowed.
 */
import katex, { type KatexOptions } from 'katex';

const settings: KatexOptions = {
	throwOnError: false,
	strict: false,
	trust: ({ command, ...context }) =>
		command === '\\htmlData' &&
		'attributes' in context &&
		Object.keys(context.attributes).every((name) => name === 'data-says')
};

/** The formula as HTML, for a page that is made from text */
export const typesetAsHtml = (latex: string, displayMode = false): string =>
	katex.renderToString(latex, { ...settings, displayMode });

export function typeset(
	latex: string,
	element: HTMLElement,
	options: { output?: 'html' | 'htmlAndMathml' } = {}
): void {
	katex.render(latex, element, { ...settings, ...options });
}

/** The key of the explanation of the part of a formula that `target` belongs to, as in `minusNat`. */
export const explanationAt = (target: Element): string | null =>
	target.closest('[data-says]')?.getAttribute('data-says') ?? null;
