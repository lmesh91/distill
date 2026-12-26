import type { Answer, PageNow, Problem } from './bridge.ts';
import type { Documents } from './documents.ts';

export const text = (value: unknown): string => {
	if (typeof value !== 'string') throw new TypeError('Expected a text');
	return value;
};

/** What the page says that it has. Nothing here trusts that it is a page of ours that says it. */
export function pageNow(value: unknown): PageNow {
	const { shown, waiting } = (value ?? {}) as Partial<PageNow>;
	if (!Array.isArray(waiting)) throw new TypeError('Expected the texts of the page');
	return {
		shown: text(shown),
		waiting: waiting.map(({ id, version, source, isSample }) => ({
			id: text(id),
			version: Number(version),
			source: text(source),
			isSample: isSample === true
		}))
	};
}

/**
 * Answers a question of the page after taking what the page has, so the answer is about what the author sees. What the page is told
 * about an error is in words for the author.
 */
export const answerWith =
	<T>(documents: Pick<Documents, 'hear'>, what: (...values: unknown[]) => Promise<T> | T) =>
	async (page: unknown, ...values: unknown[]): Promise<Answer<T | Problem>> => {
		let taken: number[] = [];
		try {
			taken = documents.hear(pageNow(page));
			return { taken, value: await what(...values) };
		} catch (error) {
			console.error(error);
			return { taken, value: { problem: 'This did not work.' } };
		}
	};
