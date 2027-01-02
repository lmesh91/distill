import type { InteractiveStep } from '../lean/client.ts';
import { detailNode } from './reconcile.ts';
import type { toLoad } from './levels.ts';
import type { StepNode } from './types.ts';

type Missing = ReturnType<typeof toLoad>[number];

/**
 * Gets the explanations that a reader has opened. Lean's answer about a document only says that there are some, so whoever shows a
 * document needs this, or they stay "…".
 *
 * What Lean has said about a text is kept as long as that is the text. Whenever an explanation is missing in the document, whatever has
 * taken it away, it is put there again, and Lean is only asked for what it has not said yet.
 */
export interface DetailLoader {
	load(missing: Missing[]): void;
	dispose(): void;
}

const MOST_TRIES = 6;

export function createDetailLoader(options: {
	/** `null` if Lean did not answer. A session can end while the computer sleeps, and the next one is there a moment later. */
	ask: (declName: string, leanId: string) => Promise<InteractiveStep[] | null>;
	/** Another one after each edit, also if the text is then as it was before: Lean could have seen the one in between. */
	version: () => number;
	/** Put the explanations into the document: see `withDetails`. */
	onload: (stepId: string, leanId: string, details: StepNode[]) => void;
	/** How long to wait before Lean is asked again. It is twice as long each time. */
	delayMs?: number;
}): DetailLoader {
	const { ask, version, onload, delayMs = 500 } = options;
	/** What is known about one version of the text */
	const begin = () => ({
		version: version(),
		said: new Map<string, StepNode[]>(),
		underway: new Set<string>()
	});
	let now = begin();
	let isDisposed = false;

	/** `undefined` if Lean does not answer, or if nobody needs it any more. */
	async function find({ declName, leanId }: Missing, isNeeded: () => boolean) {
		for (let i = 0; i < MOST_TRIES && isNeeded(); i++) {
			const steps = await ask(declName, leanId).catch(() => null);
			if (steps) return steps.flatMap((s, i) => detailNode(s, `${leanId}_${i}`) ?? []);
			if (i < MOST_TRIES - 1) await new Promise((next) => setTimeout(next, delayMs * 2 ** i));
		}
		return undefined;
	}

	async function bring(one: Missing) {
		const text = now;
		const isNeeded = () => !isDisposed && version() === text.version;
		text.underway.add(one.leanId);
		const details = await (text.said.get(one.leanId) ?? find(one, isNeeded));
		text.underway.delete(one.leanId);
		if (!details || !isNeeded()) return;
		text.said.set(one.leanId, details);
		onload(one.stepId, one.leanId, details);
	}

	return {
		load(missing) {
			if (isDisposed) return;
			if (version() !== now.version) now = begin();
			for (const one of missing) if (!now.underway.has(one.leanId)) void bring(one);
		},
		dispose: () => void (isDisposed = true)
	};
}
