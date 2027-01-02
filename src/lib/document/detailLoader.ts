import type { InteractiveStep } from '../lean/client.ts';
import { detailNode } from './reconcile.ts';
import type { toLoad } from './levels.ts';
import type { StepNode } from './types.ts';

type Missing = ReturnType<typeof toLoad>[number];

/**
 * Asks Lean for the explanations that a reader has opened. Lean's answer about a document only says that there are some, so whoever shows a document needs this, or
 * they stay "…". Nothing is asked for twice, and what comes for an older text is left.
 */
export interface DetailLoader {
	load(missing: Missing[]): void;
	dispose(): void;
}

export function createDetailLoader(options: {
	/** `null` if Lean did not answer. A session can end while the computer sleeps, and the next one is there a moment later. */
	ask: (declName: string, leanId: string) => Promise<InteractiveStep[] | null>;
	/** What the text is now. Another text has other explanations. */
	version: () => unknown;
	/** Put the explanations into the document: see `withDetails`. */
	onload: (stepId: string, leanId: string, details: StepNode[]) => void;
	/** How long to wait before Lean is asked again. It is twice as long each time. */
	delayMs?: number;
}): DetailLoader {
	const { ask, version, onload, delayMs = 500 } = options;
	let about = version();
	const asked = new Set<string>();
	let unanswered = 0;
	let isDisposed = false;

	const request = async ({ declName, stepId, leanId }: Missing) => {
		const text = about;
		const isStillThis = () => !isDisposed && version() === text && about === text;
		const steps = await ask(declName, leanId).catch(() => null);
		if (!isStillThis()) return;
		if (steps) {
			unanswered = 0;
			onload(
				stepId,
				leanId,
				steps.flatMap((s, i) => detailNode(s, `${leanId}_${i}`) ?? [])
			);
		} else if (unanswered < 5) {
			setTimeout(
				() => isStillThis() && void request({ declName, stepId, leanId }),
				delayMs * 2 ** unanswered++
			);
		} else asked.delete(leanId);
	};

	return {
		load(missing) {
			if (version() !== about) {
				about = version();
				asked.clear();
				unanswered = 0;
			}
			for (const one of missing) {
				if (asked.has(one.leanId)) continue;
				asked.add(one.leanId);
				void request(one);
			}
		},
		dispose: () => (isDisposed = true)
	};
}
