import { createSteady } from '$lib/editor/steady';
import type { Desk, DeskState } from '$lib/platform/platform';
import type { Problem } from '../shell/bridge';

async function orThrow<T extends object>(
	result: Promise<T | Problem | undefined>
): Promise<T | undefined> {
	const value = await result;
	if (value && 'problem' in value) throw new Error(value.problem);
	return value as T | undefined;
}

/**
 * The page's side of the author's documents. The program around it knows how they are to their files and drafts
 * (`documents.ts`), and this only says what the page shows, and hands on what is known about it.
 */
export function createAppDesk(): Desk {
	const { desk } = window.distill;
	/** What the page shows. `version` counts its texts, so that an answer about an older one is noticed. */
	let shown = { id: '', source: '', isSample: false, version: 0 };
	let said = 0;
	/** The author has written this, and it is not only another document. */
	let isTyped = false;
	let known: (DeskState & { version: number }) | undefined;
	const listeners = new Set<(state: DeskState) => void>();

	function state(): DeskState {
		const { id, version } = shown;
		if (known?.id !== id) return { id, notices: [] };
		// Until there is an answer, it is not said that something is saved that was just typed.
		const isBehind = isTyped && known.version < version;
		return isBehind && known.label === 'Saved' ? { ...known, label: 'Edited' } : known;
	}
	const tell = () => listeners.forEach((run) => run(state()));

	const steady = createSteady(
		() => {
			if (said === shown.version) return;
			said = shown.version;
			desk.put(shown.id, shown.version, shown.source, shown.isSample);
		},
		{ quiet: 250, most: 700 }
	);

	desk.onState((next) => {
		known = next;
		tell();
	});
	/** What had the cursor when the window was about to close. */
	let active: Element | null = null;
	/** Until the last key is here. Whoever asks again waits for the same one. */
	let holding: Promise<unknown> | undefined;
	window.distill.onClosing({
		async hold() {
			const page = document.documentElement;
			if (!holding) {
				active = document.activeElement;
				// Nothing on the page can be typed or clicked from here on.
				page.inert = true;
				// The editor hears of the last key, or of a word that is still being composed, a moment later.
				holding = new Promise((resolve) => setTimeout(resolve, 50));
			}
			await holding;
			steady.now();
		},
		letGo() {
			holding = undefined;
			document.documentElement.inert = false;
			if (active instanceof HTMLElement) active.focus();
		}
	});
	window.addEventListener('pagehide', steady.now);

	return {
		hasFiles: true,
		keeper: { name: 'Distill', where: 'on this computer' },
		subscribe(run) {
			listeners.add(run);
			run(state());
			return () => {
				listeners.delete(run);
				steady.now();
			};
		},

		start: desk.opening,
		begin: (source) => ({ id: crypto.randomUUID(), source, isOwn: true }),
		put(id, source, isSample) {
			const isAnother = id !== shown.id;
			if (!isAnother && source === shown.source && isSample === shown.isSample) return;
			// What was typed last in the other one.
			if (isAnother) steady.now();
			shown = { id, source, isSample, version: shown.version + 1 };
			isTyped = !isAnother;
			if (isAnother) steady.now();
			else steady.later();
			tell();
		},
		keep: steady.now,

		list: desk.list,
		openDraft: ({ id }) => orThrow(desk.openDraft(id)),
		remove: ({ id }) => desk.remove(id),

		open: () => orThrow(desk.open()),
		openDropped: (file) => orThrow(desk.openDropped(file)),
		openFileOf: (id) => orThrow(desk.openFileOf(id)),
		async save(id, source, isElsewhere) {
			await orThrow(desk.save(id, source, isElsewhere));
		},
		async export(name, text) {
			await orThrow(desk.export(name, text));
		},

		dismiss: desk.dismiss,
		showDamaged: desk.showDamaged
	};
}
