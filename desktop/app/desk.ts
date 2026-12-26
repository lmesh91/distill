import { titleOf } from '../../src/lib/editor/drafts.ts';
import { createSteady } from '../../src/lib/editor/steady.ts';
import type { Desk, DeskNotice, DeskState, Opening } from '../../src/lib/platform/platform.ts';
import type { Bridge, Problem } from '../shell/bridge.ts';
import { createOutbox } from './outbox.ts';

async function orThrow<T extends object>(
	result: Promise<T | Problem | undefined>
): Promise<T | undefined> {
	const value = await result;
	if (value && 'problem' in value) throw new Error(value.problem);
	return value as T | undefined;
}

/**
 * The page's side of the author's documents. The program around it knows how they are to their files and drafts
 * (`documents.ts`), and this only says what the page shows, and hands on what is known about it. What the program has not taken
 * yet is in the `outbox`, and nowhere else but here, so whoever asks for a document looks there first.
 */
export function createAppDesk(bridge: Pick<Bridge, 'desk' | 'onClosing'>): Desk {
	const { desk } = bridge;
	/** What the page shows. `version` counts its texts, so that an answer about an older one is noticed. */
	let shown = { id: '', source: '', isSample: false, version: 0 };
	/** The author has written this, and it is not only another document. */
	let isTyped = false;
	let known: (DeskState & { version: number }) | undefined;
	const listeners = new Set<(state: DeskState) => void>();

	function state(): DeskState {
		const { id, version } = shown;
		const now: DeskState = known?.id === id ? known : { id, notices: [] };
		const failed = outbox.failed();
		if (failed.length > 0) {
			// The program does not know of this, since it is what the program did not hear.
			const isOther = !failed.includes(id);
			const problem: DeskNotice = { kind: 'problem', problem: 'unavailable', isOther };
			const notices = [problem, ...now.notices.filter(({ kind }) => kind !== 'problem')];
			return { ...now, label: isOther ? now.label : 'Not saved', notices };
		}
		// Until there is an answer, it is not said that something is saved that was just typed.
		const isBehind = isTyped && known !== undefined && known.version < version;
		return isBehind && now.label === 'Saved' ? { ...now, label: 'Edited' } : now;
	}
	const tell = () => listeners.forEach((run) => run(state()));

	const outbox = createOutbox({
		// One that has waited while the author went to another document does not bring its document back.
		send: async (said) =>
			desk.put(said.id, said.version, said.source, said.isSample, said.id === shown.id),
		onchange: tell
	});
	const steady = createSteady(outbox.now, { quiet: 250, most: 700 });
	/** What the program gives for a document, or what it has not heard of it yet. */
	async function newest(asked: Promise<Opening | undefined>, id?: string) {
		const opening = await asked;
		const waiting = outbox.get(opening?.id ?? id ?? '');
		return waiting ? { ...opening, id: waiting.id, source: waiting.source } : opening;
	}

	desk.onState((next) => {
		known = next;
		tell();
	});
	/** What had the cursor when the window was about to close. */
	let active: Element | null = null;
	/** Until the last key is here. Whoever asks again waits for the same one. */
	let holding: Promise<unknown> | undefined;
	bridge.onClosing({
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
			// Also those of other documents. If the program does not take them, the person is asked.
			await outbox.empty();
		},
		letGo() {
			holding = undefined;
			document.documentElement.inert = false;
			if (active instanceof HTMLElement) active.focus();
		}
	});
	addEventListener('pagehide', steady.now);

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
			shown = { id, source, isSample, version: shown.version + 1 };
			isTyped = !isAnother;
			outbox.put(shown);
			// Also what was typed last in the other one.
			if (isAnother) steady.now();
			else steady.later();
			tell();
		},
		keep: steady.now,

		async list() {
			const kept = await desk.list();
			const unheard = outbox.all().filter(({ id, isSample }) => id !== shown.id && !isSample);
			const isUnheard = (id: string) => unheard.some((said) => said.id === id);
			return [
				...unheard.map(({ id, source }) => ({
					...kept.find((entry) => entry.id === id),
					id,
					title: titleOf(source),
					savedAt: Date.now()
				})),
				...kept.filter(({ id }) => !isUnheard(id))
			];
		},
		openDraft: ({ id }) => newest(orThrow(desk.openDraft(id)), id),
		remove({ id }) {
			outbox.drop(id);
			return desk.remove(id);
		},

		open: () => newest(orThrow(desk.open())),
		openDropped: (file) => newest(orThrow(desk.openDropped(file))),
		openFileOf: (id) => orThrow(desk.openFileOf(id)),
		async save(id, source, isElsewhere) {
			steady.now();
			await orThrow(desk.save(id, source, isElsewhere));
		},
		async export(name, text) {
			await orThrow(desk.export(name, text));
		},

		dismiss: desk.dismiss,
		showDamaged: desk.showDamaged
	};
}
