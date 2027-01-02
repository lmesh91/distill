import { titleOf } from '../../src/lib/editor/drafts.ts';
import { createSteady } from '../../src/lib/editor/steady.ts';
import type { Desk, DeskNotice, DeskState } from '../../src/lib/platform/platform.ts';
import type { Answer, Bridge, PageNow, Problem, Said } from '../shell/bridge.ts';
import { createOutbox } from './outbox.ts';

/**
 * The page's side of the author's documents. The program around it knows how they are to their files and drafts
 * (`documents.ts`), and this only says what the page shows, and hands on what is known about it. What the program has not taken
 * yet is in the `outbox`, and nowhere else. It goes with everything that the page asks.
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

	const outbox = createOutbox({ send: desk.put, shown: () => shown.id, onchange: tell });
	const steady = createSteady(outbox.flush, { quiet: 250, most: 700 });
	/** What the program answers, after it has taken what the page has. */
	async function ask<T>(
		request: (page: PageNow) => Promise<Answer<T | Problem | undefined>>
	): Promise<T | undefined> {
		const { value } = await outbox.ask(request);
		if (value && typeof value === 'object' && 'problem' in value) throw new Error(value.problem);
		return value;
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
			return outbox.now();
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
		// Whatever the page asks says what it shows, and so does this, which has nothing else to say.
		stay: () => void outbox.ask(desk.put).catch(console.error),

		async list() {
			try {
				return (await ask(desk.list)) ?? [];
			} catch (error) {
				console.error(error);
				const isOther = ({ id, isSample }: Said) => id !== shown.id && !isSample;
				const savedAt = Date.now();
				return outbox
					.all()
					.filter(isOther)
					.map(({ id, source }) => ({ id, title: titleOf(source), savedAt }));
			}
		},
		async openDraft({ id }) {
			try {
				return await ask((page) => desk.openDraft(page, id));
			} catch (error) {
				const said = outbox.get(id);
				if (!said) throw error;
				return { id, source: said.source };
			}
		},
		async remove({ id }) {
			await outbox.without(id, () => ask((page) => desk.remove(page, id)));
		},

		open: () => ask(desk.open),
		openDropped: (file) => ask((page) => desk.openDropped(page, file)),
		openGiven: () => ask(desk.openGiven),
		openFileOf: (id) => ask((page) => desk.openFileOf(page, id)),
		async save(id, source, isElsewhere) {
			await ask((page) => desk.save(page, id, source, isElsewhere));
		},
		async export(name, text) {
			return (await ask((page) => desk.export(page, name, text))) !== undefined;
		},

		dismiss: desk.dismiss,
		showDamaged: desk.showDamaged
	};
}
