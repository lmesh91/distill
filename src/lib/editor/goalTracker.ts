/**
 * The proof context of the place where the cursor is.
 *
 * An answer of Lean is about one place in one version of the document. What the panel shows always
 * belongs to the cursor as it is now: when the cursor leaves its line, or the text changes, the old
 * context goes at once, and an answer that comes later for the old place is dropped.
 */
import type { GoalAtResult } from '../lean/client.ts';

export interface Place {
	line: number;
	character: number;
	/** Where it is in the Lean that the page shows, and in which text. Many lines of that can belong to one sentence. */
	inLean?: { line: number; character: number; text: string };
}

const isSameLine = (a: Place, b: Place) => a.line === b.line && a.inLean?.line === b.inLean?.line;
const isSamePlace = (a: Place, b: Place) =>
	isSameLine(a, b) &&
	a.character === b.character &&
	a.inLean?.character === b.inLean?.character &&
	a.inLean?.text === b.inLean?.text;

export interface GoalState {
	/** `null` while nothing is known, and where there is no proof. */
	goal: GoalAtResult | null;
	loading: boolean;
}

export interface GoalTracker {
	/** The cursor is here now. */
	moved(place: Place): void;
	/** The text changed, so nothing that Lean said about it holds. Ask again with `refresh`. */
	edited(): void;
	/** Lean has checked the text: ask about the place of the cursor now. */
	refresh(): void;
	/** Lean has checked the Lean that the page shows: ask again if the cursor is in it. */
	refreshInLean(): void;
	/** Whether the place is in the Lean that the page shows. */
	isInLean(): boolean;
	dispose(): void;
}

export function createGoalTracker(options: {
	ask: (place: Place) => Promise<GoalAtResult | null>;
	/** The version of the document that `ask` is about. */
	version: () => number;
	onchange: (state: GoalState) => void;
	delayMs?: number;
}): GoalTracker {
	const { ask, version, onchange, delayMs = 110 } = options;
	let place: Place | undefined;
	let shown: { goal: GoalAtResult; place: Place } | undefined;
	let latest = 0;
	let timer: ReturnType<typeof setTimeout> | undefined;
	let disposed = false;

	const show = (goal: GoalAtResult | null, loading: boolean) => {
		shown = goal && place ? { goal, place } : undefined;
		onchange({ goal, loading });
	};

	const request = async () => {
		if (!place || disposed) return;
		const asked = place;
		const askedVersion = version();
		const number = ++latest;
		onchange({ goal: shown?.goal ?? null, loading: true });
		const goal = await ask(asked).catch(() => null);
		// Another place was asked about since, or the text or the cursor is not what it was.
		if (disposed || number !== latest || askedVersion !== version()) return;
		show(goal?.found ? goal : null, false);
	};

	/** What is under way is about something else now. */
	const forget = () => {
		clearTimeout(timer);
		latest++;
	};

	return {
		moved(next) {
			if (place && isSamePlace(place, next)) return;
			place = next;
			forget();
			if (shown && !isSameLine(shown.place, next)) show(null, true);
			timer = setTimeout(() => void request(), delayMs);
		},
		edited() {
			forget();
			show(null, true);
		},
		refresh() {
			forget();
			void request();
		},
		refreshInLean() {
			if (!place?.inLean) return;
			forget();
			void request();
		},
		isInLean: () => place?.inLean !== undefined,
		dispose() {
			disposed = true;
			forget();
		}
	};
}
