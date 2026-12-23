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
}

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
	let shown: { goal: GoalAtResult; line: number } | undefined;
	let latest = 0;
	let timer: ReturnType<typeof setTimeout> | undefined;
	let disposed = false;

	const show = (goal: GoalAtResult | null, loading: boolean) => {
		shown = goal && place ? { goal, line: place.line } : undefined;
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
			if (place?.line === next.line && place.character === next.character) return;
			place = next;
			forget();
			if (shown && shown.line !== next.line) show(null, true);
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
		dispose() {
			disposed = true;
			forget();
		}
	};
}
