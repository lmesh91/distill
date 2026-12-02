export type DialoguePhase = 'typing' | 'reading' | 'fading' | 'done';
export interface DialogueState {
	index: number;
	phase: DialoguePhase;
	paused: boolean;
}
interface Clock {
	now(): number;
	set(callback: () => void, delay: number): unknown;
	clear(timer: unknown): void;
}

/** A single clock owns both sections, the read pause, and the final cross-fade. */
export function createDialogueSequence(
	durations: number[],
	onstate: (state: DialogueState) => void,
	clock: Clock = {
		now: Date.now,
		set: (fn, ms) => setTimeout(fn, ms),
		clear: (id) => clearTimeout(id as ReturnType<typeof setTimeout>)
	}
) {
	let state: DialogueState = { index: 0, phase: 'done', paused: false };
	let timer: unknown;
	let remaining = 0;
	let deadline = 0;
	let pending: (() => void) | undefined;
	const publish = () => onstate({ ...state });
	const cancel = () => {
		if (timer !== undefined) clock.clear(timer);
		timer = undefined;
	};
	function schedule(delay: number, callback: () => void) {
		cancel();
		remaining = delay;
		pending = callback;
		if (state.paused) return;
		deadline = clock.now() + delay;
		timer = clock.set(() => {
			timer = undefined;
			pending = undefined;
			callback();
		}, delay);
	}
	function finish() {
		cancel();
		pending = undefined;
		state = { ...state, phase: 'done', paused: false };
		publish();
	}
	function fade() {
		state = { ...state, phase: 'fading', paused: false };
		publish();
		schedule(260, finish);
	}
	function read() {
		state = { ...state, phase: 'reading' };
		publish();
		schedule(1600, next);
	}
	function type() {
		state = { ...state, phase: 'typing' };
		publish();
		schedule(durations[state.index] + 20, read);
	}
	function next() {
		if (state.index + 1 >= durations.length) fade();
		else {
			state.index++;
			type();
		}
	}
	return {
		start() {
			if (durations.length) {
				state = { index: 0, phase: 'typing', paused: false };
				type();
			} else finish();
		},
		advance() {
			if (state.phase === 'typing') read();
			else if (state.phase === 'reading') next();
		},
		skip() {
			if (state.phase === 'typing' || state.phase === 'reading') fade();
		},
		finish,
		togglePause() {
			if (state.phase !== 'typing' && state.phase !== 'reading') return;
			if (!state.paused) {
				remaining = Math.max(0, deadline - clock.now());
				cancel();
				state.paused = true;
				publish();
			} else {
				state.paused = false;
				publish();
				if (pending) schedule(remaining, pending);
			}
		},
		destroy() {
			cancel();
			pending = undefined;
		}
	};
}
