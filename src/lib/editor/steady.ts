/**
 * Runs something when nothing new has come for `quiet` milliseconds, and at the latest `most` after the first that it
 * has not run for. Someone who types without a pause would otherwise be waited for as long as they type.
 */
export function createSteady(run: () => void, { quiet, most }: { quiet: number; most: number }) {
	let timer: ReturnType<typeof setTimeout> | undefined;
	let since: number | undefined;

	function now() {
		clearTimeout(timer);
		timer = since = undefined;
		run();
	}
	return {
		/** There is something new. */
		later() {
			since ??= Date.now();
			clearTimeout(timer);
			timer = setTimeout(now, Math.max(0, Math.min(quiet, since + most - Date.now())));
		},
		/** Do not wait. */
		now,
		/** Whether something new has not been run for. */
		isWaiting: () => since !== undefined,
		stop() {
			clearTimeout(timer);
			timer = since = undefined;
		}
	};
}
