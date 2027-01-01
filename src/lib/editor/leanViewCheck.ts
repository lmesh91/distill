import type { LeanViewStatus } from '../lean/client.ts';

/**
 * When the Lean of Code view is checked by itself: a moment after it has settled.
 *
 * The author can change the text and take the change back before that moment. Then nothing was sent, and the
 * text is the one that was sent last, so its result has to be asked for again. Otherwise "Checking…" stays.
 */
export function createLeanViewCheck(
	{
		verify,
		setStatus
	}: { verify: (leanText: string) => void; setStatus: (status: LeanViewStatus) => void },
	delay = 140
) {
	let timer: ReturnType<typeof setTimeout> | undefined;
	let sent: string | undefined;
	/** The status is of `sent`, and not of a text that was never sent. */
	let isCurrent = false;

	const cancel = () => {
		clearTimeout(timer);
		timer = undefined;
	};
	return {
		/** Code view has this text now. If it is not ready, there will be another one soon. */
		show(leanText: string, isReady: boolean) {
			cancel();
			if (leanText === sent && isCurrent) return;
			isCurrent = false;
			setStatus(isReady ? 'checking' : 'idle');
			if (!isReady) return;
			timer = setTimeout(() => {
				timer = undefined;
				sent = leanText;
				isCurrent = true;
				verify(leanText);
			}, delay);
		},
		/** Another document is open, or the connection is new. */
		reset() {
			cancel();
			sent = undefined;
			isCurrent = false;
			setStatus('idle');
		},
		dispose: cancel
	};
}
