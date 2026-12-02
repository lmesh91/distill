import { writable } from 'svelte/store';

const key = 'distill-animations';
export const motion = writable({ enabled: false, chosen: true, reduced: false, ready: false });
let initialized = false;
let chosen = true;
let media: MediaQueryList;

function apply() {
	const enabled = chosen && !media.matches;
	document.documentElement.dataset.animations = enabled ? 'on' : 'off';
	motion.set({ enabled, chosen, reduced: media.matches, ready: true });
}

/** Browser-only initialization; the default server render always has readable static content. */
export function initializeMotion() {
	if (initialized) return;
	initialized = true;
	try {
		chosen = localStorage.getItem(key) !== 'off';
	} catch {
		/* session-only preference */
	}
	media = matchMedia('(prefers-reduced-motion: reduce)');
	media.addEventListener('change', apply);
	window.addEventListener('storage', (event) => {
		if (event.key === key || event.key === null) {
			chosen = event.newValue !== 'off';
			apply();
		}
	});
	apply();
}

export function setAnimations(enabled: boolean) {
	initializeMotion();
	chosen = enabled;
	try {
		localStorage.setItem(key, enabled ? 'on' : 'off');
	} catch {
		/* still applies this session */
	}
	apply();
}
