<script lang="ts">
	import { onMount } from 'svelte';
	import PixelIcon from './PixelIcon.svelte';
	import { getMusicPlayer, getSoundEffects } from '$lib/audio/player';
	import type { SoundEffects } from '$lib/audio/sfx';
	import { defaultMusicSettings, type MusicPlayer, type MusicState } from '$lib/audio/music';

	// null until mounted, since the server can't know the visitor's saved settings
	let player = $state<MusicPlayer | null>(null);
	let music = $state<MusicState | null>(null);
	// interface sounds (#21) get their own switch here, so music and effects can be muted apart
	let effects = $state<SoundEffects | null>(null);
	let effectsOn = $state(true);

	onMount(() => {
		player = getMusicPlayer();
		effects = getSoundEffects();
		effects.preload();
		const stopMusic = player.subscribe((next) => (music = next));
		const stopEffects = effects.subscribe((enabled) => (effectsOn = enabled));
		return () => {
			stopMusic();
			stopEffects();
		};
	});

	function toggleEffects() {
		if (!effects) return;
		effects.setEnabled(!effectsOn);
		// a click when they come back on, so the user hears what they turned on
		effects.play('click');
	}

	const silent = $derived(!music || music.muted || music.volume === 0);
	const label = $derived(silent ? 'Turn music on' : 'Mute music');
	const percent = $derived(Math.round((music?.volume ?? 0) * 100));

	// unmuting at zero volume would still be silent, so go back to the default level instead
	function turnOn() {
		if (music?.volume === 0) player?.setVolume(defaultMusicSettings.volume);
		else player?.setMuted(false);
	}
</script>

<div class="music" role="group" aria-label="Sound">
	<button
		class="button ghost small"
		type="button"
		onclick={() => (silent ? turnOn() : player?.setMuted(true))}
		aria-label={label}
		title={music?.waitingForGesture ? 'Music starts when you click or press a key' : label}
		disabled={!player}
	>
		<PixelIcon name={silent ? 'volume-off' : 'volume'} />
	</button>
	<input
		class="volume"
		type="range"
		min="0"
		max="100"
		step="5"
		value={silent ? 0 : percent}
		oninput={(event) => player?.setVolume(event.currentTarget.valueAsNumber / 100)}
		aria-label="Music volume"
		aria-valuetext={silent ? 'muted' : `${percent}%`}
		disabled={!player}
	/>
	<button
		class="button ghost small"
		type="button"
		onclick={toggleEffects}
		aria-label="Sound effects"
		aria-pressed={effectsOn}
		title={effectsOn ? 'Turn sound effects off' : 'Turn sound effects on'}
		disabled={!effects}
	>
		<PixelIcon name={effectsOn ? 'bell' : 'bell-off'} />
	</button>
</div>

<style>
	.music {
		display: flex;
		align-items: center;
		gap: var(--space-1);
	}

	.button {
		min-inline-size: 40px;
		min-block-size: 40px;
		padding: 8px;
	}

	.volume {
		width: 5.5rem;
		accent-color: var(--color-brand);
		cursor: pointer;
	}

	.volume:disabled {
		cursor: default;
	}

	/* on small screens only the mute button fits next to the other controls */
	@media (max-width: 36rem) {
		.volume {
			display: none;
		}
	}
</style>
