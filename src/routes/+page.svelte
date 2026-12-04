<script lang="ts">
	import { onMount } from 'svelte';
	import PixelIcon from '$lib/components/PixelIcon.svelte';
	import { resolve } from '$app/paths';
	import { getMusicPlayer } from '$lib/audio/player';
	import TranslatorPlayground from '$lib/components/TranslatorPlayground.svelte';

	onMount(() => {
		const music = getMusicPlayer();
		music.enter('calm');
		return () => music.leave('calm');
	});
</script>

<svelte:head>
	<title>Distill · Make sense of every proof</title>
	<meta
		name="description"
		content="Turn Lean proofs into plain English. Try Distill’s interactive translator right here, then learn to write your own proofs through guided challenges."
	/>
</svelte:head>

<main class="home">
	<section class="hero" aria-labelledby="hero-title">
		<h1 id="hero-title">Formal proofs.<br /><span>Human understanding.</span></h1>
		<p class="lead">
			You already think in proofs.<br class="desktop-break" /> Distill helps you speak Lean—with English
			beside every step.
		</p>
		<div class="ctas">
			<a class="start" href={resolve('/app')}
				>Start learning <PixelIcon name="arrow-up-right" size={16} /></a
			><a class="try" href="#playground"
				>Try a proof below <PixelIcon name="arrow-down" size={16} /></a
			>
		</div>
		<p class="hero-note">A theorem prover, a translator, and a place to learn.</p>
	</section>

	<section id="playground" class="playground-section" aria-labelledby="playground-title">
		<div class="workspace-intro">
			<h2 id="playground-title">Don’t just read about it. <span>Try it.</span></h2>
		</div>
		<TranslatorPlayground />
		<p class="workspace-caption">
			Small steps. Clear reasoning. That’s how a proof comes together.
		</p>
	</section>

	<section class="learning" aria-labelledby="learning-title">
		<div class="learning-heading">
			<h2 id="learning-title">Keep your intuition.<br /><span>Build your precision.</span></h2>
			<p>Start with the math you know. Discover how each idea becomes a proof Lean can check.</p>
		</div>
		<div class="steps">
			<article>
				<h3>A familiar starting point.</h3>
				<p>
					Begin with a theorem and an explanation. Connect the mathematical idea to the proof you’re
					about to write.
				</p>
				<div class="proof-note">
					<p>If p and q both hold,<br />then q and p both hold.</p>
					<span class="math" aria-label="p and q implies q and p">p ∧ q → q ∧ p</span>
				</div>
			</article>
			<article>
				<h3>One line. One insight.</h3>
				<p>
					Write Lean and read its English translation alongside it. See how your tactics move the
					argument forward.
				</p>
				<div class="mini-editor">
					<code><span>intro</span> h</code>
					<div class="mini-translation">
						<span class="step-arrow"><PixelIcon name="arrow-right" size={16} /></span> Suppose the
						premise holds.<br />Call this assumption h.
					</div>
				</div>
			</article>
			<article>
				<h3>Make the reasoning yours.</h3>
				<p>
					Check your proof, learn from Lean’s feedback, and move from guided translation to proving
					from scratch.
				</p>
				<div class="proof-done">
					<span class="check"><PixelIcon name="check" size={16} /></span>
					<div>
						<strong>Every step accounted for.</strong><span
							>That satisfying moment when it clicks.</span
						>
					</div>
					<span class="qed" aria-hidden="true">∎</span>
				</div>
			</article>
		</div>
	</section>

	<section class="closing" aria-labelledby="closing-title">
		<div>
			<h2 id="closing-title">Your next “aha” is a proof away.</h2>
			<p>Bring your curiosity. We’ll start with the first step.</p>
		</div>
		<a class="start" href={resolve('/app')}
			>Find your first level <PixelIcon name="arrow-up-right" size={16} /></a
		>
	</section>
	<footer>
		<span>Distill · A little more clarity.</span><a href="#playground"
			>Back to the playground <PixelIcon name="arrow-up" size={14} /></a
		>
	</footer>
</main>

<style>
	.home {
		max-inline-size: 80rem;
		margin-inline: auto;
		padding-inline: clamp(1rem, 0.5rem + 2vw, 3rem);
	}
	.hero {
		text-align: center;
		padding-block: clamp(2.5rem, 1rem + 3vw, 4rem) 1.5rem;
	}
	h1 {
		margin: 1.4rem 0;
		font-family: var(--font-body);
		font-size: clamp(2.3rem, 1rem + 4.5vw, 5.5rem);
		font-weight: 500;
		line-height: 1.03;
		letter-spacing: -0.065em;
	}
	h1 > span {
		font-family: var(--font-reading);
		font-weight: 450;
		font-style: italic;
		color: var(--color-brand);
		letter-spacing: -0.055em;
	}
	.lead {
		margin-inline: auto;
		color: var(--color-text-muted);
		font-size: clamp(1rem, 0.8rem + 0.5vw, 1.2rem);
		line-height: 1.7;
	}
	.ctas {
		display: flex;
		flex-wrap: wrap;
		justify-content: center;
		align-items: center;
		gap: 1rem;
		margin-block: 1.75rem 1rem;
	}
	.start {
		display: inline-flex;
		justify-content: center;
		align-items: center;
		gap: 1.7rem;
		padding: 0.9rem 1.25rem;
		border: 1px solid var(--color-ink);
		border-radius: 7px;
		background: var(--color-ink);
		color: var(--color-page);
		font-size: 0.85rem;
		font-weight: 650;
		text-decoration: none;
		transition: background var(--duration-fast);
	}
	.start:hover {
		background: var(--color-brand-strong);
		border-color: var(--color-brand-strong);
		color: var(--color-text-on-brand);
	}
	.try {
		display: inline-flex;
		justify-content: center;
		align-items: center;
		gap: 1rem;
		min-block-size: 48px;
		padding: 0.9rem 1.25rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: 7px;
		background: var(--color-surface);
		color: var(--color-text);
		text-decoration: none;
		font-size: 0.85rem;
		font-weight: 650;
		transition:
			background var(--duration-fast),
			border-color var(--duration-fast);
	}
	.try:hover {
		background: var(--color-surface-sunken);
		border-color: var(--color-text-muted);
	}
	.hero-note {
		color: var(--color-text-muted);
		font-size: 0.7rem;
	}
	.playground-section {
		position: relative;
		scroll-margin-block-start: 1.5rem;
		padding-block: 1rem 3.5rem;
	}
	.playground-section::before {
		content: '';
		position: absolute;
		z-index: -1;
		inset: -3rem -1rem 0;
		background: radial-gradient(
			ellipse at center,
			color-mix(in srgb, var(--color-brand) 10%, transparent),
			transparent 65%
		);
		pointer-events: none;
	}
	.workspace-intro {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: 1rem;
		margin-block-end: 1rem;
		padding-inline: 0.25rem;
	}
	.workspace-intro h2 {
		margin: 0;
		font-size: 0.9rem;
		font-weight: 500;
	}
	.workspace-intro h2 span {
		color: var(--color-text-muted);
	}
	.workspace-caption {
		margin: 1.3rem 0 0;
		text-align: center;
		color: var(--color-text-muted);
		font-size: 0.75rem;
	}
	.learning {
		padding-block: 4rem 5rem;
		border-top: 1px solid var(--color-border-subtle);
	}
	.learning-heading {
		max-inline-size: 37rem;
		margin-inline: auto;
		text-align: center;
	}
	.learning-heading h2 {
		margin-block: 1.1rem;
		font-size: clamp(2rem, 1.3rem + 2vw, 3.6rem);
		font-weight: 500;
		letter-spacing: -0.045em;
	}
	.learning-heading h2 span {
		color: var(--color-text-muted);
	}
	.learning-heading > p:last-child {
		max-inline-size: 29rem;
		margin-inline: auto;
		color: var(--color-text-muted);
	}
	.steps {
		display: grid;
		grid-template-columns: repeat(3, minmax(0, 1fr));
		column-gap: 2rem;
		row-gap: 0;
		margin-block-start: 3rem;
	}
	article {
		display: grid;
		grid-row: span 3;
		grid-template-rows: auto 1fr auto;
		grid-template-rows: subgrid;
		min-inline-size: 0;
	}
	article h3 {
		font-size: 1.1rem;
		margin-block: 0 0.75rem;
		letter-spacing: -0.025em;
	}
	article > p {
		margin: 0;
		color: var(--color-text-muted);
		font-size: 0.85rem;
		line-height: 1.75;
	}
	.proof-note,
	.mini-editor,
	.proof-done {
		margin-block-start: 1.5rem;
		padding: 1.4rem;
		min-block-size: 190px;
		align-self: stretch;
		border: 1px solid var(--color-border-subtle);
		border-radius: 10px;
		background: var(--color-surface);
	}
	.proof-note {
		background: color-mix(in srgb, var(--color-highlight) 10%, var(--color-surface));
	}
	.proof-note p {
		margin-block: 0 1rem;
		font-family: var(--font-reading);
		font-size: 1.15rem;
	}
	.math {
		font-family: var(--font-reading);
		font-style: italic;
		color: var(--color-text-muted);
	}
	.mini-editor code {
		display: block;
		padding: 0 0 0.85rem;
		background: none;
		font-size: 1rem;
	}
	.mini-editor code span {
		color: var(--color-code-tactic);
	}
	.mini-translation {
		padding-block-start: 0.7rem;
		border-top: 1px solid var(--color-border-subtle);
		color: var(--color-text-muted);
		font-family: var(--font-reading);
		font-size: 0.9rem;
	}
	.step-arrow {
		display: inline-flex;
		vertical-align: middle;
		margin-inline-end: 0.25rem;
	}
	.mini-translation > span {
		color: var(--color-brand);
	}
	.proof-done {
		display: flex;
		align-items: center;
		gap: 0.75rem;
		background: color-mix(in srgb, var(--color-mint) 10%, var(--color-surface));
	}
	.check {
		display: grid;
		place-items: center;
		inline-size: 1.6rem;
		block-size: 1.6rem;
		flex: none;
		border-radius: 50%;
		color: var(--color-success);
		background: var(--color-success-soft);
	}
	.proof-done strong {
		display: block;
		font-size: 0.8rem;
	}
	.proof-done div > span {
		display: block;
		margin-block-start: 0.4rem;
		color: var(--color-text-muted);
		font-size: 0.7rem;
	}
	.qed {
		margin-inline-start: auto;
		color: var(--color-success);
	}
	.closing {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		justify-content: space-between;
		gap: 1.5rem;
		padding: 2.5rem;
		border: 1px solid var(--color-border-subtle);
		border-radius: 12px;
		background: var(--color-surface);
	}
	.closing div {
		flex: 1 1 20rem;
	}
	.closing h2 {
		margin: 0 0 0.5rem;
		font-size: 1.45rem;
		letter-spacing: -0.03em;
	}
	.closing p {
		margin: 0;
		color: var(--color-text-muted);
		font-size: 0.85rem;
	}
	footer {
		display: flex;
		justify-content: space-between;
		flex-wrap: wrap;
		gap: 1rem;
		padding-block: 2rem;
		color: var(--color-text-muted);
		font-size: 0.7rem;
	}
	footer a {
		display: inline-flex;
		align-items: center;
		gap: 0.5rem;
		color: inherit;
		text-decoration: none;
	}
	@media (max-width: 48rem) {
		.steps {
			grid-template-columns: minmax(0, 1fr);
			row-gap: 2rem;
		}
		.learning {
			padding-block: 2.5rem;
		}
		article {
			grid-row: auto;
			grid-template-rows: auto auto auto;
			gap: 0;
		}
		.closing {
			padding: 1.5rem;
		}
		.desktop-break {
			display: none;
		}
	}
</style>
