<script lang="ts">
	import { onMount } from 'svelte';
	import type { PageData } from './$types';
	import logo from '$lib/assets/distill-logo.png?no-inline';
	import { homeTitle, homeDescription, softwareSchema } from '$lib/seo';
	import PixelIcon from '$lib/components/PixelIcon.svelte';
	import { resolve } from '$app/paths';
	import { getMusicPlayer } from '$lib/audio/player';
	import TranslatorPlayground from '$lib/components/TranslatorPlayground.svelte';

	let { data }: { data: PageData } = $props();
	const shareImage = $derived(data.siteOrigin ? new URL(logo, data.siteOrigin).href : logo);
	const structuredData = $derived(
		JSON.stringify(softwareSchema(data.siteOrigin)).replace(/</g, '\\u003c')
	);
	const schemaScript = $derived(
		'<script type="application/ld+json">' + structuredData + '</scr' + 'ipt>'
	);

	onMount(() => {
		const music = getMusicPlayer();
		music.enter('calm');
		return () => music.leave('calm');
	});
</script>

<svelte:head>
	<title>{homeTitle}</title>
	<meta name="description" content={homeDescription} />
	<meta property="og:title" content={homeTitle} />
	<meta property="og:description" content={homeDescription} />
	<meta property="og:type" content="website" />
	<meta property="og:site_name" content="Distill" />
	<meta property="og:locale" content="en_US" />
	<meta property="og:image" content={shareImage} />
	<meta property="og:image:width" content="656" />
	<meta property="og:image:height" content="228" />
	<meta
		property="og:image:alt"
		content="Distill: Lean proof translator and guided proof practice"
	/>
	<meta name="twitter:card" content="summary" />
	<meta name="twitter:title" content={homeTitle} />
	<meta name="twitter:description" content={homeDescription} />
	<meta name="twitter:image" content={shareImage} />
	<meta name="twitter:image:alt" content="Distill logo" />
	<link rel="icon" type="image/png" href={logo} />
	{#if data.siteOrigin}<link rel="canonical" href={`${data.siteOrigin}/`} /><meta
			property="og:url"
			content={`${data.siteOrigin}/`}
		/>{/if}
	<!-- eslint-disable-next-line svelte/no-at-html-tags -- JSON is serialized and HTML-significant characters are escaped. -->
	{@html schemaScript}
</svelte:head>

<main class="home">
	<section class="hero" aria-labelledby="hero-title">
		<h1 id="hero-title">Lean proofs,<br /><span>translated into English.</span></h1>
		<p class="lead">Write formal proofs in Lean and read the reasoning in English as you type.</p>
		<div class="ctas">
			<a class="start" href={resolve('/app')}
				>Start learning <PixelIcon name="arrow-up-right" size={16} /></a
			><a class="try" href="#playground"
				>Try a proof below <PixelIcon name="arrow-down" size={16} /></a
			>
		</div>
	</section>

	<section id="playground" class="playground-section" aria-label="Live Lean proof translator">
		<TranslatorPlayground />
	</section>

	<section class="learning" aria-labelledby="learning-title">
		<div class="learning-heading">
			<h2 id="learning-title">Learn to write Lean proofs</h2>
		</div>
		<div class="steps">
			<article>
				<h3>Read the theorem</h3>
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
				<h3>Write a Lean proof</h3>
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
				<h3>Check the reasoning</h3>
				<p>
					Check your proof, learn from Lean’s feedback, and move from guided translation to proving
					from scratch.
				</p>
				<div class="proof-done">
					<span class="check"><PixelIcon name="check" size={16} /></span>
					<div>
						<strong>Proof checked.</strong><span>Each step follows from the last.</span>
					</div>
					<span class="qed" aria-hidden="true">∎</span>
				</div>
			</article>
		</div>
	</section>
</main>

<footer class="site-footer">
	<a class="footer-brand" href={resolve('/')} aria-label="Distill home">Distill</a>
	<nav aria-label="Footer">
		<a href="#playground">Playground</a>
		<a href={resolve('/app')}>Levels</a>
		<a href="https://github.com/lmesh91/distill">GitHub <PixelIcon name="arrow-up-right" size={14} /></a>
	</nav>
</footer>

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
		font-family: var(--font-body);
		font-weight: 500;
		font-style: normal;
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
	.playground-section {
		position: relative;
		scroll-margin-block-start: 1.5rem;
		padding-block: 1rem 3rem;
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
		font-size: 1rem;
		line-height: 1.6;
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
		font-style: normal;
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
	.site-footer {
		max-inline-size: 74rem;
		margin-inline: auto;
		padding: 1.5rem 0 2rem;
		border-top: 1px solid var(--color-border-subtle);
		display: flex;
		align-items: center;
		justify-content: space-between;
		flex-wrap: wrap;
		gap: 1rem 2rem;
		font-size: 0.85rem;
	}
	.site-footer a {
		color: var(--color-text-muted);
		text-decoration: none;
	}
	.site-footer a:hover {
		color: var(--color-brand);
		text-decoration: underline;
		text-underline-offset: 0.2em;
	}
	.site-footer .footer-brand {
		color: var(--color-text);
		font-weight: 650;
	}
	.site-footer nav {
		display: flex;
		flex-wrap: wrap;
		gap: 1.5rem;
	}
	.site-footer nav a {
		display: inline-flex;
		align-items: center;
		gap: 0.35rem;
	}
	@media (max-width: 80rem) {
		.site-footer {
			margin-inline: clamp(1rem, 0.5rem + 2vw, 3rem);
		}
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
	}
</style>
