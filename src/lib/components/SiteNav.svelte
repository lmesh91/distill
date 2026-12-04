<script lang="ts">
	import { resolve } from '$app/paths';
	import { page } from '$app/state';
	import { UserButton, useClerkContext } from 'svelte-clerk';
	import { accountLinks, primaryLinks, visibleLinks, type NavLink } from '$lib/navigation/links';
	import logo from '$lib/assets/distill-logo.png';
	import ThemeToggle from './ThemeToggle.svelte';
	import MusicControl from './MusicControl.svelte';

	const clerk = useClerkContext();
	// the server passes Clerk's auth state in the page data, so this is right on the first render;
	// <Show> renders nothing until Clerk's script loads, which made the nav jump after hydration
	// it also updates on its own when the user signs out
	const signedIn = $derived(Boolean(clerk.auth.userId));
	const links = $derived(visibleLinks(primaryLinks, signedIn));
	const authLinks = $derived(visibleLinks(accountLinks, signedIn));
	// the music plays on the home page and the game pages, so its controls only show there
	const hasMusic = $derived(
		page.url.pathname === '/' ||
			page.url.pathname === '/app' ||
			page.url.pathname.startsWith('/app/')
	);

	// the sign-in and sign-up pages are catch-all routes for Clerk's sub-steps, so resolve
	// needs their route ids; an empty rest parameter gives the plain /sign-in path
	const hrefs = {
		'/': resolve('/'),
		'/#playground': `${resolve('/')}#playground`,
		'/app': resolve('/app'),
		'/app/lean': resolve('/app/lean'),
		'/sign-in': resolve('/(auth)/sign-in/[...sign_in]', { sign_in: '' }),
		'/sign-up': resolve('/(auth)/sign-up/[...sign_up]', { sign_up: '' })
	} satisfies Record<NavLink['href'], string>;
	// Clerk's account page (#28), a catch-all route like sign-in
	const accountHref = resolve('/app/account/[...rest]', { rest: '' });
	const profileHref = resolve('/app/profile');
</script>

<!-- eslint-disable svelte/no-navigation-without-resolve -- Every entry in hrefs is resolved above; the dynamic lookup is not recognized by the rule. -->

{#snippet personIcon()}
	<!-- a pixel person, sized like Clerk's own menu icons -->
	<svg viewBox="0 0 16 16" width="16" height="16" fill="currentColor" aria-hidden="true">
		<path d="M6 2h4v1H6zM5 3h6v4H5zM6 7h4v1H6zM4 9h8v1H4zM3 10h10v4H3z" />
	</svg>
{/snippet}

<a class="skip-link" href="#main-content">Skip to content</a>

<header class="site-header">
	<nav class="site-nav" aria-label="Primary">
		<a class="brand" href={resolve('/')}>
			<img src={logo} alt="Distill" width="92" height="32" />
		</a>

		<ul class="links">
			{#each links as link (link.href)}
				<li>
					<a
						href={hrefs[link.href]}
						aria-current={link.isActive(page.url.pathname) ? 'page' : undefined}
					>
						{link.label}
					</a>
				</li>
			{/each}
		</ul>

		<div class="account">
			{#if hasMusic}
				<MusicControl />
			{/if}
			<ThemeToggle />
			{#if signedIn}
				<!-- Clerk's account menu: manage account opens the settings page (#28), and sign out
				returns to the home page. it appears once Clerk loads, so its space is reserved -->
				<span class="user-button">
					<UserButton userProfileMode="navigation" userProfileUrl={accountHref}>
						<!-- the profile (#31) comes first, then Clerk's own items -->
						<UserButton.MenuItems>
							<UserButton.Link label="Profile" href={profileHref} labelIcon={personIcon} />
							<UserButton.Action label="manageAccount" />
							<UserButton.Action label="signOut" />
						</UserButton.MenuItems>
					</UserButton>
				</span>
			{:else}
				{#each authLinks as link (link.href)}
					<a
						class={['button', 'small', link.href === '/sign-up' && 'primary']}
						href={hrefs[link.href]}
						aria-current={link.isActive(page.url.pathname) ? 'page' : undefined}
					>
						{link.label}
					</a>
				{/each}
			{/if}
		</div>
	</nav>
</header>

<style>
	.skip-link {
		position: absolute;
		z-index: 20;
		inset-block-start: 8px;
		inset-inline-start: 8px;
		padding: 0.75rem 1rem;
		border: 1px solid var(--color-border);
		border-radius: var(--radius);
		background: var(--color-surface);
		color: var(--color-text);
		transform: translateY(-150%);
	}
	.skip-link:focus {
		transform: translateY(0);
	}
	.site-header {
		border-bottom: var(--border-width) solid var(--color-border);
		background: var(--color-surface);
	}

	.site-nav {
		display: flex;
		flex-wrap: wrap;
		align-items: center;
		gap: var(--space-2) var(--space-6);
		max-width: var(--page-width);
		margin: 0 auto;
		padding: var(--space-3) var(--page-gutter);
	}

	.brand {
		display: inline-flex;
		align-items: center;
	}

	.brand img {
		display: block;
		width: auto;
		height: 2rem;
		/* the logo is pixel art, so keep its edges sharp when scaled */
		image-rendering: pixelated;
	}

	/* the logo blue is dark on dark backgrounds, so lift it a little */
	:global(:root[data-theme='dark']) .brand img {
		filter: brightness(1.45);
	}

	@media (prefers-color-scheme: dark) {
		:global(:root:not([data-theme='light'])) .brand img {
			filter: brightness(1.45);
		}
	}

	.links {
		display: flex;
		flex-wrap: wrap;
		gap: var(--space-1) var(--space-2);
		margin: 0;
		padding: 0;
		list-style: none;
	}

	.links a {
		display: inline-block;
		padding: var(--space-1) var(--space-2);
		border-radius: var(--radius-sm);
		color: var(--color-text-muted);
		font-weight: var(--weight-medium);
		text-decoration: none;
	}

	.links a:hover {
		color: var(--color-ink);
		background: var(--color-surface-sunken);
	}

	/* the current page gets the yellow marker highlight */
	.links a[aria-current='page'] {
		background: var(--color-highlight);
		color: var(--color-on-highlight);
		font-weight: var(--weight-bold);
	}

	.user-button {
		display: inline-flex;
		align-items: center;
		justify-content: center;
		min-width: 2rem;
		min-height: 2rem;
	}

	/* on the sign-in and sign-up pages, their button gets the same marker as a current link */
	.account a[aria-current='page'] {
		background: var(--color-highlight);
		color: var(--color-on-highlight);
	}

	.account {
		min-inline-size: 0;
		display: flex;
		align-items: center;
		gap: var(--space-2);
		margin-left: auto;
	}
</style>
