<script lang="ts">
	import { resolve } from '$app/paths';
	import { page } from '$app/state';
	import { UserButton, useClerkContext } from 'svelte-clerk';
	import { accountLinks, primaryLinks, visibleLinks, type NavLink } from '$lib/navigation/links';
	import ThemeToggle from './ThemeToggle.svelte';
	import MusicControl from './MusicControl.svelte';
	import SiteHeader from './SiteHeader.svelte';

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
		'/app': resolve('/app'),
		'/app/lean': resolve('/app/lean'),
		'/sign-in': resolve('/(auth)/sign-in/[...sign_in]', { sign_in: '' }),
		'/sign-up': resolve('/(auth)/sign-up/[...sign_up]', { sign_up: '' })
	} satisfies Record<NavLink['href'], string>;
	// Clerk's account page (#28), a catch-all route like sign-in
	const accountHref = resolve('/app/account/[...rest]', { rest: '' });
	const profileHref = resolve('/app/profile');
</script>

{#snippet personIcon()}
	<!-- a pixel person, sized like Clerk's own menu icons -->
	<svg viewBox="0 0 16 16" width="16" height="16" fill="currentColor" aria-hidden="true">
		<path d="M6 2h4v1H6zM5 3h6v4H5zM6 7h4v1H6zM4 9h8v1H4zM3 10h10v4H3z" />
	</svg>
{/snippet}

<SiteHeader home={resolve('/')}>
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

	{#snippet end()}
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
	{/snippet}
</SiteHeader>

<style>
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
	a.button[aria-current='page'] {
		background: var(--color-highlight);
		color: var(--color-on-highlight);
	}
</style>
