# Distill

![Distill](assets/distill.png)

Distill is a learning software that teaches people how to write proofs in Lean. This is done via interactive exercises that task users with translating an existing proof or solving a proof-based mathematics problem in Lean. Any code written is automatically translated into English to aid in the learning process and give users a better grasp of how Lean's tactics work.

Note that Distill is currently in the early stages of development. Expect incomplete features and many bugs as we work on building this software!

## Development

Distill is a full-stack SvelteKit application. Its pages and server endpoints live together in `src/routes`.

Copy `.env.example` to `.env`, provide the Clerk and MongoDB values, then run:

```sh
npm install
npm run dev
```

### Clerk webhooks

Clerk notifies the app when users are created, updated, or deleted by sending webhooks to `/api/webhooks/clerk`, which keeps the `users` collection in MongoDB in sync. Clerk can't reach `localhost`, so during development you must keep an [ngrok](https://ngrok.com) tunnel running alongside `npm run dev`:

```sh
ngrok http 5173 --url=https://<your-dev-domain>.ngrok-free.app
```

In the Clerk dashboard (development instance), add a webhook endpoint at `https://<your-dev-domain>.ngrok-free.app/api/webhooks/clerk` subscribed to `user.created`, `user.updated`, and `user.deleted`, and put its signing secret in `.env` as `CLERK_WEBHOOK_SIGNING_SECRET`. If the tunnel isn't running, sign-ups still succeed in Clerk but no MongoDB user is created; failed deliveries are retried and can be replayed from the Clerk dashboard.

> **Note:** Once the app is deployed to a real domain, add a separate webhook endpoint at `https://<domain>/api/webhooks/clerk` in the **production** Clerk instance and set its signing secret as `CLERK_WEBHOOK_SIGNING_SECRET` in the production environment.

Use `npm run check` for Svelte and TypeScript checks, and `npm run build` for a production build.

### Administrator tools

Administrators can open `/admin` from the Admin link in the navigation. The dashboard shows
total, enabled, and disabled level counts and links to the existing level list and creation form.
Use `/admin/levels` to enable or disable levels without deleting them, and `/admin/levels/new`
to create a published level or save a draft. All three pages share administrator navigation.

Access uses the verified Clerk session's `metadata.role = "admin"` claim; see the administrator
setup in [the API documentation](docs/api/README.md#administrator-access). Signed-out visitors
are sent to sign in, and signed-in users without that role receive 403.

## Lean

Proofs are checked with the Lake project in `lean/`, which pins the Lean version in `lean/lean-toolchain`. Install [elan](https://github.com/leanprover/elan) so that `lake` is on your PATH, and use Node 24.

Submission compilation also requires Linux and [Bubblewrap](https://github.com/containers/bubblewrap)
(`bwrap` on PATH, version 0.8 or newer), with unprivileged user namespaces enabled.
It also requires systemd 254+ with a running user manager and cgroup v2 CPU, memory,
and PID controllers delegated to that user. See the [resource setup](docs/api/README.md#resource-limits)
for host configuration. Unsupported hosts reject submissions; there is no fallback.
On Ubuntu/Debian, install it with `sudo apt-get install bubblewrap`. Run
`lake build` in `lean/` to build the trusted imports and verification helper. Each submission runs
in an isolated sandbox; there is no unsandboxed fallback. On macOS or Windows,
run the backend in a Linux VM or WSL2 with these prerequisites.

The browser talks to Lean's language server through a WebSocket relay, which starts `lake serve` in `lean/` for each connection and forwards messages in both directions. The dev server proxies `/lean` to the relay, so run it alongside `npm run dev`:

```sh
npm run relay
```

Then open `/app/lean` to try it.

Run `npm run test` to run all tests. This requires Node 24 and `lake` on your PATH. The individual tests are as follows:

- `npm run test:relay`: checks connectivity against a Lean server.
- `npm run test:editor`: checks document synchronization, stale-result filtering, and connection cleanup.
- `npm run test:submissions`: checks code submission functionality.
- `npm run test:proof-check`: checks proof submission requests, busy retries, cancellation, stale-result filtering, and status messages without a running Lean server.
- `npm run test:initial-code`: checks selection of starter code or saved work, including intentionally empty saves.
- `npm run test:redirects`: checks that redirect targets stay on the same site and invalid targets use the fallback.
- `npm run test:progress`: checks saves scoped to a user and level, stale-save handling, and preservation of completed status.
- `npm run test:levels`: checks published-level lookup and serialization, including missing or unpublished levels.
- `npm run test:auth`: checks protected pages and APIs, sign-in redirects, public routes, and authentication checks during client navigation.
- `npm run test:admin`: checks administrator access rules for pages, form actions, and APIs, including rejection of unauthenticated and non-administrator users. Runs without Clerk or MongoDB.

The Lean side has its own tests: run `lake test` in `lean/`.

Submissions use Lean 4.36.0’s `lake comparator` to check the required theorem against a trusted level challenge. Level authors must configure the `verification` field described in the API documentation; existing levels without it return 503 when submitted. Code submissions use a separate HTTP API. See the [API documentation](docs/api/README.md)
for setup, request and response formats, limits, and testing.
