# API

## Administrator access

Administrator pages belong under `/admin` and administrator endpoints under
`/api/admin`. The server hook checks every request to these routes after Clerk
authenticates the session and before connecting to MongoDB or running page loads,
form actions, or endpoint handlers. This includes nested routes and client-side
page-data requests. Administrator features have not been built yet; these route
namespaces are reserved for them. Do not prerender administrator routes.

Page requests without a signed-in session redirect to `/sign-in?redirect_url=...`
with HTTP 303, preserving the requested page path and query string for returning
after sign-in. Signed-in users without the exact `metadata.role: "admin"` session
claim receive HTTP 403. API requests return JSON errors with HTTP 401 when signed
out or HTTP 403 when signed in without the administrator claim. Only verified
Clerk session claims grant access; request bodies, query parameters, and user
profile fields do not. Public and learner routes keep their existing access rules.

Set an administrator's Clerk **public metadata** to `{ "role": "admin" }` through
the Clerk dashboard or a trusted backend. In Clerk's session token customization,
include `{ "metadata": "{{user.public_metadata}}" }`. Missing role claims deny
access. Role changes take effect when the session token refreshes.

For administrator operations outside these namespaces, call
`requireAdmin(locals)` from `$lib/server/roles` before reading protected data or
performing any operation. It returns the authenticated administrator's user ID
or throws HTTP 401/403 errors without redirecting. A layout check or hidden link alone does not
protect page actions and endpoints.

Run `npm run test:admin` to check the access rules without Clerk or MongoDB.

## Route protection

The server hook checks Clerk sessions before database access or route execution.
All `/app` pages and their descendants require an account. Signed-out requests
redirect to `/sign-in` with a `redirect_url` that preserves the requested page and
query string. The guard runs for page loads, client navigation data requests, and
form actions.

All `/api` routes require a session and return JSON with status 401 when signed out,
except `/api/webhooks/clerk`, which verifies Clerk's webhook signature instead.
The home page, sign-in and sign-up flows, and `/health` remain public.
New routes under `/app` and `/api` inherit these rules. Run `npm run test:auth` to
check the route policy without Clerk or MongoDB credentials.

## Code submissions

`POST /api/submissions` requires an authenticated Clerk session and a JSON body:

```json
{
	"levelSlug": "hello-world",
	"source": "import Distill\ntheorem hello_world : hello = \"world\" := rfl\n"
}
```

The server looks up the published level by slug and uses its trusted verification
configuration. The client cannot choose the challenge, theorem name, or permitted
axioms. Missing or unpublished levels return 404. Existing levels without a valid
verification configuration return 503; there is no compilation-only acceptance path.

### Level configuration

Level authors must store a `verification` field on each submittable level:

```json
{
	"verification": {
		"theoremName": "hello_world",
		"challengeSource": "import Distill\ntheorem hello_world : hello = \"world\" := by sorry\n"
	}
}
```

`challengeSource` is a complete, trusted Lean module specifying the target theorem,
its binders, namespaces, and supporting definitions/imports. Use canonical fully
qualified names such as `Exercise.hello_world` in `theoremName`. The challenge must
define that name as a theorem. Its proof may contain `sorry`; challenge warnings do
not reject a submission. Do not derive this configuration from submitted code or
editable starter code. The level page loader does not send this field to the browser.
`statement` and `expectedGoal` remain display fields, not verification specifications.

### Citing earlier levels

`import Distill` brings every level's theorem into every level (for example
`Distill.Levels.Demo.subset_rfl` from `lean/Distill/Levels/Demo.lean`), so a level can build on
earlier ones without repeating their proofs. A level that has a library version stores its name
in `libraryTheorem`. A proof may cite a level theorem only once the user has completed that
level: the verifier reports the level theorems a proof cites (directly or through its own helper
lemmas, but not through another level theorem's proof), and an otherwise accepted proof that
cites one whose level the user hasn't completed is rejected as `unproved_theorems`. A proof that
depends on its own level's library theorem in any way (directly, through helpers, or through other
level theorems' proofs) is rejected as `circular_proof`, even after the level is completed.

The demo levels live in `scripts/levels/demo.ts`. `node --env-file=.env scripts/levels/seed-demo.ts`
writes them to the database (matching by slug, so existing levels keep their ids).

### What a submission may contain

After a submission compiles cleanly, the verifier parses it (without running it) and rejects it
as `disallowed_command` if it contains anything that runs code or reads files while Lean
elaborates it: commands other than `theorem`, `example`, `def`, `abbrev`, `axiom`, `open`,
`variable`, `namespace`, `section`, `end`, `set_option`, `#check`, `#print` and `#reduce` (so
no `run_cmd`, `#eval`, `elab`, `macro`, `syntax`, `instance`, …), attributes, `meta` and `unsafe`,
the `by_elab` term, the `run_tac` tactic, `include_str`, and any name starting with `unsafe`. Such
code could copy a level theorem's proof under a new name, so that the citation check above never
sees the theorem. The rejection adds an error diagnostic at the offending construct.

### Results

HTTP 200 returns a verification result for both accepted and rejected submissions:

```json
{
	"accepted": true,
	"compiled": true,
	"reason": "accepted",
	"diagnostics": [],
	"verification": {
		"theoremName": "hello_world",
		"dependencies": ["hello", "Eq.refl", "Eq", "String"],
		"axioms": [],
		"introducedAxioms": []
	},
	"progress": {
		"status": "completed",
		"attemptCount": 3,
		"completedAt": "2026-11-09T19:30:00.000Z"
	}
}
```

Every graded check is recorded before the response is sent, in one transaction (so
MongoDB must be a replica set, as Atlas is). The source, verdict, reason, diagnostics,
and any comparator message are appended to the `levelAttempts` collection, and the
user's `userLevelProgress` record for the level is updated: `currentCode` becomes the
graded source, `attemptCount` is incremented, and `lastAttemptedAt` set. Only an accepted result sets `status` to `completed`; the first
`completedAt` is kept on later attempts, and a rejection never downgrades a completed
level. A rejection stores its first error (or warning, comparator message, or reason)
in `currentError`. `progress` in the response is the updated record. Busy, unavailable,
or failed checks are not recorded. If recording fails the route returns 503
`{ "error": "Could not record submission" }` and nothing is stored, so a retry is
recorded as a single new attempt.

The dependency list is illustrative; its contents depend on the elaborated proof.
`accepted` is the authoritative verdict. `compiled` only means the compiler exited
successfully. Acceptance requires all of the following:

- No Lean errors or warnings anywhere in the submitted module. Informational
  messages and ordinary `#eval` text do not reject a submission. Malformed
  JSON-like compiler output fails closed rather than silently hiding diagnostics.
- The required name exists and is a theorem with exactly the challenge's type,
  including its binders and universe parameters.
- Lean 4.36.0's `lake comparator` confirms that the definitions behind the target
  statement match the challenge, that the proof uses only `propext`, `Quot.sound`,
  and `Classical.choice`, and that independent kernel replay accepts the export.
- No new axiom declarations appear relative to the challenge's trusted environment,
  even when unused. Existing imported axioms do not grant permission to use them in
  the proof: comparator still enforces the three-axiom allowlist. Suppressing a
  `sorry` warning therefore cannot make a proof using `sorryAx` acceptable.

Rejection reasons are `diagnostics`, `missing_theorem`, `introduced_axioms`,
`unproved_theorems`, `circular_proof`, `disallowed_command`, or `verification_failed`. Verification details are `null` when
compilation or export prevents inspection. Otherwise they include transitive proof
dependencies, used axioms, newly introduced axioms, and the cited level theorems
(`citedLevelTheorems`). A comparator rejection also has a `message`; an
`unproved_theorems` or `circular_proof` rejection has one too, and an `unproved_theorems`
rejection lists the theorems in `unprovedTheorems`.
Apart from the level-theorem check above, these details are explanatory; they never override
`accepted`.

Diagnostics use Lean's JSON output, with severity `error`, `warning`, or
`information`, a `message`, and optional `fileName`, `position`, and `endPosition`:

```json
{
	"severity": "warning",
	"message": "declaration uses `sorry`",
	"fileName": "/submission/Solution.lean",
	"position": { "line": 2, "column": 8 },
	"endPosition": { "line": 2, "column": 19 }
}
```

Lines are one-based and columns are zero-based, as emitted by Lean. Source locations
refer to the submitted module without prepended server code. Raw stdout is not a
verification protocol and is not returned by this endpoint. Results are not cached.

Invalid input returns 400, missing authentication 401, bodies over 256 KiB 413,
and unsupported content types 415. Service failures (including sandbox startup,
missing helper/toolchain, timeout, or output limit) return a generic 503. An invalid
trusted challenge is a configuration/service error, not a rejected user proof.
When all worker slots are occupied, the API returns 503 with `Retry-After: 1`.

### Runtime and isolation

Use Node 24, Linux, [elan](https://github.com/leanprover/elan), and Bubblewrap 0.8+
(`bwrap` on PATH), with unprivileged user namespaces enabled. Install Bubblewrap
with `sudo apt-get install bubblewrap` on Ubuntu/Debian. In `lean/`, run `lake build`
to build the trusted imports and `distill-verifier` helper with the pinned Lean
4.36.0 toolchain. Start the app from the repository root, or set `LEAN_PROJECT_DIR`
to the absolute project directory. On macOS/Windows, run the backend in a Linux VM
or WSL2. The backend requires a Node host and cannot run on an edge runtime.

The service resolves only the trusted project with `lake env`. It compiles and
exports the challenge before running submitted code. Challenge and solution have
separate read-only input mounts and writable scratch directories. Compilation,
export, and inspection each use fresh Bubblewrap processes with isolated network,
PID, IPC, and user namespaces, no capabilities, and a clean environment. Only the
trusted toolchain, prebuilt import paths, system libraries, and that stage's inputs
are mounted. The app source, credentials, home directory, and host sockets are absent.

User-produced `.olean` files are loaded only inside the export sandbox. Only bounded,
inert NDJSON exports cross into the trusted comparator. Export includes all axiom
declarations as well as the theorem's dependencies and comparator's kernel primitives.
The dependency inspector reads these exports in another fresh sandbox. Comparator
uses `--challenge-from-export` and `--solution-from-export`, then runs its kernel
checker in its own Bubblewrap sandbox. It never builds the submitted code or loads
user-produced `.olean` files in the process deciding acceptance. There is no
unsandboxed fallback.

### Resource limits

Every submission runs in a transient systemd **user service** containing a trusted
Node worker and all of its Lean, export, inspection, and comparator descendants.
The policy is defined in `src/lib/server/leanLimits.ts`; clients cannot change it.

| Resource                     | Limit                                                                   |
| ---------------------------- | ----------------------------------------------------------------------- |
| Entire job                   | 30 seconds, including toolchain discovery and all verification stages   |
| CPU                          | 100% of one CPU, shared across the worker and its descendants           |
| Memory                       | 1 GiB total; swap disabled                                              |
| Processes and threads        | 64 total                                                                |
| Submission scratch/artifacts | One private 128 MiB tmpfs, at most 8,192 inodes                         |
| Concurrent jobs              | 4 per application process; excess requests are rejected without queuing |
| Compiler output              | 1 MiB combined stdout/stderr per stage; exports allow 32 MiB            |
| Worker response              | 8 MiB maximum, including JSON encoding                                  |

The CPU quota is a rate limit; the shared wall-clock deadline bounds total CPU
consumption. Memory and task limits apply to the complete process tree, including
children that create new sessions. A worker OOM kills its whole unit. Cancellation,
deadline expiry, and excessive output stop the unit before releasing its admission
slot. systemd also enforces the deadline if the web server exits. The private tmpfs
is discarded with the unit, including after forced termination. Compiler `/tmp`
and `/work` directories are bound from that filesystem rather than separately
allocating unbounded scratch filesystems. All descendants also share the memory cap.

These are **per-job** budgets. With four jobs, provision up to 4 GiB plus the web
server and host overhead. Multiple app processes/replicas each have their own four
slots; size deployment-wide capacity accordingly. The limit applies to the Lean
job, not to time spent receiving HTTP input or looking up the level in MongoDB.

The host must provide systemd 254+, a running user manager, cgroup v2 with `cpu`,
`memory`, and `pids` delegated to it, and unprivileged user/mount namespaces.
`/usr/bin/systemd-run`, `/usr/bin/systemctl`, and `/usr/bin/env` must be installed.
For a persistent service account, an administrator can enable its user manager:

```sh
sudo loginctl enable-linger distill
```

If the controllers are not already delegated, configure the account's
`user@<uid>.service` with a `[Service]` drop-in containing
`Delegate=cpu memory pids`, reload systemd, and restart that user manager during
deployment. The app must run as that same user and have access to its session bus
(`XDG_RUNTIME_DIR=/run/user/<uid>` and
`DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/<uid>/bus`). CI sets these up explicitly.
Before processing source, each worker checks the actual cgroup limits and tmpfs
capacity; missing controllers, failed namespaces, or missing systemd return 503.

Run `lake build` on the machine that checks submissions before a new version of the app is deployed there.

`npm run dev`, `npm run build`, and `npm run test:submissions` build the worker using
`worker/tsconfig.json`. Deploy `dist/lean-worker/` alongside the app and the prebuilt
Lean project, and start the app from the repository root. Rebuild with
`npm run build:worker` after changing worker code during development. A missing
worker build is a service failure. The worker receives only the toolchain environment,
not application credentials.

See systemd's [resource controls](https://www.freedesktop.org/software/systemd/man/latest/systemd.resource-control.html)
and [filesystem isolation](https://www.freedesktop.org/software/systemd/man/latest/systemd.exec.html)
for the host prerequisites. Persistence of attempts/completion is outside this verifier.

Verification is independent of the editor's WebSocket relay; the relay need not be
running. The local-only `lake serve` relay still runs outside this sandbox.

Run `npm run test:submissions` against real Lean, Bubblewrap, and systemd to test sandbox
isolation, diagnostics, exact theorem and environment checks, used/unused axioms,
forged proofs, memory/process/scratch exhaustion, shared deadlines, cancellation,
admission control, concurrent isolation, cleanup, and API validation.
