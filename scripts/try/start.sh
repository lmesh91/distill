#!/bin/bash
# The editor by itself, without accounts and a database: http://localhost:4173/e2e-lean
# Whoever can open the page can run programs on this machine, so it only listens to this machine. In a codespace, GitHub
# forwards the port to the one account that owns the codespace, unless somebody makes the port public.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH" DISTILL_E2E=1
if [[ -n "${CODESPACE_NAME:-}" ]]; then
	export DISTILL_HOST="$CODESPACE_NAME-4173.${GITHUB_CODESPACES_PORT_FORWARDING_DOMAIN:-app.github.dev}"
	address=https://$DISTILL_HOST
fi
log=${TMPDIR:-/tmp}/distill
mkdir -p "$log"
pkill -f 'relay/server.ts' || true
pkill -f 'vite.js preview' || true
nohup setsid node relay/server.ts > "$log/relay.log" 2>&1 < /dev/null &
nohup setsid node node_modules/vite/bin/vite.js preview --host 127.0.0.1 --port 4173 --strictPort > "$log/page.log" 2>&1 < /dev/null &
for _ in $(seq 60); do
	# The page, and the relay behind it.
	if curl -sf http://127.0.0.1:4173/e2e-lean > /dev/null && pgrep -f 'relay/server.ts' > /dev/null &&
		grep -q listening "$log/relay.log"; then
		echo "Distill is at ${address:-http://localhost:4173}/e2e-lean"
		exit
	fi
	sleep 0.5
done
echo "Distill did not start. $log has what it said." >&2
exit 1
