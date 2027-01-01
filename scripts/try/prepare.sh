#!/bin/bash
# Everything that Distill's editor needs, on a new machine: Lean, the Lean package and the page.
set -euo pipefail
cd "$(dirname "$0")/../.."
if ! command -v lake > /dev/null && [[ ! -x "$HOME/.elan/bin/lake" ]]; then
	curl --proto '=https' -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build Distill)
npm ci --ignore-scripts
npm run build
