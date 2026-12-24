#!/bin/bash
# at.sh COMMIT COMMAND...: run something on a commit in a second worktree, so that this one can be edited meanwhile.
# For example: `bg.sh typing at.sh HEAD python3 scripts/test-typing-browser.py`. OTHER is the worktree.
. "$(dirname "$0")/common.sh"
[ $# -ge 2 ] || { sed -n '2,3p' "$0"; exit 2; }
commit=$(git rev-parse --verify "$1^{commit}") || exit 1; shift
other=${OTHER:-$(dirname "$ROOT")/review}
[ -d "$other" ] || git worktree add --detach "$other" "$commit" || exit 1
cd "$other" || exit 1
if [ -n "$(git status --porcelain)" ]; then echo "$other has changes that are not committed."; exit 1; fi
git checkout -q --detach "$commit" || exit 1
# What is built already does not have to be built again.
if [ -d "$ROOT/lean/.lake" ]; then
	mkdir -p lean/.lake
	rsync -a --delete "$ROOT/lean/.lake/" lean/.lake/ 2> /dev/null || cp -a "$ROOT/lean/.lake/." lean/.lake/
fi
[ -d node_modules ] || npm ci
exec "$@"
