#!/bin/bash
# at.sh COMMIT COMMAND...: run something on a commit in a second worktree, so that this one can be edited meanwhile.
# For example: `bg.sh typing at.sh HEAD python3 scripts/test-typing-browser.py`. OTHER is the worktree.
. "$(dirname "$0")/common.sh"
{ # Read as a whole, since the file can be edited while it runs.
[[ $# -ge 2 ]] || { sed -n '2,3p' "$0"; exit 2; }
commit=$(git rev-parse --verify "$1^{commit}") || exit 1; shift
other=${OTHER:-$(dirname "$ROOT")/review}
[[ -d "$other" ]] || git worktree add --detach "$other" "$commit" || exit 1
cd "$other" || exit 1
# A job can leave files behind, such as `survey --write`. `git stash list` still has them.
[[ -z "$(git status --porcelain)" ]] || git stash push -q -u -m "left behind in $other" || exit 1
git checkout -q --detach "$commit" || exit 1
# `light.sh` marks a build that worked. If this worktree has a newer one, most of it does not have to be built again.
if [[ ! -d lean/.lake ]] || [[ "$ROOT/lean/.lake/works" -nt lean/.lake/works ]]; then
	mkdir -p lean/.lake
	rsync -a --delete "$ROOT/lean/.lake/" lean/.lake/ 2> /dev/null || cp -a "$ROOT/lean/.lake/." lean/.lake/
fi
[[ -d node_modules ]] || npm ci --ignore-scripts
exec "$@"
exit
}
