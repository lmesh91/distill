#!/bin/bash
# test-timing.sh: whether timing.sh counts every minute once. Nothing is run, the log is made up.
set -eu
here=$(cd "$(dirname "$0")/../.." && pwd)
temp=$(mktemp -d); trap 'rm -rf "$temp"' EXIT
mkdir -p "$temp/repo/scripts" "$temp/repo/lean"
cp "$here/lean/lean-toolchain" "$temp/repo/lean/"; cp -r "$here/scripts/dev" "$temp/repo/scripts"
cd "$temp/repo"
git init -q -b one; git config user.name Test; git config user.email test@example.com
end=$(date +%s)
commit() { GIT_AUTHOR_DATE="@$1 +0000" GIT_COMMITTER_DATE="@$1 +0000" git commit --allow-empty -qm "$2"; }
commit $((end - 1200)) before; commit $((end - 600)) first; commit "$end" second
mkdir -p .dev
line() { printf '%s\t%s\t%s\t%s\tjob\t%s\tabc\t%s\n' $((end - $1)) $((end - $2)) "$3" "$4" "$5" "$6"; }
{
	line 160 40 blocking 0 one "$PWD"         # two minutes
	line 160 40 blocking 0 two "$PWD"         # the same two
	line 100 10 blocking 1 one "$PWD"         # half a minute more, and one and a half that failed
	line 500 200 blocking 0 one /elsewhere    # another worktree
	line 660 540 blocking 0 one "$PWD"        # one minute before the first commit, and one after it
	line 300 0 background 0 one "$PWD"
} > .dev/timing.tsv
found=$(scripts/dev/timing.sh 2 | grep -v '(not committed)' | cut -f1-3 | tail -2)
expected=$'3.5 min\t1.5 min\t5.0 min\n1.0 min\t0.0 min\t0.0 min'
[[ "$found" = "$expected" ]] || { printf 'Expected:\n%s\nFound:\n%s\n' "$expected" "$found"; exit 1; }
echo "timing.sh counts every minute once."
