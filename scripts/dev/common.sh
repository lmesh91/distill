# Shared by the scripts here. All worktrees of the repository write to one place, `.dev/` in the main one,
# so what runs anywhere can be seen from everywhere.
ROOT=$(git rev-parse --show-toplevel) || exit 1
DEV=$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")/.dev
JOBS=$DEV/jobs
mkdir -p "$JOBS"
exclude=$(git rev-parse --path-format=absolute --git-common-dir)/info/exclude
# The branch of the main worktree may not ignore it yet.
grep -qx ".dev/" "$exclude" 2> /dev/null || { mkdir -p "$(dirname "$exclude")"; echo ".dev/" >> "$exclude"; }

if ! command -v lake > /dev/null; then
	toolchain=$(tr ':/' '--' < "$ROOT/lean/lean-toolchain" | sed 's/^leanprover-lean4-/leanprover--lean4---/')
	export PATH="$HOME/.elan/toolchains/$toolchain/bin:$HOME/.elan/bin:$PATH"
fi

# log_time KIND NAME START END EXIT: one line of the timing log, with the branch, the commit and
# the worktree. KIND is "blocking" or "background".
log_time() {
	printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$3" "$4" "$1" "$5" "$2" \
		"$(git -C "$ROOT" branch --show-current)" "$(git -C "$ROOT" rev-parse --short HEAD)" "$ROOT" >> "$DEV/timing.tsv"
}

# Where work goes
TARGET=dev
# Whoever compares with `origin/dev` calls this first. A clone does not always know `dev`: Git can be told to fetch only some branches.
fetch_target() {
	git fetch -q origin "+refs/heads/$TARGET:refs/remotes/origin/$TARGET" || { echo "$TARGET could not be fetched."; exit 1; }
}
