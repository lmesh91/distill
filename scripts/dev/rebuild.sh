#!/bin/bash
# rebuild.sh COMMIT...: how long the same edits take to build on each commit. Run it with nothing else, through
# `bg.sh rebuild at.sh HEAD scripts/dev/rebuild.sh OLD NEW`. FILES are the modules that are edited, one after another.
# The edits stay until the next commit, since taking one back would build everything again.
. "$(dirname "$0")/common.sh"
{ # Read as a whole, since it checks out other commits.
[[ $# -ge 1 ]] || { sed -n '2,3p' "$0"; exit 2; }
[[ -z "$(git status --porcelain)" ]] || { echo "Run this in a worktree without changes, such as with at.sh."; exit 2; }
files=(${FILES:-Core/Sentences Core/Registry English/Automation English/Statement English/Tactics Informalize/Render})
start=$(git rev-parse HEAD)
trap 'git checkout -q -- lean; git checkout -q "$start"' EXIT
cd "$ROOT/lean" || exit 1
build() { lake build Distill > "$DEV/rebuild-last.log" 2>&1; }
others() { ps -eo pid=,comm= | awk '$2 == "lean" || $2 == "lake" || $2 == "clang" || $2 ~ /^vite|^chrom/' | wc -l; }
printf 'commit\tedited\tseconds\tCPU seconds\tmodules\n'
for commit in "$@"; do
	git checkout -q --detach "$commit" || exit 1
	build || { echo "$commit does not build"; exit 1; }
	for file in "${files[@]}"; do
		[[ "$(others)" = 0 ]] || { echo "Something else is running, so this would measure that."; exit 1; }
		# A comment changes nothing for the modules above, and Lake would not build them.
		printf '\ntheorem Distill.measuringRebuild%s : True := trivial\n' "${file//\//_}" >> "Distill/$file.lean"
		TIMEFORMAT='%R	%U'
		taken=$({ time build; } 2>&1) || { echo "$commit $file: the build failed"; exit 1; }
		printf '%s\t%s\t%s\t%s\n' "$(git rev-parse --short "$commit")" "$file" "$taken" "$(grep -c ' Built ' "$DEV/rebuild-last.log")"
	done
	git checkout -q -- Distill
done
exit
}
