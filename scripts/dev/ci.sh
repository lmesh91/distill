#!/bin/bash
# ci.sh push TOPIC   send the current commit to `ci/TOPIC`, and see that its run has started
# ci.sh status       the last runs on `ci/*`, without waiting
# ci.sh land TOPIC   fast-forward lmesh/scaling to `ci/TOPIC`, if the run of exactly that commit is green
. "$(dirname "$0")/common.sh"
{ # Read as a whole, since the file can be edited while it runs.
TARGET=lmesh/scaling

# run_of COMMIT: "status conclusion id" of its newest run
run_of() {
	gh run list --workflow CI --commit "$1" --limit 1 --json status,conclusion,databaseId \
		--jq '.[0] | select(.) | "\(.status) \(.conclusion) \(.databaseId)"'
}

case $1 in
push)
	[[ -n "$2" ]] || { sed -n 2p "$0"; exit 2; }
	[[ -z "$(git status --porcelain)" ]] || { echo "Commit first."; exit 1; }
	# CI needs ten minutes to say this.
	python3 scripts/make-reference.py --check && python3 scripts/dev/imports.py --check || exit 1
	for place in . desktop; do
		[[ -d $place/node_modules ]] || continue
		(cd $place && npm run check > /tmp/check.log 2>&1) || { grep -i error /tmp/check.log | head; exit 1; }
	done
	# The branch is only for this, so an older version of the same work can be replaced.
	there=$(git ls-remote origin "refs/heads/ci/$2" | cut -f1)
	git push -q --force-with-lease="ci/$2:$there" origin "HEAD:refs/heads/ci/$2" 2>&1 | grep -v '^remote:'
	[[ "${PIPESTATUS[0]}" = 0 ]] || exit 1
	for _ in 1 2 3 4 5 6 7 8; do
		run=$(run_of "$(git rev-parse HEAD)")
		[[ -n "$run" ]] && break
		sleep 1
	done
	[[ -n "$run" ]] || { echo "GitHub has not started a run for this commit."; exit 1; }
	echo "ci/$2: $run" ;;
status)
	gh run list --workflow CI --limit 30 --json headBranch,headSha,status,conclusion,databaseId,displayTitle \
		--jq '.[] | select(.headBranch | startswith("ci/")) | "\(.status) \(.conclusion)\t\(.headBranch) \(.headSha[:7])\t\(.databaseId)\t\(.displayTitle[:60])"' |
		head -"${2:-6}" ;;
land)
	[[ -n "$2" ]] || { sed -n 4p "$0"; exit 2; }
	git fetch -q origin "+refs/heads/$TARGET:refs/remotes/origin/$TARGET" "+refs/heads/ci/$2:refs/remotes/origin/ci/$2" || exit 1
	commit=$(git rev-parse "origin/ci/$2")
	run=$(run_of "$commit")
	case $run in
	"completed success "*) ;;
	*) echo "The run of ${commit:0:7} is not green: ${run:-there is none}"; exit 1 ;;
	esac
	if ! git merge-base --is-ancestor "origin/$TARGET" "$commit"; then
		echo "$TARGET has moved. Rebase on it, and let CI run again."
		exit 1
	fi
	git push -q origin "$commit:refs/heads/$TARGET" || exit 1
	echo "$TARGET is at ${commit:0:7}."
	git push -q origin --delete "ci/$2" 2> /dev/null || echo "ci/$2 could not be deleted from here." ;;
*) sed -n '2,4p' "$0"; exit 2 ;;
esac
exit
}
