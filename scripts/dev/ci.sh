#!/bin/bash
# ci.sh push      send this branch, and open a pull request to `dev` if it has none. That starts CI
# ci.sh status    the open pull requests to `dev`, and what CI says about each
# ci.sh land      merge the pull request of this branch into `dev`, if CI is green for exactly this commit
. "$(dirname "$0")/common.sh"
{ # Read as a whole, since the file can be edited while it runs.
REPO=lmesh91/distill
cd "$ROOT" || exit 1
branch=$(git branch --show-current)

# result COMMIT CHECK: "status conclusion" of its last run. "CI passed" is the check that all others lead to.
result() {
	gh api -X GET "repos/$REPO/commits/$1/check-runs" -f check_name="$2" --jq '.check_runs[0] | select(.) | "\(.status) \(.conclusion)"'
}
# pull BRANCH: the number of its open pull request to `dev`
pull() {
	gh api -X GET "repos/$REPO/pulls" -f state=open -f base="$TARGET" -f head="${REPO%%/*}:$1" --jq '.[0].number // empty'
}
# GitHub starts no CI for a pull request with a conflict, and does not say so.
conflict() {
	[[ "$(gh api "repos/$REPO/pulls/$1" --jq .mergeable)" = false ]]
}
own_branch() {
	case $branch in
	"" | main | dev) echo "Work on a branch of its own, and not on ${branch:-a detached commit}."; exit 1 ;;
	esac
}

case $1 in
push)
	own_branch
	[[ "$(git remote get-url origin)" == *"$REPO"* ]] || { echo "This is for branches in $REPO. From a fork, open the pull request to $TARGET on GitHub."; exit 1; }
	[[ -z "$(git status --porcelain)" ]] || { echo "Commit first."; exit 1; }
	fetch_target
	# CI needs ten minutes to say this.
	python3 scripts/make-reference.py --check && python3 scripts/dev/imports.py --check || exit 1
	for place in . desktop; do
		[[ -d $place/node_modules ]] || continue
		(cd $place && npm run check > /tmp/check.log 2>&1) || { grep -i error /tmp/check.log | head; exit 1; }
	done
	git push -q -u origin "$branch" 2>&1 | grep -v '^remote:'
	[[ "${PIPESTATUS[0]}" = 0 ]] || exit 1
	number=$(pull "$branch") || exit 1
	if [[ -z "$number" ]]; then
		number=$(gh api "repos/$REPO/pulls" -f title="$(git log -1 --format=%s "$(git rev-list "origin/$TARGET..HEAD" | tail -1)")" -f head="$branch" \
			-f base="$TARGET" -f body="$(cat .github/PULL_REQUEST_TEMPLATE.md)" --jq .number) || exit 1
		echo "Opened #$number. Fill in its description."
	fi
	echo "https://github.com/$REPO/pull/$number"
	if conflict "$number"; then echo "It has a conflict with $TARGET, so CI does not start. Merge $TARGET into $branch."; exit 1; fi ;;
status)
	gh api "repos/$REPO/pulls?state=open&base=$TARGET&per_page=30" --jq '.[] | "\(.number)\t\(.head.sha)\t\(.head.ref)\t\(.title)"' |
		while IFS=$'\t' read -r number commit name title; do
			ci=$(result "$commit" "CI passed")
			if [[ -z "$ci" ]] && conflict "$number"; then ci="has a conflict, so CI does not start"; fi
			review=$(result "$commit" "AI review")
			codex=$(result "$commit" "Codex review")
			echo "#$number $name ${commit:0:7}: CI ${ci:-is running}, review ${review:-is not checked yet}, Codex ${codex:-is not checked yet} — $title"
		done ;;
land)
	own_branch
	number=$(pull "$branch")
	[[ -n "$number" ]] || { echo "$branch has no pull request to $TARGET."; exit 1; }
	commit=$(git rev-parse HEAD)
	if conflict "$number"; then echo "#$number has a conflict with $TARGET. Merge $TARGET into $branch."; exit 1; fi
	run=$(result "$commit" "CI passed")
	[[ "$run" = "completed success" ]] || { echo "CI is not green for ${commit:0:7}: ${run:-it has not finished}"; exit 1; }
	run=$(result "$commit" "Codex review")
	[[ "$run" = "completed success" ]] || { echo "Codex has not passed ${commit:0:7}: ${run:-it has not finished}"; exit 1; }
	fetch_target
	git merge-base --is-ancestor "origin/$TARGET" "$commit" || { echo "$TARGET has moved. Merge it into $branch, and let CI run again."; exit 1; }
	# CI has checked this. It costs a second to be sure.
	python3 scripts/dev/review.py check "origin/$TARGET" || exit 1
	# A comment starts no check. So a green one can be older than what Codex has found since.
	set -o pipefail
	gh api --paginate --slurp "repos/$REPO/issues/$number/comments?per_page=100" | python3 scripts/dev/review.py codex "origin/$TARGET" || exit 1
	# `sha` makes GitHub refuse if somebody has pushed in between.
	gh api -X PUT "repos/$REPO/pulls/$number/merge" -f merge_method=merge -f sha="$commit" --jq .message ;;
*) sed -n '2,4p' "$0"; exit 2 ;;
esac
exit
}
